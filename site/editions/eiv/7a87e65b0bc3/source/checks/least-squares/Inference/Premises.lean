import Decoupling.Model
import SomeBounds.Gaussian.GaussianStein.GaussianKLPinsker
import SomeBounds.Gaussian.GaussianStein.SteinW1

/-!
# Analytical and probabilistic premises for Appendix G (`sec:inference-procedures`)

Each `Prop` below states a standard published theorem as invoked in Appendix G
(`least-squares.tex`, Section `\ref{sec:inference-procedures}`), without
paper-specific specialization; both are proved in `spinoffsShared`
(`GaussianStein.SteinW1` and `GaussianStein.GaussianKLPinsker`), so all 24
headline theorems in `InferenceStatements.lean` take zero borrowed premises.

* `SteinW1Premise` — Ross (2011), *Fundamentals of Stein's method*, Theorem 3.1
  (Lemma `\ref{lem:stein-w1}` in Appendix G), discharged as `steinW1`.
* `GaussianKLPinskerPremise` — Pinsker's inequality (Tsybakov 2009, Lemma 2.5)
  combined with Gaussian KL divergence (Cover & Thomas 2006, §8.5), discharged
  as `gaussianKLPinsker`.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Decoupling.Inference

/-! ### 1. Wasserstein-1 Stein bound (`lem:stein-w1`, Ross 2011 Thm. 3.1) -/

/-- The Stein test class `ℱ = {f ∈ C²(ℝ) : ‖f‖_∞ ≤ 2, ‖f'‖_∞ ≤ √(2/π), ‖f''‖_∞ ≤ 2}`. -/
def SteinTestClass (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧
  (∀ x : ℝ, |f x| ≤ 2) ∧
  (∀ x : ℝ, |deriv f x| ≤ Real.sqrt (2 / Real.pi)) ∧
  (∀ x : ℝ, |deriv (deriv f) x| ≤ 2)

-- ---- \ref{lem:stein-w1} (borrowed premise) ----
-- > \begin{lemma}[Wasserstein-$1$ Stein bound; Theorem~3.1 of \citealt{ross2011fundamentals}]
-- > \label{lem:stein-w1}
-- > If $W$ is a real-valued random variable and $Z\sim N(0,1)$, and $\mathcal{F}=\set{f:\norm{f}_\infty\le 2,\,\norm{f'}_\infty\le\sqrt{2/\pi},\,\norm{f''}_\infty\le 2}$, then the Wasserstein-$1$ distance satisfies
-- > \[
-- > d_W(W,Z):=\sup_{\norm{h}_{\mathrm{Lip}}\le 1}\abs{\E[h(W)-h(Z)]}\le\sup_{f\in\mathcal{F}}\abs{\E[f'(W)-Wf(W)]}.
-- > \]
-- > \end{lemma}
/-- **Wasserstein-1 Stein bound** (Ross 2011, *Probab. Surv.* 8:210–293, Theorem 3.1;
Lemma `\ref{lem:stein-w1}` in `least-squares.tex`).
If `|E[f'(W) - W f(W)]| ≤ B` for every `f ∈ ℱ`, then `d_W(W, N(0,1)) ≤ B`, i.e.,
`|E[h(W)] - E[h(Z)]| ≤ B` for every `1`-Lipschitz `h : ℝ → ℝ`. -/
def SteinW1Premise : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ) (B : ℝ),
    Integrable W P →
    (∀ f : ℝ → ℝ, SteinTestClass f →
      |∫ ω, (deriv f (W ω) - W ω * f (W ω)) ∂P| ≤ B) →
    ∀ h : ℝ → ℝ, LipschitzWith 1 h →
      Integrable (fun ω ↦ h (W ω)) P → Integrable h (gaussianReal 0 1) →
      |∫ ω, h (W ω) ∂P - ∫ z, h z ∂(gaussianReal 0 1)| ≤ B

/-! ### 2. Pinsker's inequality + Gaussian KL divergence -/

/-- Joint Gaussian law on `ℝ^p × ℝ` realized as the pushforward of `γ_p ⊗ N(0,1)` under
`(z, ξ) ↦ (M z, ⟪α, z⟫ + √(σ² - ‖α‖²) ξ)` with `‖α‖² ≤ σ²`. Here the first marginal is
`N(0, M M')`, the second marginal is `N(0, σ²)`, and the squared canonical correlation
between the two marginals is `ρ² = ‖α‖² / σ²` (when `M` is invertible). -/
noncomputable def jointGaussLaw {p : ℕ} (M : V p →L[ℝ] V p) (α : V p) (σ2 : ℝ) :
    Measure (V p × ℝ) :=
  ((stdGaussian (V p)).prod (gaussianReal 0 1)).map
    (fun zξ ↦ (M zξ.1, ⟪α, zξ.1⟫ + Real.sqrt (σ2 - ‖α‖ ^ 2) * zξ.2))

/-- Marginal-product measure `(N(0, M M')) ⊗ N(0, σ²)` (with `σ2.toNNReal` variance). -/
noncomputable def indepGaussProduct {p : ℕ} (M : V p →L[ℝ] V p) (σ2 : ℝ) :
    Measure (V p × ℝ) :=
  ((stdGaussian (V p)).map M).prod (gaussianReal 0 σ2.toNNReal)

/-- **Pinsker's inequality for a jointly Gaussian pair** (Tsybakov 2009, Lemma 2.5;
Cover & Thomas 2006, §8.5).
Before applying M to the standard normal vector, the KL divergence to the product
of marginals is `-½ log(1 - ‖α‖² / σ²)`. Data processing gives an upper bound after M,
including singular M. Pinsker then gives, for every measurable set `B ⊆ ℝ^p × ℝ`,
`|P((W, E) ∈ B) - (P_W ⊗ P_E)(B)| ≤ √(-½ log(1 - ρ²))`. -/
def GaussianKLPinskerPremise : Prop :=
  ∀ {p : ℕ} (M : V p →L[ℝ] V p) (α : V p) (σ2 : ℝ),
    0 < σ2 → ‖α‖ ^ 2 < σ2 →
    ∀ B : Set (V p × ℝ), MeasurableSet B →
      |(jointGaussLaw M α σ2).real B - (indepGaussProduct M σ2).real B| ≤
        Real.sqrt (-(1 / 2 : ℝ) * Real.log (1 - ‖α‖ ^ 2 / σ2))

theorem steinW1 : SteinW1Premise.{u} :=
  GaussianStein.steinW1

theorem gaussianKLPinsker : GaussianKLPinskerPremise :=
  GaussianStein.gaussianKLPinsker

end Decoupling.Inference

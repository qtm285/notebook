import Assumptions
import Decoupling.PoincareDischarge
import Decoupling.PredictionTransfer
import Decoupling.ARPremise
import Decoupling.StepTwoProb
import Decoupling.StepTwoProbGood
import Decoupling.StepTwoProbCInputs
import Decoupling.JacobianTRFinal
import Decoupling.JacobianT1Final
import Decoupling.StrongFactor
import Decoupling.StrongFactorDa
import Decoupling.ApproxLowRankConditions

/-!
# Theorems 1, 1′, 2 and the relaxed proposition: headline theorems

Labels and `-- >` quotes are from `least-squares.tex` at commit `02dbc4d`:

* Statement A is Theorem 1, `\ref{theorem:summary-strong-factors}`.
* Statement C is Theorem 1′, `\ref{theorem:summary-typicality}`.
* Statement B is the decoupling theorem, `\ref{thm:decoupling-krylov}`.
* The relaxed statement is Proposition `\ref{prop:decoupling-krylov-relaxed}`.

The hypotheses are the named bundles of `Assumptions.lean`: `SettingSC` (Setting 1),
`AssumptionSimpleSC` and `AssumptionGeneralSC`.

All five Gaussian and analytical inputs of `Decoupling/Premises.lean` (Stampacchia,
Stein IBP, Bellec–Zhang, Gaussian Poincaré, and Gaussian Lipschitz concentration) and the
causal AR(d) covariance bundle `ARFactsPremise` (`Decoupling/ARPremise.lean`, via `CausalAR`
in `spinoffsShared`) are proved, so all four headline statements (`statementA`, `statementB`,
`statementC`, and `statementRelaxed`) take zero borrowed premises.
The following are also proved, not assumed:

* the strong-factor bias proposition (`strongFactorBias`);
* signal typicality `D_a ≲ σ₂` under strong factors (`Da_lesssim_of_strongFactors`,
  `Decoupling/StrongFactorDa.lean`);
* the rank bound `rank(A) ≤ κ_sf⁻²` (`Decoupling/StrongFactorRank.lean`);
* the existence of a top-`R` subspace with residual `σ_{R+1}(A)` (`Decoupling/LowRank.lean`).
-/

open Filter
open scoped Topology RealInnerProductSpace

namespace Decoupling

open SCSeq

/-- The probabilistic inputs of Steps 1–2 at rank `R`, discharged from the proved
Gaussian and level-set lemmas (`lem:step2-l2`, `lem:global-trace`). -/
theorem interfaces (S : SCSeq) (hreg : S.CommonRegime) {R : ℕ → ℕ}
    {K : (n : ℕ) → Submodule ℝ (V n)} (hK : S.RankApproxSeq R K)
    (hκ : Filter.Tendsto (S.κbarR R) Filter.atTop (nhds 0))
    (hσκ : Filter.Tendsto (fun n ↦ S.sigTail R n * S.κbarR R n) Filter.atTop (nhds 0)) :
    S.WeightsMeasurable ∧ S.StepTwoL2 R ∧ S.GoodEvent R ∧ S.T1Bound R ∧ S.GaussianMoments ∧
      S.CInputs := by
  have hσ := SCSeq.sigTail_sq_le hreg hσκ
  have h2 := SCSeq.stepTwoL2 hreg hK hκ hσ
  have hGM := SCSeq.gaussianMoments hreg
  have hTr := SCSeq.traceBound gaussianIBP stampacchia hreg hK hκ hσ h2 hGM (SCSeq.chaosBound hreg hκ)
  exact ⟨SCSeq.weightsMeasurable_of_pos hreg, h2,
    SCSeq.goodEvent hreg hκ gaussianPoincareDischarge gaussianLipConc h2 hTr,
    SCSeq.t1Bound bellecZhang stampacchia hreg hκ h2 hGM hTr, hGM, SCSeq.cInputs_of_pos hreg⟩

/-- The relaxed statement in the proofs' form (`StatementRelaxed`, over `CommonRegime`). -/
theorem relaxedOfPremises : StatementRelaxed := by
  intro S hreg R K t hK ht0 hκ hσκ htyp htC
  obtain ⟨hW, h2, hG, hT1, hGM, hCI⟩ := interfaces S hreg hK hκ hσκ
  exact ⟨decoupling_of S hreg hK ht0 hκ hσκ htyp htC hW h2 hG hT1 hGM,
    fun hDa hbias ↦ inference_of S hreg hDa hbias hK ht0 hκ hσκ htyp htC hW h2 hG hT1 hGM hCI⟩

-- ---- \ref{theorem:summary-strong-factors} ----
-- > \begin{theorem}[Strong factors and stationary autoregressive noise under no-run-up]
-- > \label{theorem:summary-strong-factors}
-- > Under Setting~\ref{setting:sc} and Assumption~\ref{assu:simple-sc} with $C_\phi>0$ in \eqref{eq:no-run-up} sufficiently large depending only on $(d,\phi)$ (specifically $C_\phi\ge C_{\phi,0}$ from Lemma~\ref{lem:ard-krylov-tail} in Appendix~\ref{sec:decoupling-the-weights}), the synthetic-control estimator satisfies
-- > \begin{equation}
-- > \label{eq:intro-linearity}
-- > \begin{aligned}
-- > \hat\tau-\tau&=\nu_e-\varepsilon_e'\stheta+o_P(\sigma_\tau),\\
-- > \frac{\hat\tau-\tau}{\sigma_\tau}&\Rightarrow N(0,1).
-- > \end{aligned}
-- > \end{equation}
-- > \end{theorem}
-- Assumes: Setting, Assumption simple-sc.
-- `D_a ≲ σ₂` is not a hypothesis. It is derived from strong factors
-- (`Da_lesssim_of_strongFactors`; paper `98c972e`, line 2303).
-- ENCODING: "a sufficiently large constant `C_φ` depending only on `(d, φ)`" is
-- `∃ C_φ₀, ∀ C_φ ≥ C_φ₀`, with `C_φ₀` chosen from `(d, φ)` alone.
/-- **Statement A** (Theorem 1: strong factors and stationary autoregressive noise under
no-run-up). -/
theorem statementA :
    ∀ (d : ℕ) [NeZero d] (φ : Fin d → ℝ), ∃ Cφ₀ : ℝ, ∀ Cφ ≥ Cφ₀,
      ∀ (σξ2 : ℝ) (ne : ℕ) (S : SCSeq),
        SettingSC S → AssumptionSimpleSC φ σξ2 ne Cφ S → S.ExpansionAndCLT := by
  intro d _ φ
  by_cases hφ : CausalAR φ
  · obtain ⟨Cφ₀, h⟩ := statementA_of strongFactorBias (fun d _ φ σξ2 ne ↦ @arFactsDischarge d ‹NeZero d› φ σξ2 ne) relaxedOfPremises d φ hφ
    exact ⟨Cφ₀, fun Cφ hC σξ2 ne S hS hA ↦ h Cφ hC σξ2 ne hA.σξ_pos hA.ne_pos S hS.commonRegime
      hA.strongFactors hA.ar hA.noRunUp hA.rate⟩
  · exact ⟨0, fun _ _ _ _ _ _ hA ↦ absurd hA.causal hφ⟩

-- ---- \ref{theorem:summary-typicality} ----
-- > \begin{theoremprime}[Typicality and general noise]
-- > \label{theorem:summary-typicality}
-- > In Setting~\ref{setting:sc}, suppose conditions 2--4 of Assumption~\ref{assu:general-sc} hold and $D_a\lesssim\sigmatwo$. Then
-- > \begin{equation}\label{eq:inference-prediction-transfer}
-- > \hat\tau-\tilde\tau=o_P(\sigma_\tau)
-- > \qquad\text{and}\qquad
-- > \frac{\norm{X(\htheta-\stheta)}}{\sqrt n}=o_P(\sigma_\tau).
-- > \end{equation}
-- > If also $\abs{b_e-a_e'\stheta}=o(\sigma_\tau)$, then the expansion and normal limit in \eqref{eq:intro-linearity} hold.
-- > \end{theoremprime}
/-- The two prediction bounds use conditions 2–4 and signal typicality.
Negligible oracle bias is needed for the final expansion and normal limit. -/
theorem statementC (S : SCSeq) (hS : SettingSC S)
    (R : ℕ → ℕ) (K : (n : ℕ) → Submodule ℝ (V n)) (hK : S.RankApproxSeq R K)
    (hrank : S.ApproxLowRank R) (ht : S.KrylovTypicalSeqK K) (hrate : S.RateCondition)
    (hDa : ∃ C : ℝ, ∀ᶠ n in atTop, Real.sqrt (S.D n).DaSq ≤ C * Real.sqrt (S.D n).σ2sq) :
    S.IsLittleOP (fun n ω ↦ (S.noise n ω).τhat (S.D n) (S.θh n ω) -
      (S.noise n ω).τhat (S.D n) (S.θt n)) ∧
    S.IsLittleOP (fun n ω ↦ ‖S.Δr n ω‖ / Real.sqrt n) ∧
    (Tendsto (fun n ↦ |(S.D n).be - ⟪(S.D n).ae, S.θt n⟫| / S.στ n) atTop (𝓝 0) →
      S.ExpansionAndCLT) := by
  obtain ⟨C, htyp⟩ := S.krylovTypicalLevel_of_seqK ht
  obtain ⟨hκ, hσκ, htC⟩ := S.relaxed_of_approxLowRank hS.commonRegime hrate hrank C
  obtain ⟨hw, h2, _, _, _, hci⟩ := interfaces S hS.commonRegime hK hκ hσκ
  obtain ⟨hd, hclt⟩ := relaxedOfPremises S hS.commonRegime R K
    (SCSeq.bodyLevel C) hK (SCSeq.bodyLevel_nonneg C) hκ hσκ htyp htC
  refine ⟨?_, S.pre_prediction hS.commonRegime h2 hκ, hclt hDa⟩
  have h := S.isLittleOP_neg (S.isLittleOP_add
    (S.isLittleOP_add (S.ae_delta_littleOP hS.commonRegime hw h2 hκ hDa)
      (S.innov_littleOP hS.commonRegime hw h2 hκ hci)) hd)
  convert h using 1
  funext n ω
  have he := S.remainder_eq n ω
  simp only [SCSeq.remainder, NoiseVal.τhat, SCSeq.δ, inner_add_left, inner_sub_right] at he ⊢
  linarith

-- ---- \ref{thm:decoupling-krylov} ----
-- > \begin{theorem}[Decoupling for general covariance under Krylov-space typicality]
-- > \label{thm:decoupling-krylov}
-- > In Setting~\ref{setting:sc}, with $A_R$, $P_{A_R,b}$, $\psi_{col}$, and $h$ as defined in Sections~\ref{sec:sc-deviation} and~\ref{sec:sc-general}, suppose conditions 2--4 of Assumption~\ref{assu:general-sc} hold.
-- > Then the dependent autocorrelation term satisfies
-- > \psi_{col}'\varepsilon(\htheta-\stheta)=o_P(\sigma_\tau).
-- > \end{theorem}
-- Assumes: Setting; from Assumption general-sc only `rankApprox` (the `A_R` notation),
-- `lowRank`, `tail` and `rankTail` (eq:approx-low-rank), `krylov` (eq:krylov-typicality) and
-- `rate`. The binders below have exactly the types of those fields.
/-- **Statement B** (Theorem 2: decoupling for general covariance under Krylov-space
typicality). -/
theorem statementB :
    ∀ (S : SCSeq), SettingSC S → ∀ (R : ℕ → ℕ) (K : (n : ℕ) → Submodule ℝ (V n)),
      S.RankApproxSeq R K →
      (∃ C : ℝ, ∀ᶠ n in atTop, (R n : ℝ) ≤ C * (n / (S.peff n * Real.sqrt (Real.log n)))) →
      Tendsto (fun n ↦ S.sigTail R n / Real.sqrt (n / (S.peff n * Real.log (2 * S.p n))))
        atTop (𝓝 0) →
      Tendsto (fun n ↦ R n * S.sigTail R n / (n / S.peff n)) atTop (𝓝 0) →
      S.KrylovTypicalSeqK K → S.RateCondition →
      S.IsLittleOP S.depTerm := by
  intro S hS R K hK hR1 hR2 hR3 hT hrate
  obtain ⟨C, htyp⟩ := S.krylovTypicalLevel_of_seqK hT
  obtain ⟨hκ, hσκ, htC⟩ := S.relaxed_of_approxLowRank hS.commonRegime hrate ⟨hR1, hR2, hR3⟩ C
  exact (relaxedOfPremises S hS.commonRegime R K (SCSeq.bodyLevel C) hK
    (SCSeq.bodyLevel_nonneg C) hκ hσκ htyp htC).1

-- ---- \ref{prop:decoupling-krylov-relaxed} ----
-- > \begin{proposition}[Decoupling and inference at a general typicality level]
-- > \label{prop:decoupling-krylov-relaxed}
-- Assumes: Setting; the conditions below, each under its printed phrase.
/-- **Relaxed statement** (decoupling and inference at a general typicality level). -/
theorem statementRelaxed :
    -- > In Setting~\ref{setting:sc}, suppose there are integers $R=R_n\ge 0$ and numbers $t_n\ge 0$ such that, with $\bar\kappa_R=\sqrt{\peff\log(2p)/n}+R\,\peff/n$ as in \eqref{eq:dof-scale}:
    -- ENCODING (MORE GENERAL): `K_n` stands for `col(A_R)`, as in Assumption `general-sc`.
    ∀ (S : SCSeq), SettingSC S →
    ∀ (R : ℕ → ℕ) (K : (n : ℕ) → Submodule ℝ (V n)) (t : ℕ → ℝ),
    S.RankApproxSeq R K → (∀ n, 0 ≤ t n) →
    -- > \item \emph{Approximately low rank:} $\bar\kappa_R\to 0$ and $\sigma_{R+1}(A)\,\bar\kappa_R\to 0$.
    Tendsto (S.κbarR R) atTop (𝓝 0) →
    Tendsto (fun n ↦ S.sigTail R n * S.κbarR R n) atTop (𝓝 0) →
    -- > \item \emph{Krylov-space typicality at level $t_n$:} for all sufficiently
    -- > large $n$, whenever $\psi_{col}\ne 0$, with $h=\psi_{col}/\norm{\psi_{col}}$ and
    -- > $m=\ceil{\log n}+1$, every vector $v\in\operatorname{span}(\Sigmacol h,\Sigmacol^2 h,\dots,\Sigmacol^m h)$
    -- > satisfies
    -- > \norm{P_{A_R,b}v}\le t_n\norm{v}.
    S.KrylovTypicalLevel K t →
    -- > \item \emph{Level relative to the degrees-of-freedom scale:} $t_n\sqrt{n}\,\bar\kappa_R\lesssim 1$.
    (∃ C : ℝ, ∀ᶠ n in atTop, t n * Real.sqrt n * S.κbarR R n ≤ C) →
    -- > Then $\psi_{col}'\varepsilon(\htheta-\stheta)=o_P(\sigma_\tau)$.
    S.IsLittleOP S.depTerm ∧
    -- > If in addition $D_a\lesssim\sigmatwo$ and
    ((∃ C : ℝ, ∀ᶠ n in atTop, Real.sqrt (S.D n).DaSq ≤ C * Real.sqrt (S.D n).σ2sq) →
      -- > $\abs{b_e-a_e'\stheta}\ll\sigma_\tau$, then the expansion and normal limit in \eqref{eq:intro-linearity} hold.
      Tendsto (fun n ↦ |(S.D n).be - ⟪(S.D n).ae, S.θt n⟫| / S.στ n) atTop (𝓝 0) →
      S.ExpansionAndCLT) :=
  fun S hS ↦ relaxedOfPremises S hS.commonRegime

end Decoupling

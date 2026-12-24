import Mathlib

/-!
# Survival dynamics, printed statements at discrete visits (M0, part 1)

The two discrete-visit results of `spinoff3.tex` at commit `56e2f84` (tag `pre-lean-polish-20261129`), stated as propositions
(`def … : Prop`) with no proofs:

* `BellmanVisits` is `thm:bellman-visits` (L2020–2041);
* `BellmanEfficiencyVisits` is `thm:bellman-efficiency-visits` (L2545–2565).

Each printed clause is quoted verbatim on a `-->` line next to the Lean that encodes it. Clauses
the print leaves implicit, but which the printed objects need in order to be defined, are marked
`IMPLICIT`. Each such mark says why it is there.

The function spaces follow the printed definition in `\ref{lem:mixed-sobolev-properties}`
(L4892): `H^s([0,1])^{⊗D}` is the restriction to `[0,1]^D` of the periodic space on
`𝕋^D = (ℝ/2ℤ)^D` with weights `∏(1+|k_ℓ|)^{2s}`, under the quotient norm.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SurvivalDynamics

/-! ## Stochastic orders along the sample size -/

/-- `Xₙ = o_p(1)` for `[0,∞]`-valued `Xₙ`: `Pₙ(Xₙ ≥ ε) → 0` for every `ε > 0`. -/
def VanishesInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n))
    (X : (n : ℕ) → Ω n → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → Tendsto (fun n => P n {ω | (ε : ℝ≥0∞) ≤ X n ω}) atTop (𝓝 0)

/-- `Xₙ = O_p(1)` for `[0,∞]`-valued `Xₙ`: for every `ε > 0` there is a finite `M` with
`Pₙ(Xₙ > M) ≤ ε` for all large `n`. -/
def BoundedInProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n))
    (X : (n : ℕ) → Ω n → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n in atTop, P n {ω | (M : ℝ≥0∞) < X n ω} ≤ ε

/-! ## Dominating mixed smoothness Sobolev spaces (`\ref{lem:mixed-sobolev-properties}`) -/

/-- The cube `[0,1]^D`. -/
def cube (D : ℕ) : Set (Fin D → ℝ) := Set.univ.pi fun _ => Icc (0 : ℝ) 1

/-- The Fourier weight `∏_{ℓ=1}^D (1 + |k_ℓ|)^{2s}`. -/
def mixWeight (s : ℝ) {D : ℕ} (k : Fin D → ℤ) : ℝ := ∏ l, (1 + |(k l : ℝ)|) ^ (2 * s)

-- ---- \ref{lem:mixed-sobolev-properties} (definition of the space) ----
--> define $H_{\mathrm{mix}}^s([0,1]^D) := H^s([0,1])^{\otimes D}$ as the restriction to
--> $[0,1]^D$ of the periodic space $H_{\mathrm{mix}}^s(\mathbb{T}^D)$ on
--> $\mathbb{T}^D = (\R / 2\mathbb{Z})^D$ with norm
--> $\|F\|_{H_{\mathrm{mix}}^s(\mathbb{T}^D)}^2 := \sum_{k \in \mathbb{Z}^D} \prod_{\ell=1}^D (1 + |k_\ell|)^{2s} |\hat F_k|^2$
--> and quotient norm $\|f\|_{H_{\mathrm{mix}}^s([0,1]^D)} := \inf\{\|F\|_{H_{\mathrm{mix}}^s(\mathbb{T}^D)} : F|_{[0,1]^D} = f\}$.
/-- A real-valued element `F = ∑_k \hat F_k e^{π i k·x}` of `H^s_mix(𝕋^D)`, `𝕋 = ℝ/2ℤ`. -/
structure PeriodicMix (s : ℝ) (D : ℕ) where
  /-- The Fourier coefficients `\hat F_k`. -/
  coeff : (Fin D → ℤ) → ℂ
  /-- `‖F‖² < ∞`. -/
  finite : Summable fun k => mixWeight s k * ‖coeff k‖ ^ 2
  /-- `F` is real-valued. -/
  real : ∀ k, coeff (-k) = (starRingEnd ℂ) (coeff k)

namespace PeriodicMix

variable {s : ℝ} {D : ℕ}

/-- `‖F‖²_{H^s_mix(𝕋^D)}`. -/
def normSq (F : PeriodicMix s D) : ℝ := ∑' k, mixWeight s k * ‖F.coeff k‖ ^ 2

/-- `F(x) = ∑_k \hat F_k e^{π i k·x}`. -/
def eval (F : PeriodicMix s D) (x : Fin D → ℝ) : ℝ :=
  (∑' k, F.coeff k * Complex.exp (↑Real.pi * Complex.I * ↑(∑ l, (k l : ℝ) * x l))).re

end PeriodicMix

/-- The quotient norm `‖f‖_{H^s_mix([0,1]^D)}`, equal to `∞` when `f` is not in the space.
Only the values of `f` on `[0,1]^D` matter. -/
def mixNorm (s : ℝ) (D : ℕ) (f : (Fin D → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ (F : PeriodicMix s D) (_ : ∀ x ∈ cube D, F.eval x = f x), ENNReal.ofReal (Real.sqrt F.normSq)

/-- `‖f‖_{∞}` on `[0,1]^D`. -/
def supCube (D : ℕ) (f : (Fin D → ℝ) → ℝ) : ℝ≥0∞ := ⨆ x ∈ cube D, ENNReal.ofReal |f x|

/-! ## The discrete-visit model (`\ref{sec:bellman-main}`) -/

section Visits

variable {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- The observed record of one person: the states `X_t ∈ ℝ^{d_t}`, the indicators
`D_t ∈ {0,1}` and the outcome `Y_T`. -/
abbrev Obs (k : ℕ) (d : Fin (k + 1) → ℕ) :=
  ((t : Fin (k + 1)) → Fin (d t) → ℝ) × (Fin (k + 1) → Bool) × ℝ

/-- A family of functions of the visit states, one per visit, such as weights `γ_t` or
regression errors `h_t`. -/
abbrev VisitFn (k : ℕ) (d : Fin (k + 1) → ℕ) := (t : Fin (k + 1)) → (Fin (d t) → ℝ) → ℝ

/-- `X_j` as the coordinate subvector of `X_t` (its first `d_j` coordinates), `j ≤ t`. -/
def restr (hd : Monotone d) {j t : Fin (k + 1)} (h : j ≤ t) (x : Fin (d t) → ℝ) :
    Fin (d j) → ℝ :=
  fun i => x (Fin.castLE (hd h) i)

/-- `I_t = D_0 D_1 ⋯ D_t` on a record. -/
def regB (o : Obs k d) (t : Fin (k + 1)) : Bool := decide (∀ j : Fin (k + 1), j ≤ t → o.2.1 j = true)

/-- The `0/1` indicator of a Boolean. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- `h_{t+1}(X_{t+1})`, with the convention `h_K ≡ 0`. -/
def nextVal (h : VisitFn k d) (o : Obs k d) (t : Fin (k + 1)) : ℝ :=
  if ht : t.val + 1 < k + 1 then h ⟨t.val + 1, ht⟩ (o.1 ⟨t.val + 1, ht⟩) else 0

/-- `\hat\mu_{t+1}(X_{t+1})`, with `\hat\mu_K(X_K) := Y_T`. -/
def nextValY (h : VisitFn k d) (o : Obs k d) (t : Fin (k + 1)) : ℝ :=
  if ht : t.val + 1 < k + 1 then h ⟨t.val + 1, ht⟩ (o.1 ⟨t.val + 1, ht⟩) else o.2.2

/-- Membership in `⊕_t U_{s,t}`. -/
def InU (s : ℝ) (d : Fin (k + 1) → ℕ) (γ : VisitFn k d) : Prop := ∀ t, mixNorm s (d t) (γ t) < ⊤

/-- `‖γ‖_{\mathcal A} = (∑_t ‖γ_t‖²_{U_{s,t}})^{1/2}`. -/
def normA (s : ℝ) (d : Fin (k + 1) → ℕ) (γ : VisitFn k d) : ℝ≥0∞ :=
  (∑ t, mixNorm s (d t) (γ t) ^ 2) ^ (1 / 2 : ℝ)

-- ---- \ref{prop:bellman-visits} (the seminorm) ----
--> $\rho(h)^2 = \inf_{c \in \R}\sum_{t=0}^{K-1}\|h_t - c\|_{U_{s,t}}^2$.
/-- `ρ(h) = (inf_c ∑_t ‖h_t - c‖²_{U_{s,t}})^{1/2}`. -/
def rho (s : ℝ) (d : Fin (k + 1) → ℕ) (h : VisitFn k d) : ℝ≥0∞ :=
  ⨅ c : ℝ, (∑ t, mixNorm s (d t) (fun x => h t x - c) ^ 2) ^ (1 / 2 : ℝ)

-- ---- \ref{eq:bellman-imbalance-main} ----
--> \ell_{\gamma,\hP}(h)
-->   &= \hP\, h_0(X_0)
-->   - \sum_{t=0}^{K-1}
-->     \hP\bigl[\gamma_t(X_t)\, I_t\,
-->       \{h_t(X_t) - h_{t+1}(X_{t+1})\}\bigr]
/-- One person's term of `ℓ_γ(h)` (first line of the display). -/
def imbalanceTerm (γ h : VisitFn k d) (o : Obs k d) : ℝ :=
  h 0 (o.1 0) - ∑ t, γ t (o.1 t) * ind (regB o t) * (h t (o.1 t) - nextVal h o t)

/-- An averaging operation over people: `\hP` (sample) or `\P` (population), on real and on
`[0,∞]`-valued functions of a record. -/
structure Averager (k : ℕ) (d : Fin (k + 1) → ℕ) where
  /-- The average of a real function. -/
  real : (Obs k d → ℝ) → ℝ
  /-- The average of a `[0,∞]`-valued function. -/
  ext : (Obs k d → ℝ≥0∞) → ℝ≥0∞

/-- `\hP`, the average over the `n` people of a sample. -/
def sampleAvg {n : ℕ} (o : Fin n → Obs k d) : Averager k d where
  real f := (n : ℝ)⁻¹ * ∑ i, f (o i)
  ext f := (n : ℝ≥0∞)⁻¹ * ∑ i, f (o i)

/-- `\P`, the average under the law `Q` of one record. -/
def popAvg (Q : Measure (Obs k d)) : Averager k d where
  real f := ∫ o, f o ∂Q
  ext f := ∫⁻ o, f o ∂Q

/-- `ℓ_{γ,A}(h)` for an averaging operation `A`. -/
def ell (A : Averager k d) (γ h : VisitFn k d) : ℝ := A.real (imbalanceTerm γ h)

-- ---- \ref{sec:bellman-main} (the worst-case imbalance) ----
--> where $b(\gamma) := \sup_{h \in B_\rho} \ell_{\gamma,\hP}(h)$
/-- `\hat b(γ) = sup_{h ∈ \mathcal S : ρ(h) ≤ 1} ℓ_γ(h)`. The supremum is over a set closed
under `h ↦ -h`, so it is nonnegative and `ofReal` loses nothing. -/
def bhat (s : ℝ) (A : Averager k d) (γ : VisitFn k d) : ℝ≥0∞ :=
  ⨆ (h : VisitFn k d) (_ : InU s d h) (_ : rho s d h ≤ 1), ENNReal.ofReal (ell A γ h)

/-! ## Convex dispersions (`\ref{subsec:bellman-duality}`) -/

-- ---- \ref{subsec:bellman-duality} (convex dispersion) ----
--> Fix a proper, closed, nonnegative convex dispersion $\chi : \mathcal{I} \to [0, \infty]$
--> with differentiable conjugate $\chis : \R \to \R$
/-- A proper, closed, nonnegative convex `χ : ℝ → [0,∞]` (its domain is `\mathcal I`) whose
conjugate `χ^*(y) = sup_{w ∈ \mathcal I} {wy - χ(w)}` is finite and differentiable on `ℝ`. -/
structure Dispersion where
  /-- `χ`, equal to `∞` off `\mathcal I`. -/
  χ : ℝ → ℝ≥0∞
  proper : ∃ w, χ w < ⊤
  closed : LowerSemicontinuous χ
  convex : ∀ w₁ w₂ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    χ (θ * w₁ + (1 - θ) * w₂) ≤ ENNReal.ofReal θ * χ w₁ + ENNReal.ofReal (1 - θ) * χ w₂
  conj_finite : ∀ y : ℝ, BddAbove ((fun w => w * y - (χ w).toReal) '' {w | χ w < ⊤})
  conj_differentiable :
    Differentiable ℝ fun y : ℝ => sSup ((fun w => w * y - (χ w).toReal) '' {w | χ w < ⊤})

/-- `χ` as a real function on its domain. -/
def Dispersion.real (χ : Dispersion) (w : ℝ) : ℝ := (χ.χ w).toReal

/-! ## The weight problem (`\ref{eq:bellman-primal-visits}`) -/

-- ---- \ref{eq:bellman-primal-visits} ----
-- > \hgamma
-- >   = \argmin_{\gamma \in \Gamma}
-- >     \left\{
-- >       \frac{1}{K}\sum_{t=0}^{K-1} \hP\bigl[I_t\, \chi(\gamma_t(X_t))\bigr]
-- >       + J_\Gamma(\gamma)
-- >       + \zeta_\eta\bigl(b(\gamma)\bigr)
-- >     \right\}
-- > \qwhere \zeta_\eta(b) = \frac{b^2}{4\eta},
/-- The objective of `\eqref{eq:bellman-primal-visits}` under averaging `A`, with
`J_Γ(γ) = (η_A/2)∑_t‖γ_t‖²_{U_{s,t}}` and bias penalty `b²/(2η)`. The printed `ζ_η(b) = b²/(4η)` of
`9b90e58` is the bias slot at `2η`, i.e. `objective s η (2η)`; `1e6277d`'s `b²/(2η)` was
`objective s η η`. -/
def objective (s ηA η : ℝ) (χ : Dispersion) (A : Averager k d) (γ : VisitFn k d) : ℝ≥0∞ :=
  ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ t, A.ext (fun o => if regB o t then χ.χ (γ t (o.1 t)) else 0)
    + ENNReal.ofReal (ηA / 2) * ∑ t, mixNorm s (d t) (γ t) ^ 2
    + bhat s A γ ^ 2 / ENNReal.ofReal (2 * η)

/-! ## Minimizers and tuning -/

/-- `γ` minimizes the weight problem over `\mathcal A = ⊕_t U_{s,t}`. -/
def IsMinimizer (s ηA η : ℝ) (χ : Dispersion) (A : Averager k d) (γ : VisitFn k d) : Prop :=
  InU s d γ ∧ ∀ γ', InU s d γ' → objective s ηA η χ A γ ≤ objective s ηA η χ A γ'

/-- The tuning sequence `η_{\mathcal A} = η = n^{-a}`. -/
def etaSeq (a : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-a)

/-! ## The model of one person -/

/-- One person: observed states, indicators and outcome, and the states and outcome
`X_t^⋆`, `Y_T^⋆` they would have under the regime, on a probability space. -/
structure VisitModel (k : ℕ) (d : Fin (k + 1) → ℕ) (Ω : Type) [MeasurableSpace Ω] where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  X : (t : Fin (k + 1)) → Ω → Fin (d t) → ℝ
  D : Fin (k + 1) → Ω → Bool
  Y : Ω → ℝ
  Xs : (t : Fin (k + 1)) → Ω → Fin (d t) → ℝ
  Ys : Ω → ℝ
  mX : ∀ t, Measurable (X t)
  mD : ∀ t, Measurable (D t)
  mY : Measurable Y
  mXs : ∀ t, Measurable (Xs t)
  mYs : Measurable Ys

attribute [instance] VisitModel.prob

namespace VisitModel

variable {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)

/-- The observed record. -/
def obs (ω : Ω) : Obs k d := (fun t => M.X t ω, fun t => M.D t ω, M.Y ω)

theorem measurable_obs : Measurable M.obs :=
  (Measurable.of_eval M.mX).prodMk ((Measurable.of_eval M.mD).prodMk M.mY)

/-- The law of one observed record. -/
def obsLaw : Measure (Obs k d) := M.P.map M.obs

instance : IsProbabilityMeasure M.obsLaw := by
  unfold obsLaw; infer_instance

/-- The law of a sample of `n` independent people. -/
def sampleLaw (n : ℕ) : Measure (Fin n → Obs k d) := Measure.pi fun _ => M.obsLaw

instance (n : ℕ) : IsProbabilityMeasure (M.sampleLaw n) := by
  unfold sampleLaw; infer_instance

/-- `I_t = 1`: on the regime through visit `t`. -/
def I (t : Fin (k + 1)) (ω : Ω) : Prop := ∀ j : Fin (k + 1), j ≤ t → M.D j ω = true

/-- `I_{t-1} = 1`: on the regime through the visit before `t` (`I_{-1} = 1`). -/
def Iprev (t : Fin (k + 1)) (ω : Ω) : Prop := ∀ j : Fin (k + 1), j < t → M.D j ω = true

/-- `(X_{t+1}^⋆, …, X_{K-1}^⋆, Y_T^⋆)`. -/
def future (t : Fin (k + 1)) (ω : Ω) : ((u : {u : Fin (k + 1) // t < u}) → Fin (d u) → ℝ) × ℝ :=
  (fun u => M.Xs u ω, M.Ys ω)

end VisitModel

/-- `γ_{\dot\psi,t}(x) = 1/∏_{j ≤ t} π_j(x_j)`, `x_j` the coordinate subvector of `x`. -/
def trueWeight (hd : Monotone d) (π : VisitFn k d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) : ℝ :=
  (∏ j : {j : Fin (k + 1) // j ≤ t}, π j.1 (restr hd j.2 x))⁻¹

-- ---- \ref{sec:bellman-main} (the setting and the three assumptions) ----
/-- The setting of `\ref{sec:bellman-main}` and `\ref{sec:bellman-visits}`, and the
consistency, sequential exchangeability and positivity assumptions. `π` is a version of the
adherence propensity `π_t(X_t)`. -/
structure VisitAssumptions {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)
    (hd : Monotone d) (π : VisitFn k d) : Prop where
  -- ---- \ref{prop:bellman-visits} (the visit states) ----
  --> growing history dimensions $d_0 \le \dots \le d_{K-1}$ with $X_t = (L_0, \dots, L_t) \in [0,1]^{d_t}$
  --> $X_j$ is a coordinate subvector of $X_t$
  states_cube : ∀ t ω, M.X t ω ∈ cube (d t)
  nested : ∀ (j t : Fin (k + 1)) (h : j ≤ t) ω, restr hd h (M.X t ω) = M.X j ω
  -- IMPLICIT (convention): the states under the regime live in the same spaces, with the same nesting.
  states_cube_star : ∀ t ω, M.Xs t ω ∈ cube (d t)
  nested_star : ∀ (j t : Fin (k + 1)) (h : j ≤ t) ω, restr hd h (M.Xs t ω) = M.Xs j ω
  -- ---- \ref{sec:bellman-main} (consistency, sequential exchangeability, positivity) ----
  --> A person who has followed the regime through visit $t$
  --> has the states they would have under it through visit $t+1$,
  consistency_start : ∀ ω, M.X 0 ω = M.Xs 0 ω
  consistency_states : ∀ (t : Fin (k + 1)) ω, M.I t ω →
    ∀ u : Fin (k + 1), u.val ≤ t.val + 1 → M.X u ω = M.Xs u ω
  --> and one who follows it throughout has $Y_T = Y_T^\star$.
  consistency_outcome : ∀ ω, M.I (Fin.last k) ω → M.Y ω = M.Ys ω
  -- `π` is the propensity `$\pi_t(X_t) := \P(D_t = 1 \mid X_t,\, I_{t-1} = 1)$` (quoted below).
  propensity : ∀ (t : Fin (k + 1)) (B : Set (Fin (d t) → ℝ)), MeasurableSet B →
    M.P.real {ω | M.Iprev t ω ∧ M.X t ω ∈ B ∧ M.D t ω = true} =
      ∫ ω in {ω | M.Iprev t ω ∧ M.X t ω ∈ B}, π t (M.X t ω) ∂M.P
  --> $(X_{t+1}^\star, \dots, X_{K-1}^\star, Y_T^\star) \perp D_t \mid (X_t,\, I_{t-1} = 1)$ for every $t$.
  -- For a binary `D_t` this independence says
  -- `P(D_t = 1 | X_t, future, I_{t-1} = 1) = π_t(X_t)`, encoded here by its defining identity.
  exchangeability : ∀ (t : Fin (k + 1)) (B : Set (Fin (d t) → ℝ))
    (F : Set (((u : {u : Fin (k + 1) // t < u}) → Fin (d u) → ℝ) × ℝ)),
    MeasurableSet B → MeasurableSet F →
    M.P.real {ω | M.Iprev t ω ∧ M.X t ω ∈ B ∧ M.future t ω ∈ F ∧ M.D t ω = true} =
      ∫ ω in {ω | M.Iprev t ω ∧ M.X t ω ∈ B ∧ M.future t ω ∈ F}, π t (M.X t ω) ∂M.P
  --> And $\pi_t(X_t) := \P(D_t = 1 \mid X_t,\, I_{t-1} = 1)$
  --> is bounded away from zero.
  positivity : ∃ c > 0, ∀ t, ∀ x ∈ cube (d t), c ≤ π t x

-- ---- \ref{prop:bellman-visits} (conditions (i)–(iv)) ----
/-- Conditions (i)–(iv) of `\ref{prop:bellman-visits}` (`thm:bellman-visits` at `1e6277d`). -/
structure VisitConditions {Ω : Type} [MeasurableSpace Ω] (s : ℝ) (M : VisitModel k d Ω)
    (hd : Monotone d) (π : VisitFn k d) (χ : Dispersion) : Prop where
  --> (i)~for each $t \in \{0, \dots, K-1\}$, $\pi_t \in U_{s,t}$ satisfies $\pi_t \ge \underline{\pi} > 0$ on $[0,1]^{d_t}$;
  i_smooth : InU s d π
  i_lower : ∃ πlow > 0, ∀ t, ∀ x ∈ cube (d t), πlow ≤ π t x
  --> (ii)~for each $t$, $m_t(dx) = \P(I_t = 1, X_t \in dx)$ has a
  --> Lebesgue density on $[0,1]^{d_t}$ bounded above and below by positive constants;
  ii_density : ∀ t, ∃ f : (Fin (d t) → ℝ) → ℝ, Measurable f ∧
    ∃ c C : ℝ, 0 < c ∧ (∀ x ∈ cube (d t), c ≤ f x ∧ f x ≤ C) ∧
      ∀ B : Set (Fin (d t) → ℝ), MeasurableSet B →
        M.P {ω | M.I t ω ∧ M.X t ω ∈ B} = ∫⁻ x in B ∩ cube (d t), ENNReal.ofReal (f x)
  --> (iii)~for each $t < K-1$, the transition operator
  --> $(\mathcal{T}_t g)(x) = \E\{g(X_{t+1}) \mid X_t = x,\, I_t = 1\}$
  --> maps $U_{s,t+1}$ to $U_{s,t}$ boundedly;
  iii_transition : ∀ (t : Fin (k + 1)) (ht : t.val + 1 < k + 1),
    ∃ (T : ((Fin (d ⟨t.val + 1, ht⟩) → ℝ) → ℝ) → (Fin (d t) → ℝ) → ℝ) (C : ℝ≥0),
      ∀ g, mixNorm s _ g < ⊤ →
        mixNorm s (d t) (T g) ≤ C * mixNorm s _ g ∧
        ∀ B : Set (Fin (d t) → ℝ), MeasurableSet B →
          ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, g (M.X ⟨t.val + 1, ht⟩ ω) ∂M.P =
            ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, T g (M.X t ω) ∂M.P
  --> and (iv)~$\chi$ is a convex dispersion as in \cref{subsec:bellman-duality}
  --> whose derivative $\dot\chi$ is real-analytic with $\ddot\chi > 0$
  --> on an open neighborhood $U_0 \subseteq \mathrm{int}(\operatorname{dom}\chi)$ of the compact range of $\griesz$.
  iv_dispersion : ∃ U₀ : Set ℝ, IsOpen U₀ ∧
    (⋃ t, trueWeight hd π t '' cube (d t)) ⊆ U₀ ∧
    U₀ ⊆ interior {w | χ.χ w < ⊤} ∧
    DifferentiableOn ℝ χ.real U₀ ∧
    AnalyticOnNhd ℝ (deriv χ.real) U₀ ∧
    ∀ w ∈ U₀, 0 < deriv (deriv χ.real) w

/-- `\hP I_{K-1} = 0`: no one in the sample is on the regime at the last visit. -/
def emptyRisk {n : ℕ} (o : Fin n → Obs k d) : Prop := ∀ i, regB (o i) (Fin.last k) = false

--> (with $\hgamma \equiv 0$ on $\{\hP I_{K-1} = 0\}$)
/-- `γhat` selects the fitted weights `\hat γ` on each sample: a minimizer whenever one exists
off the empty-risk-set event, and `0` on it. The print writes `\argmin`; the statements below hold
for every such selection. -/
def WeightSelection (s a : ℝ) (χ : Dispersion) (γhat : (n : ℕ) → (Fin n → Obs k d) → VisitFn k d) :
    Prop :=
  ∀ n (o : Fin n → Obs k d),
    (emptyRisk o → γhat n o = 0) ∧
    (¬ emptyRisk o → (∃ γ, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (sampleAvg o) γ) →
      IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (sampleAvg o) (γhat n o))

-- ---- \ref{prop:bellman-visits} (Part 1; `thm:bellman-visits` at 1e6277d) ----
-- > Fix $K \ge 1$, growing history dimensions $d_0 \le \dots \le d_{K-1}$ with $X_t = (L_0, \dots, L_t) \in [0,1]^{d_t}$, smoothness $s > 1/2$, and an exponent $a \in \bigl(\frac{1}{2}, (1 + \frac{1}{2s})^{-1}\bigr)$.
-- > \item As $n \to \infty$ along $\eta_\Gamma = \eta = n^{-a}$ (with $\hgamma \equiv 0$ on $\{\hP I_{K-1} = 0\}$),
-- > b(\hgamma) = o_p(n^{-1/2})
-- > \qand \max_{0 \le t < K}\, \|\hgamma_t - \gamma_{\dot\psi,t}\|_\infty = o_p(1)
-- > \|\hgamma - \tilde\gamma\|_\Gamma = o_p(1).
-- (i)–(iv) are in VisitConditions above.
-- proved by: bellmanVisits from VisitEffFinal
/-- **`\ref{prop:bellman-visits}`(1)** at `9b90e58` (was `thm:bellman-visits`), as printed.
`K = k + 1`. The weight problem is `\eqref{eq:bellman-primal-visits}` with `ζ_η`, i.e.
`IsMinimizer s η (2η)`. `X_t ∈ [0,1]^{d_t}` is the full history, with `X_j` the first `d_j`
coordinates (`restr`).
`\tilde γ` is the minimizer of the same problem with population averages (L1891–1893). -/
def BellmanVisits : Prop :=
  ∀ (k : ℕ) (d : Fin (k + 1) → ℕ) (hd : Monotone d) (s a : ℝ),
    1 / 2 < s → 1 / 2 < a → a < (1 + 1 / (2 * s))⁻¹ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (M : VisitModel k d Ω) (π : VisitFn k d) (χ : Dispersion),
    VisitAssumptions M hd π → VisitConditions s M hd π χ →
  ∀ γhat : (n : ℕ) → (Fin n → Obs k d) → VisitFn k d, WeightSelection s a χ γhat →
    -- IMPLICIT (to be discharged: proved, not assumed). `\argmin` and `\tilde\gamma` presume
    -- the minimizers exist: `\hat γ` with probability tending to one off the empty-risk-set
    -- event, `\tilde γ` for all large `n` (`\ref{lem:bellman-duality}`(1)). These are conclusions.
    Tendsto (fun n => M.sampleLaw n {o | ¬ emptyRisk o ∧
      ¬ ∃ γ, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (sampleAvg o) γ}) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∃ γ, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (popAvg M.obsLaw) γ) ∧
    -- `b(\hgamma) = o_p(n^{-1/2})` (quoted above)
    VanishesInProb M.sampleLaw
      (fun n o => ENNReal.ofReal (Real.sqrt n) * bhat s (sampleAvg o) (γhat n o)) ∧
    -- `\max_{0 \le t < K}\, \|\hgamma_t - \gamma_{\dot\psi,t}\|_\infty = o_p(1)` (quoted above)
    VanishesInProb M.sampleLaw
      (fun n o => ⨆ t, supCube (d t) (fun x => γhat n o t x - trueWeight hd π t x)) ∧
    -- `\|\hgamma - \tilde\gamma\|_\Gamma = o_p(1)` (quoted above)
    ∀ γtilde : ℕ → VisitFn k d,
      (∀ᶠ n in atTop, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (popAvg M.obsLaw) (γtilde n)) →
      VanishesInProb M.sampleLaw (fun n o => normA s d (γhat n o - γtilde n))

/-! ## Efficiency at visits -/

-- ---- \ref{eq:stacked-regressions} ----
--> \mu_{K-1}(x) &= \E(Y_T \mid X_{K-1} = x,\ I_{K-1} = 1), \\
--> \mu_t(x) &= \E\{\mu_{t+1}(X_{t+1}) \mid X_t = x,\ I_t = 1\}
/-- `μ` is a version of the chain of regressions: `μ_t(X_t) = E{μ_{t+1}(X_{t+1}) | X_t, I_t = 1}`,
`μ_K(X_K) := Y_T`. -/
def StackedRegressions {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω) (μ : VisitFn k d) :
    Prop :=
  -- IMPLICIT (convention): both sides are integrable on `{I_t = 1}`, so the conditional mean is
  -- defined and the identity below is not satisfied by junk `0` values.
  (∀ t : Fin (k + 1),
    IntegrableOn (fun ω => nextValY μ (M.obs ω) t) {ω | M.I t ω} M.P ∧
    IntegrableOn (fun ω => μ t (M.X t ω)) {ω | M.I t ω} M.P) ∧
  ∀ (t : Fin (k + 1)) (B : Set (Fin (d t) → ℝ)), MeasurableSet B →
    ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, nextValY μ (M.obs ω) t ∂M.P =
      ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, μ t (M.X t ω) ∂M.P

-- ---- \ref{prop:bellman-visits} (Part 2, the variance condition) ----
--> $\Var\{\mu_{t+1}(X_{t+1}) \mid X_t,\, I_t = 1\}$ is bounded for every $t$ (with $\mu_K(X_K) := Y_T$
/-- `Var{μ_{t+1}(X_{t+1}) | X_t, I_t = 1} ≤ C`, in its defining form. The lower integral makes the
bound carry content when the square is not integrable (M0 clause check, D1). -/
def CondVarBounded {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω) (μ : VisitFn k d) :
    Prop :=
  ∃ C : ℝ, ∀ (t : Fin (k + 1)) (B : Set (Fin (d t) → ℝ)), MeasurableSet B →
    ∫⁻ ω in {ω | M.I t ω ∧ M.X t ω ∈ B},
        ENNReal.ofReal ((nextValY μ (M.obs ω) t - μ t (M.X t ω)) ^ 2) ∂M.P ≤
      ENNReal.ofReal C * M.P {ω | M.I t ω ∧ M.X t ω ∈ B}

-- ---- \ref{eq:bellman-dr-discrete} ----
--> \hat\psi_{\mathrm{DR}}
-->   = \hP\,\hat\mu_0(X_0)
-->   + \sum_{t=0}^{K-1}
-->     \hP\bigl[\hgamma_t(X_t)\, I_t\,
-->       \{\hat\mu_{t+1}(X_{t+1}) - \hat\mu_t(X_t)\}\bigr].
/-- `\hat\psi_{DR}` on an evaluation sample `o`, from fitted `\hat μ` and `\hat γ`. -/
def psiDR {n : ℕ} (o : Fin n → Obs k d) (μhat γhat : VisitFn k d) : ℝ :=
  (sampleAvg o).real fun r => μhat 0 (r.1 0) +
    ∑ t, γhat t (r.1 t) * ind (regB r t) * (nextValY μhat r t - μhat t (r.1 t))

-- ---- \ref{prop:bellman-visits} (Part 2, cross-fitting) ----
--> If in addition $\rho(\hat\mu - \mu) = O_p(1)$ on two equal folds
-- (`1e6277d` spelled the procedure out: fit `\hat μ` on one fold, `\hat γ` and `\hat ψ_{DR}` on the other,
-- swap and average. `9b90e58` keeps "on two equal folds" and the cross-fitting of `\ref{sec:estimator}`.)
/-- The cross-fitted estimator on `n = 2m` people split into folds `F₀`, `F₁` by `e`: `\hat μ`
trained on one fold, `\hat γ` fit and `\hat ψ_{DR}` evaluated on the other, swapped, averaged.
`\ref{sec:estimator}` (L1293–1296) partitions independently of the data. Every such partition is
covered here, because the statement is made for every fixed partition `e`. -/
def crossFit (m : ℕ) (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (μhat γhat : (m : ℕ) → (Fin m → Obs k d) → VisitFn k d) (o : Fin (2 * m) → Obs k d) : ℝ :=
  let F₀ : Fin m → Obs k d := fun i => o (e (.inl i))
  let F₁ : Fin m → Obs k d := fun i => o (e (.inr i))
  (psiDR F₁ (μhat m F₀) (γhat m F₁) + psiDR F₀ (μhat m F₁) (γhat m F₀)) / 2

-- ---- \ref{prop:bellman-visits} (Part 2, the influence function) ----
--> \phi_{\mathrm{EIF}}(O)
-->   := \mu_0(X_0) - \psi
-->      + \sum_{t=0}^{K-1} \gamma_{\dot\psi,t}(X_t)\, I_t\,
-->        \{\mu_{t+1}(X_{t+1}) - \mu_t(X_t)\},
/-- `φ_{EIF}`. -/
def eif (hd : Monotone d) (π μ : VisitFn k d) (ψ : ℝ) (r : Obs k d) : ℝ :=
  μ 0 (r.1 0) - ψ + ∑ t, trueWeight hd π t (r.1 t) * ind (regB r t) * (nextValY μ r t - μ t (r.1 t))

-- ---- \ref{prop:bellman-visits} (Part 2; `thm:bellman-efficiency-visits` at 1e6277d) ----
-- > \item If in addition $\rho(\hat\mu - \mu) = O_p(1)$ on two equal folds and $\Var\{\mu_{t+1}(X_{t+1}) \mid X_t,\, I_t = 1\}$ is bounded for every $t$ (with $\mu_K(X_K) := Y_T$ and no running reward, $r \equiv 0$), then
-- > \hat\psi_{\mathrm{DR}} - \psi
-- > = \frac{1}{n}\sum_{i=1}^n \phi_{\mathrm{EIF}}(O_i) + o_p(n^{-1/2})
-- > so $\sqrt{n}(\hat\psi_{\mathrm{DR}} - \psi) \xrightarrow{d} N(0, \P\phi_{\mathrm{EIF}}^2)$
-- NOT FORMALIZED: "attaining the semiparametric efficiency bound"; no printed citation.
-- `r ≡ 0`: the estimator is `psiDR` (no reward), as printed.
-- proved by: bellmanEfficiencyVisits from VisitEffFinal
/-- **`\ref{prop:bellman-visits}`(2)** at `9b90e58` (was `thm:bellman-efficiency-visits`).
The expansion and CLT assume every fitted regression belongs to the mixed Sobolev space.
Canonical efficiency is outside the Lean statement.
`n = 2m`. `\hat μ` and `\hat γ` are fit on folds of size `m`, `\hat γ` at `η = m^{-a}`
(App. F L4418: "on a two-fold split, replace `n` by the fold size `m = n/2`"). -/
def BellmanEfficiencyVisits : Prop :=
  ∀ (k : ℕ) (d : Fin (k + 1) → ℕ) (hd : Monotone d) (s a : ℝ),
    1 / 2 < s → 1 / 2 < a → a < (1 + 1 / (2 * s))⁻¹ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (M : VisitModel k d Ω) (π : VisitFn k d) (χ : Dispersion),
    VisitAssumptions M hd π → VisitConditions s M hd π χ →
  ∀ μ : VisitFn k d, StackedRegressions M μ →
    -- IMPLICIT (convention): `ψ = E Y_T^⋆` is defined, and `Y_T` is integrable on the regime
    -- (`I_{K-1} Y_T`), so the last regression is defined. Nothing is assumed of `Y_T` off the regime.
    Integrable M.Ys M.P → Integrable ({ω | M.I (Fin.last k) ω}.indicator M.Y) M.P →
    CondVarBounded M μ →
  ∀ μhat : (m : ℕ) → (Fin m → Obs k d) → VisitFn k d,
    -- Additional inference premise: every training sample gives a fit in `\mathcal S`
    -- (the fit of `\ref{prop:bellman-moment-ridge}` minimizes over `\mathcal S`).
    (∀ m o, InU s d (μhat m o)) →
    -- `$\rho(\hat\mu - \mu) = O_p(1)$` (quoted above)
    BoundedInProb M.sampleLaw (fun m o => rho s d (μhat m o - μ)) →
  ∀ γhat : (m : ℕ) → (Fin m → Obs k d) → VisitFn k d, WeightSelection s a χ γhat →
  ∀ e : (m : ℕ) → (Fin m ⊕ Fin m ≃ Fin (2 * m)),
    -- IMPLICIT (convention): the estimator is a random variable.
    (∀ m, Measurable (crossFit m (e m) μhat γhat)) →
    let ψ := ∫ ω, M.Ys ω ∂M.P
    let φ := eif hd π μ ψ
    -- IMPLICIT (to be discharged): `φ_{EIF} ∈ L_2`, so the limit variance is not a junk value.
    MemLp φ 2 M.obsLaw ∧
    VanishesInProb (fun m => M.sampleLaw (2 * m)) (fun m o => ENNReal.ofReal
      |Real.sqrt (2 * m : ℕ) * (crossFit m (e m) μhat γhat o - ψ - ((2 * m : ℕ) : ℝ)⁻¹ * ∑ i, φ (o i))|) ∧
    TendstoInDistribution (fun m o => Real.sqrt (2 * m : ℕ) * (crossFit m (e m) μhat γhat o - ψ))
      atTop id (fun m => M.sampleLaw (2 * m)) (gaussianReal 0 (∫ r, φ r ^ 2 ∂M.obsLaw).toNNReal)

end Visits

end SurvivalDynamics

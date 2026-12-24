import Inference.ScreenConditions
import Inference.ScreenInputs
import Inference.ARSpectrum
import Inference.Circular
import Inference.PeriodResidual
import Inference.FoldNoise
import Inference.PlaceboLaw
import Inference.PredictionInputs
import Inference.OracleDefinitions
import Decoupling.ARPremise
import Inference.PanelExtension
import Inference.PaddedIntervals
import InferenceReaderNotation
import Inference.PanelTransfer
import Inference.SpectralSplit

/-!
# Appendices F–G: statements attached to eleven labeled results

Statement-only reader surface for eleven labeled results of `least-squares.tex`
(`thm:qp-coupling` plus the oracle approximation, predictable share and `lem:qp-score` proof step in Appendix F; the Stein bound and six inference
results of Appendix G). Every declaration is a proposition-valued `def` linked to its
proof in `InferenceProofs.lean` via `-- proved by:`. The published inputs (Gaussian
Poincaré, Ross `W₁` Stein bound, Gaussian KL/Pinsker) are proved from `SomeBounds`, so no
declaration takes a borrowed premise. The two Stein bounds use more general hypotheses.
Both score proofs construct their spectral split. The local proof uses a product extension.
The Appendix G rank and fold propositions use the fixed-weight transfer hypotheses.
The prediction intervals in `cftEIV` cover general targets under the global and localized conditions.
Each docstring identifies any additional inputs or restrictions.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace Topology ENNReal ReaderProbability Decoupling.ReaderNotation

namespace Decoupling.Inference

-- proved by: arPredictableShareOfBoundsProof from InferenceProofs
/-- The same conclusion for any supplied positive pair of spectral bounds.
The factor `2πv` scales the bounds by the innovation variance `v`. -/
def arPredictableShareOfBounds {d : ℕ} [NeZero d] (φ : Fin d → ℝ) (fmin fmax : ℝ) : Prop :=
  CausalAR φ → 0 < fmin → fmin ≤ fmax →
    ∀ v : ℝ, 0 < v →
      (∀ m, 1 ≤ m → ∀ x : V m,
        2 * Real.pi * v * fmin * ‖x‖ ^ 2 ≤ ⟪x, op (arCov φ v m) x⟫ ∧
        ⟪x, op (arCov φ v m) x⟫ ≤ 2 * Real.pi * v * fmax * ‖x‖ ^ 2) →
      ∀ ne : ℕ, 1 ≤ ne → ∀ {m k : ℕ} (A : SCData m k), ARCovariances φ v ne A →
        fmin / fmax ≤ 1 - A.σψsq / A.σe2

-- proved by: arPredictableShareExistsProof from InferenceProofs
/-- Lean also constructs a positive pair of spectral bounds for each AR law.
Here both bounds absorb the innovation variance. -/
def arPredictableShareExists {d : ℕ} [NeZero d] (φ : Fin d → ℝ) (v : ℝ) (ne : ℕ) : Prop :=
  CausalAR φ → 0 < v → 1 ≤ ne →
    ∃ fmin fmax : ℝ, 0 < fmin ∧ fmin ≤ fmax ∧
      (∀ m, ∀ x : V m, 2 * Real.pi * fmin * ‖x‖ ^ 2 ≤ ⟪x, op (arCov φ v m) x⟫ ∧
        ⟪x, op (arCov φ v m) x⟫ ≤ 2 * Real.pi * fmax * ‖x‖ ^ 2) ∧
      ∀ {m k : ℕ} (A : SCData m k), ARCovariances φ v ne A →
        fmin / fmax ≤ 1 - A.σψsq / A.σe2

-- proved by: cftEIVGeneralSignalProof from InferenceProofs
/-- **General targets, signal direction.** For either padded set, the joint and
independent draws give coverage after widening by the directional coupling
error `d_coup` plus the absolute post-noise projection `|⟪εₑ, δ̂⟫|`. The last clause
removes an endpoint error under explicit distribution and quantile bounds.
The observed-row results are in `cftEIV`. -/
def cftEIVGeneralSignal (S : SCSeq) : Prop :=
  let «τ̂» := S.«τ̂»; let τ := S.τ; let B := S.B
  let «δ̂» := S.«δ̂»; let εₑ := S.εₑ; let e_post := S.e_post; let σ_τ := S.σ_τ
  (∀ n, 1 ≤ S.η n) → (∀ n, 0 < n → 0 < S.«σ₂²» n) →
  -- Part 2 (global, joint draw)
  (∀ (μ : ∀ n, Measure (V (S.p n) × ℝ)) [∀ n, IsProbabilityMeasure (μ n)]
    (Wtilde δstar : ∀ n, S.Ω n → V (S.p n))
    (ωn γn : ℕ → ℝ) (E : ∀ n, Set (S.Ω n)) {α : ℝ},
    (∀ n, HasLaw (fun ω ↦ (Wtilde n ω, -e_post n ω)) (μ n) (S.P n)) →
    IsQPOptimizer S Wtilde δstar →
    (∀ n, Measurable (S.oracleU n) ∧ Measurable (S.oracleL n)) →
    GlobalPaddingEvent S ωn γn E → 0 < α → α < 1 →
    let cU n ω := quantileOf (μ n) (fun wz ↦ S.padU ωn γn n ω wz.1 + wz.2) (1 - α / 2)
    let cL n ω := quantileOf (μ n) (fun wz ↦ S.padL ωn γn n ω wz.1 + wz.2) (α / 2)
    let rCoup n ω := S.d_coup δstar n ω + |⟪εₑ n ω, «δ̂» n ω⟫|
    let err n := 2 * (S.P n).real (E n)ᶜ
    (∀ n, 0 < n →
      1 - α - err n ≤
        (S.P n).real {ω | «τ̂» n ω + cL n ω - rCoup n ω ≤ τ n + B n ∧
          τ n + B n ≤ «τ̂» n ω + cU n ω + rCoup n ω}) ∧ (err ⟶ 0)) ∧
  -- Part 2 (localized, joint draw)
  (∀ (μ : ∀ n, Measure (V (S.p n) × ℝ)) [∀ n, IsProbabilityMeasure (μ n)]
    (Wtilde δstar : ∀ n, S.Ω n → V (S.p n))
    (stilde rtilde ωn τn : ℕ → ℝ) (Eloc Estar : ∀ n, Set (S.Ω n)) {α : ℝ},
    (∀ n, HasLaw (fun ω ↦ (Wtilde n ω, -e_post n ω)) (μ n) (S.P n)) →
    (∀ n ω, ∀ x ∈ diffSimplex (S.«θ̃» n),
      qpObj (S.Hₙ n) (S.g_pop n) (Wtilde n ω) (δstar n ω) ≤
      qpObj (S.Hₙ n) (S.g_pop n) (Wtilde n ω) x) →
    (∀ n, Measurable (S.oracleULoc stilde rtilde n) ∧ Measurable (S.oracleLLoc stilde rtilde n)) →
    LocalPaddingEvent S stilde rtilde ωn τn δstar Eloc Estar → 0 < α → α < 1 →
    let cU n ω := quantileOf (μ n) (fun wz ↦ S.padULoc ωn stilde τn n ω wz.1 + wz.2) (1 - α / 2)
    let cL n ω := quantileOf (μ n) (fun wz ↦ S.padLLoc ωn stilde τn n ω wz.1 + wz.2) (α / 2)
    let rCoup n ω := S.d_coup δstar n ω + |⟪εₑ n ω, «δ̂» n ω⟫|
    let err n := 2 * ((S.P n).real (Eloc n)ᶜ + (S.P n).real (Estar n)ᶜ)
    (∀ n, 0 < n →
      1 - α - err n ≤
        (S.P n).real {ω | «τ̂» n ω + cL n ω - rCoup n ω ≤ τ n + B n ∧
          τ n + B n ≤ «τ̂» n ω + cU n ω + rCoup n ω}) ∧ (err ⟶ 0)) ∧
  -- Part 2 (global, independent marginals with `ρ_cross² → 0`)
  (∀ (M : ∀ n, V (S.p n) →L[ℝ] V (S.p n)) (αvec : ∀ n, V (S.p n))
    (Wtilde δstar : ∀ n, S.Ω n → V (S.p n))
    (ωn γn : ℕ → ℝ) (E : ∀ n, Set (S.Ω n)) {α : ℝ},
    (∀ n, 0 < σ_τ n) → (∀ n, ‖αvec n‖ ^ 2 < σ_τ n ^ 2) →
    ((fun n ↦ ‖αvec n‖ ^ 2 / σ_τ n ^ 2) ⟶ 0) →
    (∀ n, HasLaw (fun ω ↦ (Wtilde n ω, -e_post n ω)) (jointGaussLaw (M n) (αvec n) (σ_τ n ^ 2)) (S.P n)) →
    IsQPOptimizer S Wtilde δstar →
    (∀ n, Measurable (S.oracleU n) ∧ Measurable (S.oracleL n)) →
    GlobalPaddingEvent S ωn γn E → 0 < α → α < 1 →
    let μProd n := indepGaussProduct (M n) (σ_τ n ^ 2)
    let cU n ω := quantileOf (μProd n) (fun wz ↦ S.padU ωn γn n ω wz.1 + wz.2) (1 - α / 2)
    let cL n ω := quantileOf (μProd n) (fun wz ↦ S.padL ωn γn n ω wz.1 + wz.2) (α / 2)
    let rCoup n ω := S.d_coup δstar n ω + |⟪εₑ n ω, «δ̂» n ω⟫|
    let err n := 2 * (S.P n).real (E n)ᶜ +
      2 * Real.sqrt (-(1 / 2 : ℝ) * Real.log (1 - ‖αvec n‖ ^ 2 / σ_τ n ^ 2))
    (∀ n, 0 < n →
      1 - α - err n ≤
        (S.P n).real {ω | «τ̂» n ω + cL n ω - rCoup n ω ≤ τ n + B n ∧
          τ n + B n ≤ «τ̂» n ω + cU n ω + rCoup n ω}) ∧ (err ⟶ 0)) ∧
  -- Part 2 (localized, independent marginals with `ρ_cross² → 0`)
  (∀ (M : ∀ n, V (S.p n) →L[ℝ] V (S.p n)) (αvec : ∀ n, V (S.p n))
    (Wtilde δstar : ∀ n, S.Ω n → V (S.p n))
    (stilde rtilde ωn τn : ℕ → ℝ) (Eloc Estar : ∀ n, Set (S.Ω n)) {α : ℝ},
    (∀ n, 0 < σ_τ n) → (∀ n, ‖αvec n‖ ^ 2 < σ_τ n ^ 2) →
    ((fun n ↦ ‖αvec n‖ ^ 2 / σ_τ n ^ 2) ⟶ 0) →
    (∀ n, HasLaw (fun ω ↦ (Wtilde n ω, -e_post n ω)) (jointGaussLaw (M n) (αvec n) (σ_τ n ^ 2)) (S.P n)) →
    (∀ n ω, ∀ x ∈ diffSimplex (S.«θ̃» n),
      qpObj (S.Hₙ n) (S.g_pop n) (Wtilde n ω) (δstar n ω) ≤
      qpObj (S.Hₙ n) (S.g_pop n) (Wtilde n ω) x) →
    (∀ n, Measurable (S.oracleULoc stilde rtilde n) ∧ Measurable (S.oracleLLoc stilde rtilde n)) →
    LocalPaddingEvent S stilde rtilde ωn τn δstar Eloc Estar → 0 < α → α < 1 →
    let μProd n := indepGaussProduct (M n) (σ_τ n ^ 2)
    let cU n ω := quantileOf (μProd n) (fun wz ↦ S.padULoc ωn stilde τn n ω wz.1 + wz.2) (1 - α / 2)
    let cL n ω := quantileOf (μProd n) (fun wz ↦ S.padLLoc ωn stilde τn n ω wz.1 + wz.2) (α / 2)
    let rCoup n ω := S.d_coup δstar n ω + |⟪εₑ n ω, «δ̂» n ω⟫|
    let err n := 2 * ((S.P n).real (Eloc n)ᶜ + (S.P n).real (Estar n)ᶜ) +
      2 * Real.sqrt (-(1 / 2 : ℝ) * Real.log (1 - ‖αvec n‖ ^ 2 / σ_τ n ^ 2))
    (∀ n, 0 < n →
      1 - α - err n ≤
        (S.P n).real {ω | «τ̂» n ω + cL n ω - rCoup n ω ≤ τ n + B n ∧
          τ n + B n ≤ «τ̂» n ω + cU n ω + rCoup n ω}) ∧ (err ⟶ 0)) ∧
  -- Parts 2–3: Gaussian-smoothed endpoint removal of `r_coup`
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {αType : Type} [MeasurableSpace αType]
    (μOracle μSim : Measure αType) [IsProbabilityMeasure μOracle] [IsProbabilityMeasure μSim]
    (Zoracle : Ω → αType) (fL fU : αType → ℝ) (target «τ̂_s» cL cU : Ω → ℝ)
    {α δq ηn ξn tv Klip : ℝ} (Egood Ecoup : Set Ω),
    HasLaw Zoracle μOracle P → Measurable fL → Measurable fU →
    0 ≤ ηn → 0 ≤ ξn →
    0 < α / 2 + δq → α / 2 + δq < 1 → 0 < 1 - α / 2 - δq → 1 - α / 2 - δq < 1 →
    (∀ B : Set αType, MeasurableSet B → |μOracle.real B - μSim.real B| ≤ tv) →
    (∀ a b : ℝ, a ≤ b → cdfOf μSim fU b - cdfOf μSim fU a ≤ Klip * (b - a)) →
    (∀ a b : ℝ, a ≤ b → cdfOf μSim fL b - cdfOf μSim fL a ≤ Klip * (b - a)) →
    (∀ ω ∈ Egood, quantileOf μSim fU (1 - α / 2 - δq) - ηn ≤ cU ω) →
    (∀ ω ∈ Egood, cL ω ≤ quantileOf μSim fL (α / 2 + δq) + ηn) →
    (∀ ω ∈ Ecoup, fL (Zoracle ω) - ξn ≤ target ω - «τ̂_s» ω ∧
      target ω - «τ̂_s» ω ≤ fU (Zoracle ω) + ξn) →
    1 - α - 2 * δq - 2 * Klip * (ηn + ξn) - 2 * tv - P.real Egoodᶜ - P.real Ecoupᶜ ≤
      P.real {ω : Ω | «τ̂_s» ω + cL ω ≤ target ω ∧ target ω ≤ «τ̂_s» ω + cU ω})

-- ---- \ref{lem:oracle-pvalue-transfer} ----
-- > \begin{lemma}[Comparison of empirical $p$-values]\label{lem:oracle-pvalue-transfer}
-- > Let $T_n$ and $\tilde T_n$ be observed and fixed-weight test scores with reference scores $u_{n,m}$ and $\tilde u_{n,m}$ for $1\le m\le M_n$. Write
-- > \[
-- > \hat p_n=M_n^{-1}\sum_m\mathbf 1\{u_{n,m}\ge T_n\}
-- > \qquad\text{and}\qquad
-- > \tilde p_n=M_n^{-1}\sum_m\mathbf 1\{\tilde u_{n,m}\ge\tilde T_n\}.
-- > \]
-- > Suppose that
-- > \begin{enumerate}
-- > \item $\abs{T_n-\tilde T_n}=o_P(1)$,
-- > \item $M_n^{-1}\sum_m\P(\abs{u_{n,m}-\tilde u_{n,m}}>\epsilon)\to0$ for every $\epsilon>0$, and
-- > \item $\lim_{\epsilon\downarrow0}\limsup_n M_n^{-1}\sum_m\P(\abs{\tilde u_{n,m}-\tilde T_n}\le\epsilon)=0$.
-- > \end{enumerate}
-- > Then $\hat p_n-\tilde p_n=o_P(1)$.
-- > \end{lemma}
-- proved by: oraclePValueTransferProof from InferenceProofs
/-- **Lemma `\ref{lem:oracle-pvalue-transfer}`** (comparison of empirical `p`-values).
Same statement as printed: items 1–3 give `p̂_n - p̃_n = o_P(1)`; item 3 is `ExpectedNearTies`
(for every `a > 0` some `ε > 0` has the average near-tie probability eventually below `a`),
and `M_n ≥ 1` and measurability of `u, ũ, T̃` are made explicit. -/
def oraclePValueTransfer
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (M : ℕ → ℕ) (T «T̃» : ∀ n, Ω n → ℝ) (u «ũ» : ∀ n, Fin (M n) → Ω n → ℝ) : Prop :=
  let «p̂» n ω := empPValue (fun m ↦ u n m ω) (T n ω)
  let «p̃» n ω := empPValue (fun m ↦ «ũ» n m ω) («T̃» n ω)
  (∀ n, 1 ≤ M n) →
  (∀ n m, Measurable (u n m) ∧ Measurable («ũ» n m)) →
  (∀ n, Measurable («T̃» n)) →
  ((fun n ω ↦ T n ω - «T̃» n ω) =oₚ[P] (fun _ ↦ 1)) →
  (∀ ε > (0 : ℝ),
    (fun n ↦ (M n : ℝ)⁻¹ * ∑ m : Fin (M n), (P n).real {ω | ε < |u n m ω - «ũ» n m ω|}) ⟶ 0) →
  ExpectedNearTies P M «ũ» «T̃» →
  ((fun n ω ↦ «p̂» n ω - «p̃» n ω) =oₚ[P] (fun _ ↦ 1))

-- ---- \ref{prop:cwz-conformal} ----
-- > \begin{proposition}[Block conformal ranks and null calibration]
-- > \label{prop:cwz-conformal}
-- > Suppose Setting~\ref{setting:sc} and conditions 1, 2(a) and 3 of Assumption~\ref{assu:general-sc} hold with $D_a\lesssim\eta\sigmatwo$ and $n_e/n\to0$.
-- > \begin{enumerate}
-- > \item The pre-treatment-fit rank satisfies $\hat p_{\mathrm{conf}}-\tilde p_{\mathrm{conf}}=o_P(1)$. The same holds with circular shifts of the null-adjusted residuals.
-- > \item For the augmented fit, suppose $n_e$ is fixed and $p=o(n)$. Let $D_{a,i}$ denote \eqref{eq:intro-typicality} evaluated at $a_i$. Suppose that for every post-treatment period $i$, $D_{a,i}\lesssim\eta\sigmatwo$, $\var(e_{ij})\lesssim\sigma_e^2$, $\abs{b_i+\tau_i-\tau_{0,i}-a_i'\stheta}\lesssim\sigma_\tau$, and, along the $n$ with $\psi_{col,i}\ne0$, \eqref{eq:krylov-typicality} holds with $h=\psi_{col,i}/\norm{\psi_{col,i}}$ and $\bar\kappa_R\ll\eta^2-1$. Then $\hat p_{\mathrm{conf}}^{\mathrm{aug}}-\tilde p_{\mathrm{conf}}=o_P(1)$. The same conclusion holds with circular shifts of the null-adjusted residuals.
-- > \item Under $H_0$, suppose $\abs{b_e-a_e'\stheta}=o(\sigma_\tau)$. If each unit's noise average over each pre-treatment block $B_m$ has the same variance $\sigma_e^2$ as its post-treatment average, then $\hat p_{\mathrm{conf}}\Rightarrow\operatorname{Unif}(0,1)$.
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: cwzConformalProof from InferenceProofs
/-- **Proposition `\ref{prop:cwz-conformal}`** (Parts 1–3).
For each augmented period, `PeriodPanel` specifies the common pre-treatment
data and the Gaussian row law with its variance, signal, bias and predictor
conditions. Part 2 derives the norm and residual bounds and measurability.
`WithCircular` includes arbitrary comparison indicators for the shifts
crossing a boundary. -/
def cwzConformal (S : SCSeq) (R : ℕ → ℕ) (K : ∀ n, Submodule ℝ (V n)) : Prop :=
  let X := S.X; let y := S.y; let L := S.L; let p := S.p
  let aₑ := S.aₑ; let bₑ := S.bₑ; let τ := S.τ
  let εₑ := S.εₑ; let νₑ := S.νₑ
  let σ_τ := S.σ_τ
  TransferPanel S R K →
  -- Part 1: Pre-treatment-fit conformal rank transfer
  (∀ (ne : ℕ → ℕ) (hne_le : ∀ n, ne n ≤ n) (τ₀ : ℕ → ℝ),
    (∀ n, 0 < n → 1 ≤ ne n) → ((fun n ↦ (ne n : ℝ)) ≪ (fun n ↦ (n : ℝ))) →
    WithCircular S.P ne (S.prefitConformalP ne hne_le τ₀)
      (S.oracleConformalP ne hne_le τ₀)) ∧
  -- Part 2: Augmented-fit conformal rank transfer (`p ≪ n`, fixed `n_e ≥ 1`)
  (∀ (ne : ℕ) (_ : 1 ≤ ne)
    (ai : ∀ n, Fin ne → V (p n)) (εi : ∀ n, Fin ne → S.Ω n → V (p n))
    (yi : ∀ n, Fin ne → S.Ω n → ℝ) (τ0i : ℕ → Fin ne → ℝ)
    (θaug : ∀ n, S.Ω n → V (p n)),
    let τ0bar n := (ne : ℝ)⁻¹ * ∑ i : Fin ne, τ0i n i
    ((fun n ↦ (p n : ℝ)) ≪ (fun n ↦ (n : ℝ))) →
    (∀ n, (ne : ℝ)⁻¹ • ∑ i : Fin ne, ai n i = aₑ n) →
    (∀ n ω, (ne : ℝ)⁻¹ • ∑ i : Fin ne, εi n i ω = εₑ n ω) →
    (∀ n ω, (ne : ℝ)⁻¹ * ∑ i : Fin ne, (yi n i ω - τ0i n i) = (τ n + bₑ n + νₑ n ω) - τ0bar n) →
    (∀ i, PeriodPanel S R K (fun n ↦ ai n i) (fun n ↦ εi n i)
      (fun n ω ↦ yi n i ω - τ0i n i)) →
    (∀ n ω, θaug n ω ∈ simplex (p n) ∧ ∀ θ ∈ simplex (p n),
      scLoss (X n ω) (y n ω) (L n) (θaug n ω) +
        ∑ i : Fin ne, (⟪ai n i + εi n i ω, θaug n ω⟫ - (yi n i ω - τ0i n i)) ^ 2 ≤
      scLoss (X n ω) (y n ω) (L n) θ +
        ∑ i : Fin ne, (⟪ai n i + εi n i ω, θ⟫ - (yi n i ω - τ0i n i)) ^ 2) →
    WithCircular S.P (fun n ↦ min ne n) (S.augConformalP ne θaug τ0bar)
      (S.oracleConformalP (fun n ↦ min ne n) (Nat.min_le_right ne) τ0bar)) ∧
  -- Part 3: Uniform null calibration under common block variance and negligible bias
  (∀ (b : ℕ → ℕ) (hb : ∀ n, b n ≤ n) {α : ℝ},
    (∀ n, 0 < n → 1 ≤ b n) → ((fun n ↦ (b n : ℝ)) ≪ (fun n ↦ (n : ℝ))) →
    S.CommonBlockVariance b hb → (S.B ≪ σ_τ) → 0 < α → α < 1 →
    ((fun n ↦ (S.P n).real {ω | S.prefitConformalP b hb τ n ω ≤ α}) ⟶ α))

-- ---- \ref{prop:cwz-ttest} ----
-- > \begin{proposition}[Fixed-weight limit for the matched-block $t$-statistic]
-- > \label{prop:cwz-ttest}
-- > Fix $K\ge 2$ and a post-treatment horizon $n_e\ge 1$.
-- > Suppose that for every fold $k$ the training panel $(X_{I_{-k}},y_{I_{-k}})$ satisfies Setting~\ref{setting:sc} and conditions 1, 2(a) and 3 of Assumption~\ref{assu:general-sc} both with target row $(x_e',y_e)$ and $D_{a,k}\lesssim\eta\sigma_{2,-k}$ and with target row $(\bar x_{I_k}',\bar y_{I_k})$ and $D_{\bar a_{I_k},k}\lesssim\eta\sigma_{2,-k}$, and that $\sigma_{\tau,k}\lesssim\sigma_\tau$ and $\bar\sigma_{\tau,k}\lesssim\sigma_\tau$.
-- > \begin{enumerate}
-- > \item The fitted and fixed-weight fold contrasts satisfy
-- > \[
-- > \max_{1\le k\le K}\abs{\hat\tau^{(k)}-\tilde\tau^{(k)}}=o_P(\sigma_\tau).
-- > \]
-- > \item If $\sigma_\tau/\tilde s_K=O_P(1)$ and $(\bar{\tilde\tau}_K-\tau_0)/\tilde s_K=O_P(1)$, then $\hat t_K(\tau_0)-\tilde t_K(\tau_0)=o_P(1)$.
-- > \item If under $H_0$ there are deterministic $v_n\asymp\sigma_\tau$ such that
-- > \[
-- > \big((\tilde\tau^{(k)}-\tau_0)/v_n\big)_{k=1}^K
-- > \ \Rightarrow\ (Z_0-Z_k)_{k=1}^K
-- > \qquad\text{where } Z_0,\ldots,Z_K\ \text{are independent standard normals},
-- > \]
-- > then $\hat t_K(\tau_0)\Rightarrow t_{K-1}$.
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: cwzTTestProof from InferenceProofs
/-- **Proposition `\ref{prop:cwz-ttest}`** (Parts 1–3, `K = d + 1`).
Lean proves the three conclusions when every post and held-out error has the
law of the corresponding contrast difference in a transfer panel
with comparable noise scale. Part 2 states the first ratio bound
in tail form, so that a zero standard deviation counts as an exceedance.
Part 3 only needs `σ_τ ≲ v`. -/
def cwzTTest
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ) (σ_τ τ₀ : ℕ → ℝ) («τ̂» «τ̃» post held : ∀ n, Ω n → Fin (d + 1) → ℝ) : Prop :=
  0 < d → (∀ n, 0 < σ_τ n) →
  (∀ n ω k, «τ̂» n ω k - «τ̃» n ω k = post n ω k - held n ω k) →
  (∀ k, PanelError contrastError P σ_τ (fun n ω ↦ post n ω k)) →
  (∀ k, PanelError contrastError P σ_τ (fun n ω ↦ held n ω k)) →
  -- Part 1: Uniform fold-contrast transfer
  ((fun n ω ↦ ⨆ k : Fin (d + 1), |«τ̂» n ω k - «τ̃» n ω k|) =oₚ[P] σ_τ) ∧
  -- Part 2: Studentized `t`-statistic transfer
  (RatioTight P σ_τ (fun n ω ↦ foldSD («τ̃» n ω)) →
    ((fun n ω ↦ (foldMean («τ̃» n ω) - τ₀ n) / foldSD («τ̃» n ω)) =Oₚ[P] (fun _ ↦ 1)) →
    ((fun n ω ↦ ttestStat («τ̂» n ω) (τ₀ n) - ttestStat («τ̃» n ω) (τ₀ n)) =oₚ[P] (fun _ ↦ 1))) ∧
  -- Part 3: Student `t_d` null limit
  (∀ (v : ℕ → ℝ), (∀ n, 0 < v n) → (∀ n, AEMeasurable («τ̂» n) (P n)) →
    (∃ C > (0 : ℝ), ∀ᶠ n in atTop, σ_τ n ≤ C * v n) →
    TendstoInDistribution (fun n ω i ↦ («τ̃» n ω i - τ₀ n) / v n) atTop
      (fun x : ℝ × V (d + 1) ↦ fun i ↦ x.1 - x.2 i) P ((gaussianReal 0 1).prod (stdGaussian _)) →
    TendstoInDistribution (fun n ω ↦ ttestStat («τ̂» n ω) (τ₀ n)) atTop id P (studentLaw d))

-- ---- \ref{prop:adh-permutation} ----
-- > \begin{proposition}[Fixed-weight limit for unit-placebo ranks]
-- > \label{prop:adh-permutation}
-- > Take $p_e=1$ and $p\ge 2$ in the Gaussian panel model \eqref{eq:sc-synthdid-model} with $\eta>1$, with $\lambda_{\min}(\Sigmacol)$, $\sigmainf^2$, and $\sigma_e^2$ bounded above and away from zero, and with $H_0:\tau=0$.
-- > For each $j\in\set{0,1,\dots,p}$, define $D_{a,j}$ as in \eqref{eq:intro-typicality} using $(A^{(-j)},a_{e,-j})$.
-- > Suppose there exist a deterministic subset of units $\mathcal{J}_n\subseteq\set{0,1,\dots,p}$ with $0\in\mathcal{J}_n$ and $\abs{\mathcal{J}_n}/(p+1)\to 1$, integers $R=R_n\ge 0$, constants $C_D,C_K<\infty$, and a sequence $\beta_n\to 0$ such that:
-- > \begin{enumerate}
-- > \item $\log(2p)\log n\ll n$, $R\lesssim n/\sqrt{\log n}$, $\sqrt{\log(2p)/n}+R/n\ll\eta^2-1$ along the $n$ with $\psi_{col}\ne0$, and $\sigma_n:=\sup_{j\in\mathcal{J}_n}\sigma_{R+1}(A^{(-j)})$ satisfies $\sigma_n\ll\sqrt{n/\log(2p)}$ and $R\sigma_n\ll n$;
-- > \item for all sufficiently large $n$ and every $j\in\mathcal{J}_n$, the leave-one-unit-out population problem satisfies $n^{-1/2}\norm{A^{(-j)}\stheta^{(-j)}-a_{\cdot j}}\le\beta_n\sigma_e$, $D_{a,j}\le C_D\,\eta\sigmatwo$, and the Krylov-space typicality bound \eqref{eq:krylov-typicality} holds on $\operatorname{col}[A_R^{(-j)},a_{\cdot j}]$ with the common constant $C_K$.
-- > \end{enumerate}
-- > Then the following conclusions hold.
-- > \begin{enumerate}
-- > \item[(a)] If \eqref{eq:placebo-near-tie} holds for $s_j=\abs{\tilde\tau_j}/\sigma_e$, then $\hat p_{\mathrm{perm}}-\tilde p_{\mathrm{perm}}=o_P(1)$.
-- > \item[(b)] Suppose $\sup_{j\in\mathcal J_n}\abs{a_{e,j}-a_{e,-j}'\stheta^{(-j)}}\lesssim\sigma_e$. If \eqref{eq:placebo-near-tie} holds for $s_j=\abs{\tilde\tau_j}/\widetilde{\mathrm{RMSPE}}_j$, then $\hat p_{\mathrm{perm}}^{\mathrm{RMSPE}}-\tilde p_{\mathrm{perm}}^{\mathrm{RMSPE}}=o_P(1)$.
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: adhPermutationProof from InferenceProofs
/-- **Proposition `\ref{prop:adh-permutation}`** (Parts (a)–(b)).
Both parts assume measurable fitted and population contrasts for every
unit. Only part (b) also assumes measurability of both RMSPEs for every
unit. Lean proves both rank comparisons under the transfer conditions. Each deterministic
sequence of good units has the corresponding panel error law. This gives uniform
contrast and RMSPE transfer. Part (b) derives tightness of the post contrasts
and lower-tail control of the pre-treatment errors from the leave-one-out
Gaussian laws with one treated unit and bounded post bias. -/
def adhPermutation
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (p : ℕ → ℕ) (σₑ : ℕ → ℝ)
    («τ̂» «τ̃» : ∀ n, Fin (p n + 1) → Ω n → ℝ)
    (J : ∀ n, Finset (Fin (p n + 1))) : Prop :=
  (∀ n, 2 ≤ p n) →
  (∀ n j, Measurable («τ̂» n j) ∧ Measurable («τ̃» n j)) →
  (∀ n, (0 : Fin (p n + 1)) ∈ J n) →
  ((fun n ↦ ((J n).card : ℝ) / ((p n : ℝ) + 1)) ⟶ 1) →
  (∀ j : ∀ n, {j // j ∈ J n},
    PanelError contrastError P σₑ (fun n ω ↦ «τ̂» n (j n).1 ω - «τ̃» n (j n).1 ω)) →
  -- Part (a): Raw placebo rank transfer
  ((∀ n, 0 < σₑ n) →
    ExpectedNearTies P p (fun n j ω ↦ |«τ̃» n j.succ ω| / σₑ n) (fun n ω ↦ |«τ̃» n 0 ω| / σₑ n) →
    ((fun n ω ↦ permPValue (fun j ↦ |«τ̂» n j ω|) - permPValue (fun j ↦ |«τ̃» n j ω|))
      =oₚ[P] (fun _ ↦ 1))) ∧
  -- Part (b): RMSPE-ratio placebo rank transfer
  (∀ (rmspeHat rmspeTilde : ∀ n, Fin (p n + 1) → Ω n → ℝ),
    (∃ c > (0 : ℝ), ∀ n, c ≤ σₑ n) → (∃ C : ℝ, ∀ n, σₑ n ≤ C) →
    (∀ n j, Measurable (rmspeHat n j) ∧ Measurable (rmspeTilde n j)) →
    (∀ j : ∀ n, {j // j ∈ J n}, PanelError rmspeError P (fun _ ↦ 1)
      (fun n ω ↦ rmspeHat n (j n).1 ω - rmspeTilde n (j n).1 ω)) →
    PlaceboLaw P J «τ̃» rmspeTilde →
    ExpectedNearTies P p (fun n j ω ↦ |«τ̃» n j.succ ω| / rmspeTilde n j.succ ω)
      (fun n ω ↦ |«τ̃» n 0 ω| / rmspeTilde n 0 ω) →
    ((fun n ω ↦ permPValue (fun j ↦ |«τ̂» n j ω| / rmspeHat n j ω) -
        permPValue (fun j ↦ |«τ̃» n j ω| / rmspeTilde n j ω)) =oₚ[P] (fun _ ↦ 1)))

-- ---- \ref{lem:stein-w1} ----
-- > \begin{lemma}[Wasserstein-$1$ Stein bound; Theorem~3.1 of \citealt{ross2011fundamentals}]
-- > \label{lem:stein-w1}
-- > If $W$ is an integrable real-valued random variable and $Z\sim N(0,1)$, and $\mathcal{F}=\set{f:\norm{f}_\infty\le 2,\,\norm{f'}_\infty\le\sqrt{2/\pi},\,\norm{f''}_\infty\le 2}$, then the Wasserstein-$1$ distance satisfies
-- > \[
-- > d_W(W,Z):=\sup_{\norm{h}_{\mathrm{Lip}}\le 1}\abs{\E[h(W)-h(Z)]}\le\sup_{f\in\mathcal{F}}\abs{\E[f'(W)-Wf(W)]}.
-- proved by: steinW1BoundProof from InferenceProofs
/-- **Ross's Stein bound** (`lem:stein-w1`). Lean proves the inequality for every
common upper bound `B` on the Stein discrepancies. It suffices to test twice
continuously differentiable functions. As in the paper, `W` has a finite
first moment. The two Lipschitz test integrals are finite by linear growth. -/
def steinW1Bound {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ) (B : ℝ) : Prop :=
  Integrable W P →
  (∀ f : ℝ → ℝ, SteinTestClass f →
    |∫ ω, (deriv f (W ω) - W ω * f (W ω)) ∂P| ≤ B) →
  ∀ h : ℝ → ℝ, LipschitzWith 1 h →
    Integrable (fun ω ↦ h (W ω)) P → Integrable h (gaussianReal 0 1) →
    |∫ ω, h (W ω) ∂P - ∫ z, h z ∂(gaussianReal 0 1)| ≤ B

-- ---- \ref{lem:qp-score} (proof: weighted centered chi-square bound) ----
-- > d_W(Z,N(0,1))\le 3\sum_{l=1}^{2n}\E\abs{Y_l}^3
-- > \le\frac{3\cdot 22}{\sigma_S^3}\sum_{l=1}^{2n}\abs{\mu_l}^3
-- > \le 24\,\frac{\norm{M}}{\norm{M}_F}
-- proved by: steinW1Chi2BoundProof from InferenceProofs
/-- Quantitative `W₁` bound `d_W(Z, N(0,1)) ≤ 24 (max |μ_k|) / ‖μ‖₂`, proved from Ross (2011)
Theorem 3.1 (`steinW1`). Lean proves all three inequalities of the quoted display (with
`‖M‖ = max|μ_k|`, `‖M‖_F = ‖μ‖₂`) for any summands with `E X_k = 0`, `E X_k² = 2`,
`E|X_k|³ ≤ 22` and each `X_k` independent of the weighted sum of the others, which includes the
paper's `X_k = g_k² - 1`. -/
def steinW1Chi2Bound
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (μ : Fin m → ℝ) (X : Fin m → Ω → ℝ) : Prop :=
  let σ_S : ℝ := Real.sqrt (2 * ∑ k : Fin m, (μ k) ^ 2)
  let Z : Ω → ℝ := fun ω ↦ σ_S⁻¹ * ∑ k : Fin m, μ k * X k ω
  0 < ∑ k : Fin m, (μ k) ^ 2 →
  (∀ k, Measurable (X k) ∧ ∫ ω, X k ω ∂P = 0 ∧ ∫ ω, (X k ω) ^ 2 ∂P = 2 ∧
    ∫ ω, |X k ω| ^ 3 ∂P ≤ 22 ∧
    Integrable (fun ω ↦ |X k ω| ^ 3) P ∧ Integrable (fun ω ↦ (X k ω) ^ 2) P ∧ Integrable (X k) P ∧
    IndepFun (X k) (fun ω ↦ ∑ j ∈ Finset.univ.erase k, μ j * X j ω) P) →
  ∀ h : ℝ → ℝ, LipschitzWith 1 h →
    Integrable (fun ω ↦ h (Z ω)) P → Integrable h (gaussianReal 0 1) →
    |∫ ω, h (Z ω) ∂P - ∫ z, h z ∂(gaussianReal 0 1)| ≤
      3 * (∑ k : Fin m, ∫ ω, |(σ_S⁻¹ * μ k) * X k ω| ^ 3 ∂P) ∧
    3 * (∑ k : Fin m, ∫ ω, |(σ_S⁻¹ * μ k) * X k ω| ^ 3 ∂P) ≤
      (66 / σ_S ^ 3) * (∑ k : Fin m, |μ k| ^ 3) ∧
    (66 / σ_S ^ 3) * (∑ k : Fin m, |μ k| ^ 3) ≤
      24 * ((⨆ k : Fin m, |μ k|) / Real.sqrt (∑ k : Fin m, (μ k) ^ 2))

-- ---- \ref{thm:qp-coupling} ----
-- > \begin{theorem}[Gaussian quadratic-program approximation to the weight error]
-- > \label{thm:qp-coupling}
-- > In the setting above, assume as $n\to\infty$ that $\lambda_{\min}(\Sigmacol)$ and $\sigmainf^2$ are bounded above and away from zero, that $n^{-1/2}\norm{A\stheta-b}\lesssim\sigmainf\peff^{-1/2}$, and that there are integers $R=R_n\ge 0$ satisfying $\sigma_{R+1}(A)\ll\sqrt{n}$.
-- > In each of the following regimes we can couple $(W_n,e_{\mathrm{post}})$ to a jointly Gaussian pair $(\tilde W_n,e_{\mathrm{post}})$ with the same mean and covariance, where $e_{\mathrm{post}}=\nu_e-\varepsilon_e'\stheta$, such that
-- > \[
-- > \delta^\star=\argmin_{\delta\in\Delta}\{\delta'H_n\delta+2(g_{\mathrm{pop}}+\tilde W_n)'\delta\}
-- > \]
-- > satisfies:
-- > \begin{enumerate}
-- > \item If $p+R\ll n$,
-- > \begin{equation}
-- > \label{eq:qp-coupling-bound}
-- > \norm{\hdelta-\delta^\star}_{H_n}
-- > =O_P\!\left(\sqrt{\frac{p+R}{n}}+\frac{\sigma_{R+1}(A)}{\sqrt{n}}\right)\norm{\delta^\star}_{H_n}
-- >  +O_P\!\left(\sqrt{\frac{p}{n\,\peff}}\right).
-- > \end{equation}
-- > \item If $\peff\log(2p)\ll n$ and $R\ll n$, then with
-- > \[
-- > n s_n^2=\sigmainf^2\left\{\sqrt{\frac{n\log(2p)}{\peff}}+\frac{R}{\peff}\right\},
-- > \]
-- > both $\norm{\hdelta}_{H_n}$ and $\norm{\delta^\star}_{H_n}$ are $O_P(\sqrt n\,s_n)$ and
-- > \begin{equation}
-- > \label{eq:qp-coupling-bound-highdim}
-- > \begin{aligned}
-- > \norm{\hdelta-\delta^\star}_{H_n}&=O_P(\varepsilon_n^{\mathrm{loc}}\sqrt{n}\,s_n)\\
-- > \text{where}\qquad\varepsilon_n^{\mathrm{loc}}&=
-- >  \left(\frac{\peff\log(2p)}{n}\right)^{1/8}
-- >  +\left(\frac Rn\right)^{1/4}
-- >  +\left(\frac{\sigma_{R+1}(A)}{\sqrt n}\right)^{1/2}\to0 .
-- > \end{aligned}
-- > \end{equation}
-- > \end{enumerate}
-- > In either case, for any post-treatment signal vector $a_e\in\R^p$,
-- > \[
-- > \abs{a_e'(\hdelta-\delta^\star)}\le\frac{D_a}{\sqrt{n}\,\eta\sigmatwo}\norm{\hdelta-\delta^\star}_{H_n}.
-- > \]
-- > \end{theorem}
-- proved by: qpCouplingProof from InferenceProofs
/-- **Theorem `\ref{thm:qp-coupling}`** (Parts 1–2, `η_n ≥ 1`). Lean proves the joint
Gaussian law with the post-treatment error and equality of all projected variances,
the global score and Hessian bounds and comparison on `{E_H ≤ 1/2}`, both localized
optimizer rates, the comparison rate and the final display. The proof constructs the independent
modes from the panel. Part 1 takes positive donor and treated counts and a rank
approximation. Part 2 takes at least two donors and one treated unit. It works
on two independent copies of the panel, using the first copy for the observations,
fit and post error. Only the linear replacement uses the second copy. The local
scale can be any positive sequence satisfying the displayed lower bound. -/
def qpCoupling (S : SCSeq) (R : ℕ → ℕ) (K : ∀ n, Submodule ℝ (V n)) : Prop :=
  let Hₙ := S.Hₙ; let Wₙ := S.Wₙ; let «δ̂» := S.«δ̂»; let «θ̃» := S.«θ̃»
  let p := S.p; let p_eff := S.p_eff; let σ_tail := S.σ_tail R
  let EH := S.relHessErr K R
  (∀ n, 1 ≤ S.η n) → BoundedSpectrum S → (σ_tail ≪ (fun n ↦ Real.sqrt n)) →
  (∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      ‖S.A n («θ̃» n) - S.b n‖ ≤ Real.sqrt n * Real.sqrt C * Real.sqrt ((p_eff n)⁻¹)) →
  -- Part 1: Global regime (`p + R ≪ n`)
  ((∀ n, 1 ≤ p n) → (∀ n, 1 ≤ S.pₑ n) → S.RankApproxSeq R K →
    ((fun n ↦ (p n : ℝ) + (R n : ℝ)) ≪ (fun n ↦ (n : ℝ))) →
    (EH =Oₚ[S.P] (fun n ↦ Real.sqrt (((p n : ℝ) + (R n : ℝ)) / n) + σ_tail n / Real.sqrt n)) ∧
    (EH =oₚ[S.P] (fun _ ↦ 1)) ∧
    ∃ (Wtilde : ∀ n, S.Ω n → V (p n)) (δstar : ∀ n, S.Ω n → V (p n)),
      (∀ᶠ n in atTop, GaussianReplacement (S.P n)
        (fun ω ↦ (Wₙ n ω, S.e_post n ω)) (fun ω ↦ (Wtilde n ω, S.e_post n ω))) ∧
      ((fun n ω ↦ hDualNorm (Hₙ n) (Wₙ n ω - Wtilde n ω)) =Oₚ[S.P]
        (fun n ↦ Real.sqrt ((p n : ℝ) / ((n : ℝ) * p_eff n)))) ∧
      IsQPOptimizer S Wtilde δstar ∧
      (∀ n, 0 < n → ∀ ω, EH n ω ≤ 1 / 2 →
        hNorm (Hₙ n) («δ̂» n ω - δstar n ω) ≤
          4 * EH n ω * hNorm (Hₙ n) (δstar n ω) +
            (1 + 4 * EH n ω) * hDualNorm (Hₙ n) (Wₙ n ω - Wtilde n ω)) ∧
      (∀ n, 0 < n → ∀ ω (a : V (p n)),
        |⟪a, «δ̂» n ω - δstar n ω⟫| ≤ S.d_coupAt n a («δ̂» n ω - δstar n ω))) ∧
  -- Part 2: Localized regime (`p_eff log(2p) ≪ n`, `R ≪ n`)
  (∀ (sn : ℕ → ℝ) (cs : ℝ),
    (∀ n, 2 ≤ p n ∧ 1 ≤ S.pₑ n) →
    ((fun n ↦ p_eff n * Real.log (2 * (p n : ℝ))) ≪ (fun n ↦ (n : ℝ))) →
    ((fun n ↦ (R n : ℝ)) ≪ (fun n ↦ (n : ℝ))) →
    (∀ n, 0 < sn n) → 0 < cs →
    (∀ᶠ n : ℕ in atTop,
      cs * (Real.sqrt ((n : ℝ) * Real.log (2 * (p n : ℝ)) / p_eff n) +
        ((R n : ℝ) + 1) / p_eff n) ≤ (n : ℝ) * sn n ^ 2) →
    let T := extendPanel S
    (epsLoc S R ⟶ 0) ∧
    ((fun n ω ↦ hNorm (Hₙ n) (T.«δ̂» n ω)) =Oₚ[T.P] (fun n ↦ Real.sqrt n * sn n)) ∧
    ∃ (Wtilde : ∀ n, T.Ω n → V (p n)) (δstar : ∀ n, T.Ω n → V (p n)),
      (∀ᶠ n in atTop, GaussianReplacement (T.P n)
        (fun ω ↦ (T.Wₙ n ω, T.e_post n ω)) (fun ω ↦ (Wtilde n ω, T.e_post n ω))) ∧
      IsQPOptimizer T Wtilde δstar ∧
      ((fun n ω ↦ hNorm (Hₙ n) (δstar n ω)) =Oₚ[T.P] (fun n ↦ Real.sqrt n * sn n)) ∧
      ((fun n ω ↦ hNorm (Hₙ n) (T.«δ̂» n ω - δstar n ω)) =Oₚ[T.P]
        (fun n ↦ epsLoc S R n * Real.sqrt n * sn n)) ∧
      (∀ n, 0 < n → ∀ ω (a : V (p n)),
        |⟪a, T.«δ̂» n ω - δstar n ω⟫| ≤ S.d_coupAt n a (T.«δ̂» n ω - δstar n ω)) ∧
      Screen.ScoreControl T sn Wtilde)

-- ---- \ref{prop:oracle-approximation} ----
-- > \begin{proposition}[Convergence to the limit]
-- > \label{prop:oracle-approximation}
-- > In Setting~\ref{setting:sc}, suppose conditions 1, 2(a) and 3 of Assumption~\ref{assu:general-sc} hold. Let $\tilde W_n$ and $\delta^\star$ be as in part~2 of \Cref{thm:qp-coupling}, and set
-- > \[
-- > G=2\tilde W_n,
-- > \qquad
-- > \check\theta=\stheta+\delta^\star
-- > \qquad\text{and}\qquad
-- > \check\tau=\tilde\tau-a_e'(\check\theta-\stheta).
-- > \]
-- > Then $G$, $\check\theta$ and $\check\tau$ are as in \eqref{eq:sc-weights}, and the following hold.
-- > \begin{enumerate}
-- > \item The weight error satisfies $a_e'(\check\theta-\stheta)=O_P\{\sigma_\tau(n\bar\kappa_R/\neff)^{1/2}\}$.
-- > \item If $\varepsilon_n^{\mathrm{loc}}D_as_n\ll\eta\sigmatwo\sigma_\tau$, with $s_n$ and $\varepsilon_n^{\mathrm{loc}}$ as in part~2 of \Cref{thm:qp-coupling}, then $\hat\tau-\check\tau=o_P(\sigma_\tau)$. Condition 2(b) of Assumption~\ref{assu:general-sc} implies this hypothesis.
-- > \item If $\sigma_\psi<\sigma_e$, the distribution function of $\check\tau/\sigma_\tau$ is Lipschitz with constant $\{2\pi(1-\sigma_\psi^2/\sigma_e^2)\}^{-1/2}$.
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: oracleApproximationProof from InferenceProofs
/-- **Convergence to the limit.** Lean proves the three conclusions
under conditions 1, 2(a) and 3 of Assumption 2. The localized coupling uses
`s_n = σ_τ √κ̄_R` for positive n. The small-error hypothesis uses this
choice, and condition 2(b) implies it. The interval bound applies at each
sufficiently large n with positive residual variance. -/
def oracleApproximation (S : SCSeq) (R : ℕ → ℕ) (K : ∀ n, Submodule ℝ (V n)) : Prop :=
  Oracle.Panel S R K →
    let T := extendPanel S
    ∃ W δ, Oracle.Approximation T R W δ

-- ---- \ref{lem:ard-predictable-share} ----
-- > \begin{lemma}[Predictable share under autoregressive noise]
-- > \label{lem:ard-predictable-share}
-- > In the setting of \Cref{lem:ard-facts}, with $\sigma_\psi^2=\psi_{col}'\Sigmacol\psi_{col}$, every $n\ge1$ and $n_e\ge1$ satisfy $1-\sigma_\psi^2/\sigma_e^2\ge f_{\min}/f_{\max}$.
-- > \end{lemma}
-- proved by: arPredictableShareProof from InferenceProofs
/-- **Predictable share under autoregressive noise.** The extrema of the
unit-innovation density on the frequency circle depend only on `φ`. Lean
proves the covariance bounds at these extrema from causality. -/
def arPredictableShare {d : ℕ} [NeZero d] (φ : Fin d → ℝ) : Prop :=
  CausalAR φ → ∃ fmin fmax : ℝ,
    IsLeast (Set.range (AR.density φ)) fmin ∧ IsGreatest (Set.range (AR.density φ)) fmax ∧
    ∀ v : ℝ, 0 < v → ∀ ne : ℕ, 1 ≤ ne → ∀ {m k : ℕ} (A : SCData m k),
      ARCovariances φ v ne A → fmin / fmax ≤ 1 - A.σψsq / A.σe2

-- ---- \ref{cor:cft-eiv} ----
-- > \begin{corollary}[Marginal prediction bounds with a Gaussian score]\label{cor:cft-eiv}
-- > Suppose the assumptions of \Cref{thm:qp-coupling} hold together with either (G) $p+R\ll n$, $\widehat{\mathcal D}(w)$ is the global set, and its tuning sequences satisfy \eqref{eq:cft-valid-global}, or (L) $\peff\log(2p)\ll n$ and $R\ll n$, $\widehat{\mathcal D}(w)$ is the localized set, and its tuning sequences satisfy \eqref{eq:cft-valid-local}. Let $\tilde W_n$ and $\delta^\star$ be as in part~1 of \Cref{thm:qp-coupling} under (G) and as in part~2 under (L). Fix $\alpha\in(0,1)$, write $B=b_e-a_e'\stheta$, and for $\sigma_\tau>0$ set
-- > \[
-- > d_{\mathrm{coup}}=\frac{D_a}{\sqrt n\,\eta\sigmatwo}\norm{\hdelta-\delta^\star}_{H_n}
-- > \qquad\text{and}\qquad
-- > \rho_{\mathrm{cross}}^2=
-- > \frac{\cov(e_{\mathrm{post}},W_n)\cov(W_n)^{-1}\cov(W_n,e_{\mathrm{post}})}
-- > {\sigma_\tau^2}.
-- > \]
-- > \begin{enumerate}
-- > \item Let $G'\sim N\{0,\cov(W_n)\}$ be independent of $(X,y)$. For $0<l<u<1$ let $q_{l,L_a}$ denote the conditional $l$-quantile of $L_a(G')$ given $(X,y)$ and $q_{u,U_a}$ the conditional $u$-quantile of $U_a(G')$. Then
-- > \[
-- > \P\big(q_{l,L_a}-d_{\mathrm{coup}}\le a_e'\hdelta\le q_{u,U_a}+d_{\mathrm{coup}}\big)\ge u-l-o(1).
-- > \]
-- > \item Assume $\sigma_e^2$ is bounded above and away from zero and
-- > \[
-- > \frac{D_a}{\eta\sigmatwo}\sqrt{\frac{p}{n}}\left\{\sqrt{\frac{p+R}{n}}+\frac{\sigma_{R+1}(A)}{\sqrt{n}}\right\}\longrightarrow0
-- > \quad\text{under (G)},
-- > \qquad
-- > \varepsilon_n^{\mathrm{loc}}D_a s_n\ll\eta\sigmatwo\sigma_\tau
-- > \quad\text{under (L)}.
-- > \]
-- > Assume further that either $\psi_{col}=0$, or $p\ll\sqrt n$ under (G), or $\eta>1$ with $n^{-1/2}\norm{A\stheta-b}\ll\sigma_\tau$ and conditions~1--4 of \Cref{prop:decoupling-krylov-relaxed}. Let $(G',Z')$ be a draw independent of $(X,y,x_e)$ from the joint Gaussian law of $(\tilde W_n,-e_{\mathrm{post}})$, and let $c_L$ and $c_U$ denote the conditional $\alpha/2$- and $(1-\alpha/2)$-quantiles of $L(G')+Z'$ and $U(G')+Z'$ given $(X,y,x_e)$. If $\limsup_{n\to\infty}\rho_{\mathrm{cross}}^2<1$, then
-- > \[
-- > \P\big(\tau+B\in[\hat\tau+c_L,\,\hat\tau+c_U]\big)\ge1-\alpha-o(1).
-- > \]
-- > The same bound holds with $G'$ and $Z'$ drawn independently from their respective marginals if $\rho_{\mathrm{cross}}^2\to0$.
-- > \item Under the assumptions of part~2 without any condition on $\rho_{\mathrm{cross}}^2$, for any $\alpha_1,\alpha_2>0$ with $\alpha_1+\alpha_2=\alpha$, let $q_{\alpha_1/2,L}$ and $q_{1-\alpha_1/2,U}$ denote the conditional $\alpha_1/2$- and $(1-\alpha_1/2)$-quantiles of $L(G')$ and $U(G')$ given $(X,y,x_e)$. Then
-- > \[
-- > \P\big(\tau+B\in[\hat\tau+q_{\alpha_1/2,L}-z_{1-\alpha_2/2}\sigma_\tau,\,\hat\tau+q_{1-\alpha_1/2,U}+z_{1-\alpha_2/2}\sigma_\tau]\big)\ge1-\alpha-o(1).
-- > \]
-- > \end{enumerate}
-- > \end{corollary}
-- proved by: cftEIVProof from InferenceProofs
/-- **Corollary `\ref{cor:cft-eiv}`**. Part 1 gives finite-sample signal bounds
for either padded set with the tuning events supplied (global `0 ≤ γ_n < 1`).
Parts 2 and 3 use the observed row and either valid padding event.
The global result allows zero predictor, `p ≪ √n` or the relaxed typicality
conditions. The localized result allows zero predictor or relaxed typicality.
`MinSelection` specifies the printed minimum-norm choice at `η = 1`. For
independent draws, `Screen.IndependentLimit` derives the Gaussian
representation, vanishing normalized loading and residual variance bound
from the vanishing fraction of variance explained by the population score.
The fixed-weight and Assumption 2 conclusions are retained separately. -/
def cftEIV (S : SCSeq) : Prop :=
  let aₑ := S.aₑ; let «δ̂» := S.«δ̂»
  (∀ n, 1 ≤ S.η n) → (∀ n, 0 < n → 0 < S.«σ₂²» n) →
  Screen.IndependentLimit S ∧
  -- Part 1 (global): Marginal signal coverage
  (∀ (μW : ∀ n, Measure (V (S.p n))) [∀ n, IsProbabilityMeasure (μW n)]
    (Wtilde δstar : ∀ n, S.Ω n → V (S.p n))
    (ωn γn : ℕ → ℝ) (E : ∀ n, Set (S.Ω n)) {l u : ℝ},
    (∀ n, HasLaw (Wtilde n) (μW n) (S.P n)) → IsQPOptimizer S Wtilde δstar →
    GlobalPaddingEvent S ωn γn E → 0 < l → l < u → u < 1 →
    let qU n ω := quantileOf (μW n) (S.padU ωn γn n ω) u
    let qL n ω := quantileOf (μW n) (S.padL ωn γn n ω) l
    let rad := S.d_coup δstar
    (∀ n, 0 < n →
      u - l - 2 * (S.P n).real (E n)ᶜ ≤
        (S.P n).real {ω | qL n ω - rad n ω ≤ ⟪aₑ n, «δ̂» n ω⟫ ∧
          ⟪aₑ n, «δ̂» n ω⟫ ≤ qU n ω + rad n ω}) ∧
    ((fun n ↦ 2 * (S.P n).real (E n)ᶜ) ⟶ 0)) ∧
  -- Part 1 (localized): Marginal signal coverage
  (∀ (μW : ∀ n, Measure (V (S.p n))) [∀ n, IsProbabilityMeasure (μW n)]
    (Wtilde δstar : ∀ n, S.Ω n → V (S.p n))
    (stilde rtilde ωn τn : ℕ → ℝ) (Eloc Estar : ∀ n, Set (S.Ω n)) {l u : ℝ},
    (∀ n, HasLaw (Wtilde n) (μW n) (S.P n)) →
    (∀ n ω, ∀ x ∈ diffSimplex (S.«θ̃» n),
      qpObj (S.Hₙ n) (S.g_pop n) (Wtilde n ω) (δstar n ω) ≤
      qpObj (S.Hₙ n) (S.g_pop n) (Wtilde n ω) x) →
    LocalPaddingEvent S stilde rtilde ωn τn δstar Eloc Estar → 0 < l → l < u → u < 1 →
    let qU n ω := quantileOf (μW n) (S.padULoc ωn stilde τn n ω) u
    let qL n ω := quantileOf (μW n) (S.padLLoc ωn stilde τn n ω) l
    let rad := S.d_coup δstar
    (∀ n, 0 < n →
      u - l - 2 * ((S.P n).real (Eloc n)ᶜ + (S.P n).real (Estar n)ᶜ) ≤
        (S.P n).real {ω | qL n ω - rad n ω ≤ ⟪aₑ n, «δ̂» n ω⟫ ∧
          ⟪aₑ n, «δ̂» n ω⟫ ≤ qU n ω + rad n ω}) ∧
    ((fun n ↦ 2 * ((S.P n).real (Eloc n)ᶜ + (S.P n).real (Estar n)ᶜ)) ⟶ 0)) ∧
  -- Part 2, both sets and both draw schemes
  (∀ (R : ℕ → ℕ) (K : ∀ n, Submodule ℝ (V n)) (D : Padding)
    (μ : ∀ n, Measure (V (S.p n) × ℝ)) [∀ n, IsProbabilityMeasure (μ n)] {α : ℝ},
    TransferPanel S R K → 0 < α → α < 1 →
    (∀ n, 0 < n → HasLaw (fun wz ↦ wz.2 / S.σ_τ n) (gaussianReal 0 1) (μ n)) →
    Covers S α
      (fun n x ↦ quantileOf (μ n) (fun wz ↦ observedLower S D n x wz.1 + wz.2) (α / 2))
      (fun n x ↦ quantileOf (μ n) (fun wz ↦ observedUpper S D n x wz.1 + wz.2) (1 - α / 2))) ∧
  -- Part 3, split error probabilities
  (∀ (R : ℕ → ℕ) (K : ∀ n, Submodule ℝ (V n)) (D : Padding)
    (μ : ∀ n, Measure (V (S.p n))) [∀ n, IsProbabilityMeasure (μ n)] {α α₁ α₂ : ℝ},
    TransferPanel S R K → 0 < α₁ → 0 < α₂ → α₁ + α₂ = α → α < 1 →
    Covers S α
      (fun n x ↦ quantileOf (μ n) (observedLower S D n x) (α₁ / 2) -
        normalCut (1 - α₂ / 2) * S.σ_τ n)
      (fun n x ↦ quantileOf (μ n) (observedUpper S D n x) (1 - α₁ / 2) +
        normalCut (1 - α₂ / 2) * S.σ_τ n)) ∧
  -- Parts 2 and 3 for general targets under Assumption 2
  (∀ (R : ℕ → ℕ) (K : ∀ n, Submodule ℝ (V n)),
    SettingSC S → GeneralConditions S R K → EffectivePeriods S R →
    let T := extendPanel S
    ∃ W δ, Oracle.Limit T W δ ∧ Prediction.Intervals S W δ) ∧
  -- Parts 2 and 3 under the global and localized dimension conditions
  (∀ (R : ℕ → ℕ),
    Prediction.Regular S → Prediction.MinSelection S → Prediction.Fit S →
    (S.sigTail R ≪ (fun n ↦ Real.sqrt n)) →
    (((fun n ↦ (S.p n : ℝ) + R n) ≪ (fun n ↦ (n : ℝ))) →
      Prediction.Direction S (Prediction.globalSize S) (Prediction.globalRate S R) →
      (Prediction.ZeroPredictor S ∨ ((fun n ↦ (S.p n : ℝ)) ≪ (fun n ↦ Real.sqrt n)) ∨
        Prediction.Relaxed S) →
      ∃ W δ, Oracle.Limit (extendPanel S) W δ ∧ Prediction.Intervals S W δ) ∧
    (((fun n ↦ S.peff n * Real.log (2 * S.p n)) ≪ (fun n ↦ (n : ℝ))) →
      ((fun n ↦ (R n : ℝ)) ≪ (fun n ↦ (n : ℝ))) →
      Prediction.Direction S (Prediction.localSize S R) (epsLoc S R) →
      (Prediction.ZeroPredictor S ∨ Prediction.Relaxed S) →
      ∃ W δ, Oracle.Limit (extendPanel S) W δ ∧ Prediction.Intervals S W δ))

-- ---- \ref{prop:cft-feasible} ----
-- > \begin{proposition}[Nested KKT-screened feasible prediction intervals]
-- > \label{prop:cft-feasible}
-- > Fix $\alpha\in(0,1)$, $\alpha_1,\alpha_2>0$ with $\alpha_1+\alpha_2=\alpha$, and deterministic $\omega_n\ge0$, and write $B=b_e-a_e'\stheta$ and $a_{\max}=\max_{1\le j\le p}\norm{A_{\cdot j}}$.
-- > \begin{enumerate}
-- > \item For every realization of $(X,y,x_e)$ and every $0\le\kappa_1\le\kappa_2\le\infty$, we have $\widehat{\mathcal D}(\kappa_1;w)\subseteq\widehat{\mathcal D}(\kappa_2;w)$ for all $w\in\R^p$,
-- > \[
-- > \mathcal I(0)\subseteq\mathcal I(\kappa_1)\subseteq\mathcal I(\kappa_2)\subseteq\mathcal I(\infty),
-- > \qquad\text{and}\qquad
-- > \mathcal I_{\mathrm{Bonf}}(0)\subseteq\mathcal I_{\mathrm{Bonf}}(\kappa_1)\subseteq\mathcal I_{\mathrm{Bonf}}(\kappa_2)\subseteq\mathcal I_{\mathrm{Bonf}}(\infty).
-- > \]
-- > Also $\operatorname{supp}(\htheta)\subseteq\widehat S(0)$. Writing $s_0=\abs{\widehat S(0)}$ and $0<\hat\mu_{(s_0+1)}\le\cdots\le\hat\mu_{(p)}$ for the sorted positive sample slacks when $s_0<p$, the paths $\kappa\mapsto\mathcal I(\kappa)$ and $\kappa\mapsto\mathcal I_{\mathrm{Bonf}}(\kappa)$ are step functions constant between consecutive distinct values of $\hat\mu_{(k)}$, taking at most $p-\abs{\operatorname{supp}(\htheta)}+1$ values on $[0,\infty]$.
-- > \item Every sample satisfies $\norm{\hat\mu-\mu_{\mathrm{pop}}}_\infty\le2\norm{\hat g-g_{\mathrm{pop}}}_\infty$. For any minimizer $\delta^\star$ as in \Cref{thm:qp-coupling}, every donor $j$ with $\stheta_j=0$ and $\mu_{\mathrm{pop},j}>\norm{e_j-\stheta}_{H_n}\norm{\delta^\star}_{H_n}+2\norm{\tilde W_n}_\infty$ satisfies $\stheta_j+\delta^\star_j=\delta^\star_j=0$. Under the assumptions of \Cref{thm:qp-coupling} with $\peff\log(2p)\ll n$ and $R\ll n$, any threshold sequence $\kappa_n\in(0,\infty]$ that is either $\infty$ or satisfies $\kappa_n\gg(a_{\max}+\sqrt n\,\eta\sigmainf)\sqrt n\,s_n$ obeys
-- > \[
-- > \P\Big(S_{\mathrm{det}}^-(\kappa_n)\subseteq\widehat S(\kappa_n)\subseteq S_{\mathrm{det}}^+(\kappa_n)
-- > \ \text{and}\ 
-- > \stheta_j=\htheta_j=\delta^\star_j=0\ \text{for all }j\notin S_{\mathrm{det}}^-(\kappa_n)\Big)\longrightarrow1.
-- > \]
-- > \item Suppose the assumptions of \Cref{thm:qp-coupling} hold together with $\sigma_e^2$ bounded above and away from zero, $n^{-1/2}\norm{A\stheta-b}\ll\sigma_\tau$, $\peff\norm{\widehat\Omega-\Omega_0}=o_P(1)$, $\hat\sigma_\tau/\sigma_\tau\to_P1$, and $0\le\hat\gamma_0=o_P(n/\peff)$. Let $\kappa_n\in(0,\infty]$ satisfy either $\kappa_n=\infty$ with $p+R\ll n$, or $\peff\log(2p)\ll n$, $\kappa_n\gg(a_{\max}+\sqrt n\,\eta\sigmainf)\sqrt n\,s_n$, and $\abs{S_{\mathrm{det}}^+(\kappa_n)}+R\ll n$. Write $S^-=S_{\mathrm{det}}^-(\kappa_n)$, $S^+=S_{\mathrm{det}}^+(\kappa_n)$, and $D_{a,S^+}^2=a_{e,S^+}'\{I_{\abs{S^+}}+(n\eta^2\sigmatwo^2)^{-1}A_{S^+}'A_{S^+}\}^{-1}a_{e,S^+}$. Assume $\omega_n\gg\sqrt{\abs{S^-}/(n\,\peff)}$, $D_{a,S^+}\lesssim\eta\sigmatwo\sqrt{n/\abs{S^+}}$, and either $\psi_{col}=0$, or $\abs{S^-}\ll\sqrt n$, or $\eta>1$ with conditions~1--4 of \Cref{prop:decoupling-krylov-relaxed}. Then
-- > \[
-- > \P\big(\tau+B\in\mathcal I_{\mathrm{Bonf}}(\kappa)\ \text{for all }\kappa\in[\kappa_n,\infty]\big)
-- > =\P\big(\tau+B\in\mathcal I_{\mathrm{Bonf}}(\kappa_n)\big)\ge1-\alpha-o(1).
-- > \]
-- > If $\rho_{\mathrm{cross}}^2\to0$, then
-- > \[
-- > \P\big(\tau+B\in\mathcal I(\kappa)\ \text{for all }\kappa\in[\kappa_n,\infty]\big)
-- > =\P\big(\tau+B\in\mathcal I(\kappa_n)\big)\ge1-\alpha-o(1).
-- > \]
-- > Setting $\kappa_n=\infty$ recovers the unscreened plug-in intervals $\mathcal I(\infty)$ and $\mathcal I_{\mathrm{Bonf}}(\infty)$ under $p+R\ll n$.
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: cftFeasibleProof from InferenceProofs
/-- **Proposition `\ref{prop:cft-feasible}`**. Support, step count,
interval nesting, the deterministic comparisons and the probability-one
limit in part 2. In part 3, `Screen.Feasible` gives both simultaneous
coverage bounds on the observed panel from the two threshold regimes,
the upper-pool direction bound, the post-noise alternatives and the
three plug-in conditions. Only the Gaussian replacement uses a product
extension. The score on the lower pool is completed by regression given
the selected score and the post error. This also works with one donor.
The transport depends on the estimated covariance form. The proof uses
a fresh Gaussian optimizer as its feasible witness and derives the
independent draw law from vanishing squared multiple correlation.
`Screen.Path`, `Screen.FromCovariance` and `Screen.FromPanel` retain
the intermediate versions with named estimates as inputs. -/
def cftFeasible : Prop :=
  (∀ {n p : ℕ} (hp : 1 ≤ p) {X : V p →L[ℝ] V n} {y : V n} {L : ℝ} {θ : V p},
    IsSCMin X y L θ →
    let μ := kktSlack hp (Screen.gradient X y L θ)
    (Screen.support θ : Set (Fin p)) ⊆ Screen.pool μ 0 ∧
    (∀ {i j : ℝ≥0∞}, i ≤ j → (∀ k, i < ENNReal.ofReal (μ k) → j < ENNReal.ofReal (μ k)) →
      Screen.pool μ i = Screen.pool μ j) ∧
    (∀ f : Set (Fin p) → Set ℝ, ∃ values : Finset (Set ℝ),
      values.card ≤ p - (Screen.support θ).card + 1 ∧
        ∀ k : ℝ≥0∞, f (Screen.pool μ k) ∈ values) ∧
    ∀ (H : V p →L[ℝ] V p) (x : V p) {ω : ℝ}, 0 ≤ ω →
      ∀ (M : Measure (V p × ℝ)) [IsProbabilityMeasure M] (a b : ℝ) {l u : ℝ},
      0 < l → l < 1 → 0 < u → u < 1 →
      Monotone (fun k ↦ Screen.interval H θ x ω M a b l u (Screen.pool μ k))) ∧
  (∀ {p : ℕ} (μ ν : Fin p → ℝ) (θ θh δ : V p), Screen.Sandwich μ ν θ θh δ ⊤) ∧
  (∀ S R, Screen.Screened S R) ∧ (∀ S, Screen.Coverage S) ∧ (∀ S R, Screen.Full S R) ∧
  (∀ S, Screen.FromCovariance S) ∧ (∀ S, Screen.FromPanel S) ∧
  (∀ S R, Screen.Feasible S R) ∧ (∀ S, Screen.IndependentDraws S) ∧
  (∀ {n p} {D : SCData n p}, SigPSD D → ∀ θ u,
    Var[fun w ↦ ⟪scoreW D w θ,u⟫;noiseLaw D] = Screen.scoreForm D θ u) ∧
  -- Part 1: Draw-by-draw monotonicity across nested donor subsets `S₁ ⊆ S₂`
  (∀ {p : ℕ} {«Ĥ» : V p →L[ℝ] V p} {chat : ℝ}, 0 < chat →
    (∀ v : V p, chat * ‖v‖ ^ 2 ≤ ⟪v, «Ĥ» v⟫) →
    ∀ {«θ̂» : V p}, (∀ j : Fin p, 0 ≤ «θ̂» j) → ∀ (xe : V p) {ω : ℝ}, 0 ≤ ω →
    ∀ {S₁ S₂ : Set (Fin p)}, S₁ ⊆ S₂ → ∀ w : V p,
      screenedUpper «Ĥ» «θ̂» xe ω S₁ w ≤ screenedUpper «Ĥ» «θ̂» xe ω S₂ w ∧
      screenedLower «Ĥ» «θ̂» xe ω S₂ w ≤ screenedLower «Ĥ» «θ̂» xe ω S₁ w) ∧
  -- Part 2(a): Lipschitz KKT slacks `‖μ̂ - μ_pop‖_∞ ≤ 2 ‖ĝ - g_pop‖_∞`
  (∀ {p : ℕ} (hp : 1 ≤ p) (g₁ g₂ : V p) (j : Fin p),
    |kktSlack hp g₁ j - kktSlack hp g₂ j| ≤
      2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun l ↦ |g₁ l - g₂ l|)) ∧
  -- Part 2(b): KKT sandwich `S_det⁻(κ) ⊆ Ŝ(κ) ⊆ S_det⁺(κ)`
  (∀ {p : ℕ} (μhat μpop : Fin p → ℝ) {κ : ℝ},
    (∀ j : Fin p, |μhat j - μpop j| < κ / 2) →
    ({j : Fin p | μpop j ≤ κ / 2} ⊆ {j : Fin p | μhat j ≤ κ}) ∧
    ({j : Fin p | μhat j ≤ κ} ⊆ {j : Fin p | μpop j ≤ (3 / 2) * κ})) ∧
  -- Part 2(c): Boundary superefficiency of `δ^⋆`
  (∀ {p : ℕ} (hp : 1 ≤ p) {H : V p →L[ℝ] V p} {c : ℝ}, IsSymmPD H c →
    ∀ {«θ̃» g W δstar : V p}, «θ̃» ∈ simplex p → (∀ x ∈ simplex p, ⟪g, «θ̃»⟫ ≤ ⟪g, x⟫) →
    δstar ∈ diffSimplex «θ̃» → (∀ x ∈ diffSimplex «θ̃», qpObj H g W δstar ≤ qpObj H g W x) →
    ∀ j : Fin p, «θ̃» j = 0 →
    hNorm H (EuclideanSpace.single j 1 - «θ̃») * hNorm H δstar +
      2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun l ↦ |W l|) <
      kktSlack hp g j →
    δstar j = 0) ∧
  -- Part 3(a): Ray-shrinkage `γ = 0` feasibility
  (∀ {p : ℕ} {H «Ĥ» : V p →L[ℝ] V p} {c : ℝ}, IsSymmPD H c →
    ∀ {«θ̂» «θ̃» : V p}, «θ̃» ∈ simplex p → (∀ j : Fin p, 0 ≤ «θ̂» j) →
    ∀ {ω : ℝ}, 0 ≤ ω → (∀ j : Fin p, |«θ̂» j - «θ̃» j| ≤ ω) →
    ∀ {S : Set (Fin p)} {u₀ G Gtilde : V p},
    u₀ ∈ diffSimplex «θ̃» → (∀ j : Fin p, j ∉ S → u₀ j = 0) →
    ⟪u₀, H u₀⟫ + 2 * ⟪G, u₀⟫ ≤ 0 →
    ∀ {EH δ dualErr : ℝ}, 0 ≤ EH → 2 * EH ≤ δ → δ ≤ 1 →
    |⟪u₀, («Ĥ» - H) u₀⟫| ≤ EH * ⟪u₀, H u₀⟫ →
    |⟪Gtilde - G, u₀⟫| ≤ dualErr * hNorm H u₀ →
    4 * dualErr ≤ δ * hNorm H u₀ →
    ((1 - δ) • u₀) ∈ screenedPadSimplex «θ̂» ω S ∧
    ⟪(1 - δ) • u₀, «Ĥ» ((1 - δ) • u₀)⟫ + 2 * ⟪Gtilde, (1 - δ) • u₀⟫ ≤ 0) ∧
  -- Part 3(b): Simultaneous path coverage equals pointwise coverage at `κ_n`
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (target : Ω → ℝ) (cL cU : ℝ → Ω → ℝ) (κn : ℝ),
    (∀ ⦃κ₁ κ₂ : ℝ⦄, κn ≤ κ₁ → κ₁ ≤ κ₂ → ∀ ω, cL κ₂ ω ≤ cL κ₁ ω) →
    (∀ ⦃κ₁ κ₂ : ℝ⦄, κn ≤ κ₁ → κ₁ ≤ κ₂ → ∀ ω, cU κ₁ ω ≤ cU κ₂ ω) →
    {ω : Ω | ∀ κ : ℝ, κn ≤ κ → cL κ ω ≤ target ω ∧ target ω ≤ cU κ ω} =
      {ω : Ω | cL κn ω ≤ target ω ∧ target ω ≤ cU κn ω} ∧
    P.real {ω : Ω | ∀ κ : ℝ, κn ≤ κ → cL κ ω ≤ target ω ∧ target ω ≤ cU κ ω} =
      P.real {ω : Ω | cL κn ω ≤ target ω ∧ target ω ≤ cU κn ω})

end Decoupling.Inference

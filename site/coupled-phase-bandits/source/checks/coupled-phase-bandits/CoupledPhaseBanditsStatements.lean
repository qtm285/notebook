import CPAlgebra
import CPOnline
import CPTreeInstanceCP1
import CPStrictReader
import CPBanditFailure
import CPPolicyGrid
import CPIntegrableEntropy
import CPTreeExplicit
import CPObsHistory
import CPObsHistoryAR

/-!
# Reader-facing verified statements and reductions (`coupled-phase-bandits.tex`)

Each block pairs a quotation from the frozen manuscript with its Lean endpoint.
The class comment gives the scope. A reduction states its remaining hypotheses.
The index in README.md distinguishes the quoted passages from whole paper results.

The CP4 results use deterministic batch boundaries and observed histories.
Both interpolation readers import the strict growing-batch proof. The approximation
version uses the corresponding bound on the population ridge residual.

There are no reader declarations here for `\ref{thm:super-donsker}`(b), `\ref{prop:var-consistency}`,
`\ref{prop:berger-boos}` or `\ref{cor:matern}`.

-/

namespace CoupledPhaseBandits.Reader

/-! ## Finite-sample algebra (CPAlgebra) -/

section Algebra
open Matrix Finset MeasureTheory
open scoped Real
variable {𝒳 : Type*} {n K : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]


-- ---- \ref{prop:algebra} ----
-- > \begin{proposition}[Shift equivariance, leave-one-out update, and Cauchy-residue threshold]
-- > \label{prop:algebra}
-- > Fix any dataset $\mathcal{D}_n$ with $N_k \ge 2$ and $\eta > 0$.
-- > \begin{enumerate}
-- > \item If $B^{-1}\sum_{a=1}^B\operatorname{Re}Z_{ja}=1$ for each $j$, the realized weights of each estimator in~\eqref{eq:cp-estimators} sum to one, including under fallback.
-- > With the assignments, policies and multipliers fixed, adding $\delta_k$ to each reward on arm $k$ adds $\delta_k$ to each estimate of $\theta_k$.
-- class: full. The coupled multiplier array is any `Z : Fin n → Fin B → ℂ` with
-- `B⁻¹ ∑ Re Z = 1`. An accepted column is CP1 or passes the matrix check.
theorem prop_algebra_part1 {ker : 𝒳 → 𝒳 → ℝ} {X : Fin n → 𝒳} {A : Fin n → Fin K} {k : Fin K}
    {η : ℝ} (hK : PSDKernel ker) (hη : 0 < η) (hN : 2 ≤ Fintype.card (Arm A k))
    {B : ℕ} (hB : 0 < B) (E : Fin B → Prop) [DecidablePred E] (Z : Fin n → Fin B → ℂ)
    (hZ : ∀ j, (1 / (B : ℝ)) * ∑ a, (Z j a).re = 1)
    (hacc : ∀ a, E a → AcceptedColumn ker X A k η (fun j => Z j a))
    (γ : 𝒳 → ℝ) (Y : Fin n → ℝ) (δ : Fin K → ℝ) :
    (∑ s, wbarAR ker X A k η γ E Z s = 1 ∧ ∑ s, wbarBal ker X A k η E Z s = 1) ∧
    (thetaAR ker X A k η γ E Z Y = ∑ s, wbarAR ker X A k η γ E Z s * Y s ∧
      thetaBal ker X A k η E Z Y = ∑ s, wbarBal ker X A k η E Z s * Y s) ∧
    (thetaAR ker X A k η γ E Z (fun t => Y t + δ (A t)) = thetaAR ker X A k η γ E Z Y + δ k ∧
      thetaBal ker X A k η E Z (fun t => Y t + δ (A t)) = thetaBal ker X A k η E Z Y + δ k) :=
  CoupledPhaseBandits.prop_algebra_part1 hK hη hN hB E Z hZ
    (fun a ha => accepted_column_denominator hK hη hN (hacc a ha)) γ Y δ

-- ---- \ref{prop:algebra} ----
-- > \item For the scores before fallback, fix $Z_{-i}$ with $\widetilde A_{k,-i}$ invertible.
-- > If $I_{i,k}=0$, then $T_k^{\mathrm{AR}}(Z)-T_k^{\mathrm{AR}}(Z_{-i},0)=n^{-1}Z_i\hat\mu_{k,-i}(X_i)$.
-- > If $I_{i,k}=1$ and $1+Z_i\ell_{i,k}\ne0$, then
-- > \begin{equation}
-- > \label{eq:single-sample-loo}
-- > \begin{split}
-- > &T_k^{\mathrm{AR}}(Z) - T_k^{\mathrm{AR}}(Z_{-i}, 0)
-- > = \frac{1}{n}Z_i\hat{\mu}_{k,-i}(X_i) \\
-- > &\qquad + \frac{1}{n}\left[\frac{Z_i\bigl\{\gamma_{n,k}(X_i) + \hat{h}_{k,-i}(X_i)\bigr\} + \ell_{i,k} Z_i^2}{1 + \ell_{i,k} Z_i}\right]\bigl\{Y_i - \hat{\mu}_{k,-i}(X_i)\bigr\},
-- > \end{split}
-- > \end{equation}
-- > where $\hat{h}_{k,-i}(x) = n^{-1}\sum_{j \ne i} Z_j\{1 - I_{j,k}\gamma_{n,k}(X_j)\}\inner{\tilde{K}_{X_j}}{\widetilde{A}_{k,-i}^{-1}\tilde{K}_x}_{\mathrm{bilin}}$ does not depend on $Z_i$.
-- > Setting $\gamma_{n,k}=0$ gives the update for $T_k^{\mathrm{Bal}}$.
-- class: full. Invertibility of `Ã_{k,-i}` is the two-sided inverse `R` (hypotheses `hRA`, `hAR`).
theorem prop_algebra_part2 (Kf : 𝒳 → H) (η : ℝ) (X : Fin n → 𝒳) (A : Fin n → Fin K)
    (k : Fin K) (Z : Fin n → ℂ) (i : Fin n) (R : Aug H →ₗ[ℂ] Aug H)
    (hRA : ∀ v, R (Aop augPair (augK Kf) augΩ η X A k (Function.update Z i 0) v) = v)
    (hAR : ∀ v, Aop augPair (augK Kf) augΩ η X A k (Function.update Z i 0) (R v) = v)
    (γ : 𝒳 → ℝ) (Y : Fin n → ℝ)
    (hden : A i = k → 1 + lev augPair (augK Kf) X R i * Z i ≠ 0) :
    let μ₀ := R (rhs (augK Kf) X A k (Function.update Z i 0) Y)
    ∃ μ : Aug H,
    Aop augPair (augK Kf) augΩ η X A k (Function.update Z i 0) μ₀
      = rhs (augK Kf) X A k (Function.update Z i 0) Y ∧
    Aop augPair (augK Kf) augΩ η X A k Z μ = rhs (augK Kf) X A k Z Y ∧
    (∀ z x, hhat augPair (augK Kf) X A k R γ (Function.update Z i z) i x
      = hhat augPair (augK Kf) X A k R γ Z i x) ∧
    (A i ≠ k →
      μ = μ₀ ∧
      TAR X A k γ Z (fun x => augPair (augK Kf x) μ) Y
        - TAR X A k γ (Function.update Z i 0) (fun x => augPair (augK Kf x) μ₀) Y
        = (n : ℂ)⁻¹ * Z i * augPair (augK Kf (X i)) μ₀ ∧
      TBal X Z (fun x => augPair (augK Kf x) μ)
        - TBal X (Function.update Z i 0) (fun x => augPair (augK Kf x) μ₀)
        = (n : ℂ)⁻¹ * Z i * augPair (augK Kf (X i)) μ₀) ∧
    (A i = k →
      (∃ R₁ : Aug H →ₗ[ℂ] Aug H,
        (∀ v, R₁ (Aop augPair (augK Kf) augΩ η X A k Z v) = v) ∧
        (∀ v, Aop augPair (augK Kf) augΩ η X A k Z (R₁ v) = v)) ∧
      (TAR X A k γ Z (fun x => augPair (augK Kf x) μ) Y
        - TAR X A k γ (Function.update Z i 0) (fun x => augPair (augK Kf x) μ₀) Y
        = (n : ℂ)⁻¹ * Z i * augPair (augK Kf (X i)) μ₀
          + (n : ℂ)⁻¹ * ((Z i * (γ (X i) + hhat augPair (augK Kf) X A k R γ Z i (X i))
              + lev augPair (augK Kf) X R i * Z i ^ 2) / (1 + lev augPair (augK Kf) X R i * Z i))
            * ((Y i : ℂ) - augPair (augK Kf (X i)) μ₀)) ∧
      (TBal X Z (fun x => augPair (augK Kf x) μ)
        - TBal X (Function.update Z i 0) (fun x => augPair (augK Kf x) μ₀)
        = (n : ℂ)⁻¹ * Z i * augPair (augK Kf (X i)) μ₀
          + (n : ℂ)⁻¹ * ((Z i * hhat augPair (augK Kf) X A k R (fun _ => 0) Z i (X i)
              + lev augPair (augK Kf) X R i * Z i ^ 2) / (1 + lev augPair (augK Kf) X R i * Z i))
            * ((Y i : ℂ) - augPair (augK Kf (X i)) μ₀))) := by
  intro μ₀
  have hd : 1 + ((n : ℂ)⁻¹ * Z i * ind A k i)
      * augPair (augK Kf (X i)) (R (augK Kf (X i))) ≠ 0 := by
    by_cases hi : A i = k
    · simp only [ind, hi, ↓reduceIte, mul_one]
      convert hden hi using 1
      unfold lev
      ring
    · simp [ind, hi]
  obtain ⟨-, hsol, -⟩ := sherman_morrison augPair _ R hRA hAR (augK Kf (X i)) _ hd
  have hex : ∃ μ : Aug H, Aop augPair (augK Kf) augΩ η X A k Z μ =
      rhs (augK Kf) X A k Z Y := by
    rw [Aop_update augPair (augK Kf) augΩ η X A k Z i]
    exact ⟨_, hsol _⟩
  obtain ⟨μ, hμ⟩ := hex
  have h := CoupledPhaseBandits.prop_algebra_part2 Kf η X A k Z i R hRA hAR γ Y μ₀ μ (hAR _) hμ
  exact ⟨μ, hAR _, hμ, h.1, h.2.1, fun hi => h.2.2 hi (hden hi)⟩

/-- The two clauses share a quotation. Each reader states both,
with its own phase law first. -/
def signIdentities (ker : 𝒳 → 𝒳 → ℝ) (X : Fin n → 𝒳) (A : Fin n → Fin K)
    (k : Fin K) (η : ℝ) : Prop :=
    (∫ ξ, (1 + Complex.I * ξ) ∂rademacher = 1) ∧
    (∫ ξ, (1 + Complex.I * ξ) ^ 2 ∂rademacher = 0) ∧
    ∀ ξ : Fin n → ℝ, (∀ j, ξ j = 1 ∨ ξ j = -1) →
      IsUnit (Mmat ker X A k η (fun j => 1 + Complex.I * ξ j)).det ∧
        0 < (1 ⬝ᵥ uvec ker X A k η (fun j => 1 + Complex.I * ξ j)).re

open ComplexPhase in
def sphereIdentities (a : Fin 4) : Prop :=
    (∫ u, phaseCol a u ∂unifS3 = 1) ∧
    (∀ r : ℕ, 2 ≤ r → ∫ u, phaseCol a u ^ r ∂unifS3 = 0) ∧
    (∀ u : Fin 4 → ℝ, ∑ b, u b ^ 2 = 1 → (1 / 4 : ℝ) * ∑ b, (phaseCol b u).re = 1) ∧
    (∀ᵐ u ∂unifS3, (1 / 4 : ℝ) * ∑ b, (phaseCol b u).re = 1) ∧
    (∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≠ 1 / 2 →
      ∫ u, phaseCol a u / (1 + ℓ * phaseCol a u) ∂unifS3
          = ((1 - (max 0 ((2 * ℓ - 1) / (2 * ℓ))) ^ 2 : ℝ) : ℂ) ∧
      ∫ u, (ℓ * phaseCol a u ^ 2) / (1 + ℓ * phaseCol a u) ∂unifS3
          = (((max 0 ((2 * ℓ - 1) / (2 * ℓ))) ^ 2 : ℝ) : ℂ)) ∧
    (∀ ℓ : ℝ, 0 < ℓ → ℓ ≠ 1 / 2 →
      ∫ u, phaseCol a u / (1 + ℓ * phaseCol a u) ∂unifS3
          = ((1 - (max 0 (1 - 1 / (2 * ℓ))) ^ 2 : ℝ) : ℂ) ∧
      ∫ u, (ℓ * phaseCol a u ^ 2) / (1 + ℓ * phaseCol a u) ∂unifS3
          = (((max 0 (1 - 1 / (2 * ℓ))) ^ 2 : ℝ) : ℂ)) ∧
    (∀ ℓ : ℝ, 0 ≤ ℓ → ℓ < 1 / 2 →
      ∫ u, phaseCol a u / (1 + ℓ * phaseCol a u) ∂unifS3 = 1 ∧
      ∫ u, (ℓ * phaseCol a u ^ 2) / (1 + ℓ * phaseCol a u) ∂unifS3 = 0)

-- ---- \ref{prop:algebra} ----
-- > \item Under \textrm{CP1}, $M_{k,Z}$ is invertible, $\E Z_i=1$ and $\E Z_i^2=0$.
-- > Under \textrm{CP4}, $\E Z_{ia}=1$ and $\E Z_{ia}^r=0$ for every integer $r\ge2$.
-- > For real $\ell>0$ with $\ell\ne1/2$,
-- > \begin{equation}
-- > \label{eq:cauchy-residue}
-- > \E\!\left[\frac{Z_{ia}}{1 + \ell Z_{ia}}\right]
-- > = 1 - \Bigl(1 - \frac{1}{2\ell}\Bigr)_+^2
-- > \qand
-- > \E\!\left[\frac{\ell Z_{ia}^2}{1 + \ell Z_{ia}}\right]
-- > = \Bigl(1 - \frac{1}{2\ell}\Bigr)_+^2.
-- > \end{equation}
-- > At $\ell=0$ the two expectations are $1$ and $0$, respectively, as they are throughout $0<\ell<1/2$.
-- class: full. The sign identities come first.
theorem prop_algebra_part3_cp1 {ker : 𝒳 → 𝒳 → ℝ} {X : Fin n → 𝒳} {A : Fin n → Fin K}
    {k : Fin K} {η : ℝ} (hK : PSDKernel ker) (hη : 0 < η) (hN : 2 ≤ Fintype.card (Arm A k)) :
    signIdentities ker X A k η ∧ ∀ a, sphereIdentities a :=
  ⟨CoupledPhaseBandits.prop_algebra_part3_cp1 hK hη hN,
    CoupledPhaseBandits.prop_algebra_part3_cp4⟩

-- ---- \ref{prop:algebra} ----
-- > \item Under \textrm{CP1}, $M_{k,Z}$ is invertible, $\E Z_i=1$ and $\E Z_i^2=0$.
-- > Under \textrm{CP4}, $\E Z_{ia}=1$ and $\E Z_{ia}^r=0$ for every integer $r\ge2$.
-- > For real $\ell>0$ with $\ell\ne1/2$,
-- > \begin{equation}
-- > \label{eq:cauchy-residue}
-- > \E\!\left[\frac{Z_{ia}}{1 + \ell Z_{ia}}\right]
-- > = 1 - \Bigl(1 - \frac{1}{2\ell}\Bigr)_+^2
-- > \qand
-- > \E\!\left[\frac{\ell Z_{ia}^2}{1 + \ell Z_{ia}}\right]
-- > = \Bigl(1 - \frac{1}{2\ell}\Bigr)_+^2.
-- > \end{equation}
-- > At $\ell=0$ the two expectations are $1$ and $0$, respectively, as they are throughout $0<\ell<1/2$.
-- class: full. Both residue identities include the value at zero.
theorem prop_algebra_part3_cp4 (a : Fin 4) :
    sphereIdentities a ∧
    ∀ {ker : 𝒳 → 𝒳 → ℝ} {X : Fin n → 𝒳} {A : Fin n → Fin K} {k : Fin K} {η : ℝ},
      PSDKernel ker → 0 < η → 2 ≤ Fintype.card (Arm A k) → signIdentities ker X A k η :=
  ⟨CoupledPhaseBandits.prop_algebra_part3_cp4 a,
    fun {_ _ _ _ _} hK hη hN => CoupledPhaseBandits.prop_algebra_part3_cp1 hK hη hN⟩

end Algebra

/-! ## Bandit failure of ordinary AR-KRR (CPBanditFailure) -/

section BanditFailure
open scoped BigOperators Topology RealInnerProductSpace NNReal ENNReal
open Filter MeasureTheory ProbabilityTheory Set Finset InnerProductSpace Matrix

-- ---- \ref{prop:bandit-failure} ----
-- > \begin{proposition}[Adaptive exploration breaks ordinary \textrm{AR-KRR} on uniform covariates]
-- > \label{prop:bandit-failure}
-- > Let $K=2$ and let $X_t$ be independent uniform draws on $\T$.
-- > There exists a bounded continuous regression $f\in H^{3/16}(\T)$ with $\theta_1=\int_\T f(x)\,dx=0$ such that the following hold for noiseless rewards $Y_t(0)=0$, $Y_t(1)=f(X_t)$ and kernel~\eqref{eq:periodic-kernel} at $\eta=1/n$.
-- > \begin{enumerate}
-- > \item Under equal allocation $\pi_t(1\mid x)=1/2$,
-- > \[
-- >  \sqrt n(\hat\theta_1^{\mathrm{AR}}-\theta_1)
-- >  =\frac1{\sqrt n}\sum_{t=1}^n f(X_t)+o_p(1)
-- >  \xrightarrow{d}\calN(0,\norm{f}_{L_2(\T)}^2). \]
-- class: full. The witness is the uniformly convergent periodic cosine series
-- multiScaleF. Its squared Sobolev coefficient sum is given explicitly.
theorem prop_bandit_failure_part1_clt :
    Continuous multiScaleF ∧ Function.Periodic multiScaleF 1 ∧
    (∀ x, |multiScaleF x| ≤ 1) ∧ (∫ x, multiScaleF x ∂unif01) = 0 ∧
    HasSum (fun m : ℕ => (modeAmp (m + 1)) ^ 2 *
      (1 + (dyadicFreq (m + 1) : ℝ) ^ 2) ^ ((3 : ℝ) / 16)) (1 / 3) ∧
    InferenceToolkit.VanishesInProbability tableMeasure atTop
      (fun n ω => Real.sqrt (n : ℝ) * (arKRRUnif n ω - ∫ x, multiScaleF x ∂unif01) -
        (Real.sqrt (n : ℝ))⁻¹ * ∑ t : Fin n, multiScaleF (ω t).1) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * (arKRRUnif n ω - ∫ x, multiScaleF x ∂unif01))
      atTop (id : ℝ → ℝ) tableMeasure
      (gaussianReal 0 (Real.toNNReal (∫ x, (multiScaleF x) ^ 2 ∂unif01))) :=
  ⟨continuous_multiScaleF, periodic_multiScaleF, abs_multiScaleF_le_one,
    integral_multiScaleF_eq_zero, hasSum_multiScaleF_sobolev,
    prop_bandit_failure_part1_linearization, CoupledPhaseBandits.prop_bandit_failure_part1_clt⟩

/-! ### Ingredients of the two-batch comparison -/

set_option maxHeartbeats 800000 in
theorem prop_bandit_failure_part2_diverge {ε c₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1 / 8) :
    Tendsto sampleSizeSeq atTop atTop ∧
    (∀ (j : ℕ) ω t x, adaptiveBanditProp ε c₀ j ω t x ∈ Set.Icc ε (1 - ε)) ∧
    (∀ (j : ℕ) ω (t : Fin (sampleSizeSeq j)) x, t.val < sampleSizeSeq j / 2 →
      adaptiveBanditProp ε c₀ j ω t x = 1 / 2) ∧
    ∀ M : ℝ, Tendsto
      (fun j : ℕ =>
        (tableMeasure (sampleSizeSeq j)).real
          {ω | Real.sqrt (sampleSizeSeq j : ℝ) *
            (arKRRAdaptive ε c₀ j ω - ∫ x, multiScaleF x ∂unif01) ≤ M})
      atTop (𝓝 0) :=
  ⟨tendsto_sampleSizeSeq_atTop, adaptiveBanditProp_mem_Icc hε0 hε1 hc0 hc1,
    fun j ω t x ht => by
      rw [sampleSizeSeq_div_two] at ht
      simp only [adaptiveBanditProp, ht, ↓reduceIte],
    CoupledPhaseBandits.prop_bandit_failure_part2_diverge hε0 hε1 hc0 hc1⟩

/-- Each draw contains the covariate and arm seed, together with an independent
sphere draw shared across the four columns. -/
noncomputable def banditPhaseLaw (j : ℕ) :=
  (tableMeasure (sampleSizeSeq j)).prod
    (Measure.pi fun _ : Fin (sampleSizeSeq j) => ComplexPhase.unifS3)

instance (j : ℕ) : IsProbabilityMeasure (banditPhaseLaw j) := by
  unfold banditPhaseLaw
  infer_instance

open scoped ComplexOrder in
open Classical in
/-- Scaled linearization error for the periodic CP4 fit, with real-fit fallback. -/
noncomputable def banditPhaseError (j : ℕ) (p : Fin (sampleSizeSeq j) → ℝ → ℝ)
    (w : (Fin (sampleSizeSeq j) → ℝ × ℝ) × (Fin (sampleSizeSeq j) → Fin 4 → ℝ)) : ℝ :=
  let n := sampleSizeSeq j
  let X := fun t => (w.1 t).1
  let A : Fin n → Fin 2 := fun t => if (w.1 t).2 < p t (X t) then 1 else 0
  let Y := fun t => if A t = 1 then multiScaleF (X t) else 0
  let Z := fun t a => ComplexPhase.phaseCol a (w.2 t)
  let η := 1 / (n : ℝ)
  let γ := fun x => ((n : ℝ)⁻¹ * ∑ t, p t x)⁻¹
  let E := fun a => IsUnit (Mmat periodicKernel X A 1 η (fun t => Z t a)).det ∧
    ∃ G, Matrix.PosSemidef G ∧ G * G = Hhat periodicKernel X A 1 η ∧
      Guard G (fun t => Z t a) (1 / 100)
  Real.sqrt n * (thetaAR periodicKernel X A 1 η γ E Z Y - ∫ x, multiScaleF x ∂unif01) -
    (Real.sqrt n)⁻¹ * ∑ t, multiScaleF (X t)

theorem prop_bandit_failure_cp4_reduction {ε c₀ : ℝ}
    (hstar : InferenceToolkit.VanishesInProbability banditPhaseLaw atTop
      (fun j w => banditPhaseError j (detStarProp ε c₀ j) w)) :
    InferenceToolkit.VanishesInProbability banditPhaseLaw atTop
      (fun j w => banditPhaseError j (adaptiveBanditProp ε c₀ j w.1) w) := by
  intro δ hδ
  obtain ⟨C, -, hrec⟩ := recoveryEvent_prob_ge
  have hrate : Tendsto (fun j : ℕ => C * (sampleSizeSeq j : ℝ) ^ (-(3 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_natCast_rpow_of_neg (by norm_num : -(3 : ℝ) < 0)).comp
        tendsto_sampleSizeSeq_atTop).const_mul C
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using (hstar δ hδ).add hrate)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  let bad := (recoveryEvent j)ᶜ ×ˢ (Set.univ : Set (Fin (sampleSizeSeq j) → Fin 4 → ℝ))
  have hbad : (banditPhaseLaw j).real bad ≤ C * (sampleSizeSeq j : ℝ) ^ (-(3 : ℝ)) := by
    unfold bad banditPhaseLaw
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
      probReal_compl_eq_one_sub (measurableSet_recoveryEvent j)]
    linarith [hrec j hj]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hbad))
  intro w hw
  by_cases hr : w.1 ∈ recoveryEvent j
  · left
    have heq : adaptiveBanditProp ε c₀ j w.1 = detStarProp ε c₀ j :=
      funext fun t => funext fun x =>
        (adaptiveBanditProp_eq_detStarProp_on_recoveryEvent ε c₀ hj hr).1 t x
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rwa [← heq]
  · exact Or.inr ⟨hr, Set.mem_univ _⟩

-- ---- \ref{prop:bandit-failure} ----
-- > \item For every $\epsilon\in(0,1/4]$ there is a two-batch policy with probabilities in $[\epsilon,1-\epsilon]$ and a deterministic sequence $n_j\to\infty$ such that
-- > \[
-- >  \sqrt{n_j}(\hat\theta_1^{\mathrm{AR}}-\theta_1)\xrightarrow{p}+\infty
-- >  \qand
-- >  \sqrt{n_j}(\hat\theta_1^{\mathrm{CP-AR}}-\theta_1)
-- >  =\frac1{\sqrt{n_j}}\sum_{t=1}^{n_j}f(X_t)+o_p(1)
-- > \]
-- > under \textrm{CP4}. The policy assigns the first $\floor{n/2}$ units uniformly and uses their empirical Fourier coefficients to favor arm~$1$ where its fitted reward is high.
-- class: full. Part 2 only. Take c₀ = 1/8 for each allowed ε.
-- proved by: prop_bandit_failure_part2 from StarSeparation
def bandit_failure_part2 : Prop :=
  ∀ {ε c₀ : ℝ}, 0 < ε → ε ≤ 1 / 4 → 0 < c₀ → c₀ ≤ 1 / 8 →
    Tendsto sampleSizeSeq atTop atTop ∧
    (∀ (j : ℕ) ω t x, adaptiveBanditProp ε c₀ j ω t x ∈ Set.Icc ε (1 - ε)) ∧
    (∀ (j : ℕ) ω (t : Fin (sampleSizeSeq j)) x, t.val < sampleSizeSeq j / 2 →
      adaptiveBanditProp ε c₀ j ω t x = 1 / 2) ∧
    (∀ M : ℝ, Tendsto
      (fun j : ℕ =>
        (tableMeasure (sampleSizeSeq j)).real
          {ω | Real.sqrt (sampleSizeSeq j : ℝ) *
            (arKRRAdaptive ε c₀ j ω - ∫ x, multiScaleF x ∂unif01) ≤ M})
      atTop (𝓝 0)) ∧
    InferenceToolkit.VanishesInProbability banditPhaseLaw atTop
      (fun j w => banditPhaseError j (adaptiveBanditProp ε c₀ j w.1) w)

end BanditFailure

/-! ## Rate-free Donsker pooling (CPIntegrableEntropy) -/

section Donsker
open CoupledPhaseBandits.CPIntegrableEntropy
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped RealInnerProductSpace
open AdaptiveChaining DonskerEmpiricalProcess BanditInference
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

-- ---- \ref{thm:donsker} ----
-- > \begin{theorem}[Rate-free prefix linearization]
-- > \label{thm:donsker}
-- > Fix $s_{\min}\in(0,1)$ and allow unrestricted arm means $\theta\in\R^K$.
-- > Suppose $\E[\varepsilon_t(k)\mid X_t]=0$ and $\norm{\mu_k-\theta_k}_\infty\le B_\mu$ for each arm $k$.
-- > Assume the following for each $k$.
-- > \begin{enumerate}
-- > \item[(i)] Almost surely each $\pi_t(k\mid\cdot)$ belongs to a class $\calG_{\epsilon,k}$ of functions taking values in $[\epsilon,1]$.
-- > Its convex hull $\overline{\calG}_{\epsilon,k}$ satisfies
-- > \[
-- >  \int_0^1\sup_Q\sqrt{\log N(\varepsilon,\overline{\calG}_{\epsilon,k},L_2(Q))}\,d\varepsilon<\infty.
-- > \]
-- > \item[(ii)] For $\ceil{s_{\min}n}\le r\le n$, $\hat\mu_{r,k}-\theta_k$ belongs almost surely to a class $\calM_k$ bounded by $B_\mu$ with
-- > $\sup_Q\log N(\varepsilon,\calM_k,L_2(Q))\le C_\mu\varepsilon^{-\rho_\mu}$ for $0<\varepsilon\le1$ and some $0<\rho_\mu<2$.
-- > The regressions are uniformly consistent in that
-- > \[
-- > \max_{0 \le k \le K-1}\;\sup_{r \in [\ceil{s_{\min}n},\, n]} \norm{\hat{\mu}_{r,k} - \mu_k}_{L_2(P_X)} \xrightarrow{p} 0.
-- > \]
-- > \end{enumerate}
-- > Then $\hat\theta_{r,k}^{\mathrm{AR}}$ defined by~\eqref{eq:retro-ar} with $r$ in place of $n$ satisfies
-- > \begin{equation}
-- > \label{eq:donsker-linearization}
-- > \max_k\;\max_{\ceil{s_{\min}n}\le r\le n}
-- > \sqrt{r}\,\abs[\Bigg]{\hat{\theta}_{r,k}^{\mathrm{AR}} - \theta_k - \frac{1}{r}\sum_{t=1}^r \Bigl[\mu_k(X_t) - \theta_k + I_{t,k}\gamma_{r,k}(X_t)\varepsilon_t(k)\Bigr]}
-- > \xrightarrow{p} 0.
-- > \end{equation}
-- > \end{theorem}
-- class: full. The allocation identity and policy membership hold for almost every past.
-- The two class conventions are stated immediately before the theorem in the paper.
theorem thm_donsker {J : Type*} {l : Filter J} (N : J → ℕ) [∀ i, NeZero (N i)]
    (hN : Tendsto N l atTop)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (mX : Measurable X)
    {K : ℕ} (Y : Ω → Fin K → ℝ) (μ : Fin K → E → ℝ) (mμ : ∀ k, Measurable (μ k))
    (θ : Fin K → ℝ) {Bμ : ℝ} (hμ_ae : ∀ k, ∀ᵐ z ∂P, |μ k (X z) - θ k| ≤ Bμ)
    (I : ∀ i, Fin K → Fin (N i) → (Fin (N i) → Ω) → Ω → ℝ)
    (hIc : ∀ i k, Causal (I i k)) (mI : ∀ i k t, Measurable (Function.uncurry (I i k t)))
    (hI1 : ∀ i k t x z, |I i k t x z| ≤ 1)
    (pr : ∀ i, Fin K → Fin (N i) → (Fin (N i) → Ω) → E → ℝ)
    (halloc : ∀ i k t, ∀ᵐ u ∂(sampleLaw t.val P), ∀ x : Fin (N i) → Ω,
      (∀ j : Fin t.val, x ⟨j.val, lt_trans j.isLt t.isLt⟩ = u j) →
      ∀ φ : E → ℝ, Measurable φ → (∃ B, ∀ e, |φ e| ≤ B) →
      ∫ z, I i k t x z * φ (X z) ∂P = ∫ z, pr i k t x (X z) * φ (X z) ∂P)
    {ε : ℝ} (hε : 0 < ε) (G : Fin K → Set (E → ℝ))
    (hprG_ae : ∀ i k t, ∀ᵐ u ∂(sampleLaw t.val P), ∀ x : Fin (N i) → Ω,
      (∀ j : Fin t.val, x ⟨j.val, lt_trans j.isLt t.isLt⟩ = u j) → pr i k t x ∈ G k)
    (hG_rng : ∀ k, ∀ g ∈ G k, ∀ e, ε ≤ g e ∧ g e ≤ 1)
    (hGent : ∀ k, HasIntegrableSupEntropy (fun g : convexHull ℝ (G k) => (g : E → ℝ)))
    (hGpt : ∀ k, Pointwise (fun g : G k => (g : E → ℝ)))
    (M : Fin K → Set (E → ℝ)) {ρμ : ℝ} (hρμ0 : 0 < ρμ) (hρμ : ρμ < 2)
    (hMcov : ∀ k, CoveredFin (fun m : M k => (m : E → ℝ)) ρμ)
    (hMpt : ∀ k, Pointwise (fun m : M k => (m : E → ℝ)))
    {s : ℝ} (hs : 0 < s)
    (μhat : ∀ i, Fin K → ℕ → (Fin (N i) → Ω) → E → ℝ)
    (hμhatM_ae : ∀ i k r, ⌈s * N i⌉₊ ≤ r → r ≤ N i →
      ∀ᵐ x ∂(sampleLaw (N i) P), (fun e => μhat i k r x e - θ k) ∈ M k)
    (hcons : ∀ k, ∀ η > 0, Tendsto (fun i => (sampleLaw (N i) P).real {x | ∃ r, ⌈s * N i⌉₊ ≤ r ∧
        r ≤ N i ∧ η ≤ ∫ z, (μhat i k r x (X z) - μ k (X z)) ^ 2 ∂P}) l (𝓝 0)) :
    ∀ η > 0, Tendsto (fun i => (sampleLaw (N i) P).real {x | ∃ k : Fin K, ∃ r, ⌈s * N i⌉₊ ≤ r ∧
        r ≤ N i ∧ η ≤ √r * |arPrefix X (fun z => Y z k) (I i k) (pr i k) (μhat i k r x) r x -
          θ k -
          arInfluence X (fun z => Y z k) (I i k) (pr i k) (μ k) (θ k) r x|})
        l (𝓝 0) :=
  CoupledPhaseBandits.CPIntegrableEntropy.thm_donsker_sup_entropy
    N hN P X mX Y μ mμ θ hμ_ae I hIc mI hI1 pr halloc hε G hprG_ae hG_rng hGent hGpt
    M hρμ0 hρμ hMcov hMpt hs μhat hμhatM_ae hcons

end Donsker

/-! ## Supporting lemmas (CPPolicyGrid) -/

section Lemmas
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped RealInnerProductSpace
open AdaptiveChaining
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

-- ---- \ref{lem:convex-hull-entropy} ----
-- > \begin{lemma}[Hilbert convex-hull covering entropy]
-- > \label{lem:convex-hull-entropy}
-- > Let $H$ be a real Hilbert space and let $\calF \subset \{h \in H : \norm{h}_H \le 1\}$.
-- > \begin{enumerate}
-- > \item \emph{(Polynomial covering \citep[Theorem~2.6.9]{vaart1996weak}.)} If $N(\varepsilon, \calF, H) \le C\varepsilon^{-V}$ for all $\varepsilon \in (0, 1]$ with $C \ge 1$ and $V > 0$, then there exists $K_{C,V} < \infty$ depending only on $(C, V)$ such that for all $\varepsilon \in (0, 1/2]$,
-- > \[
-- > \log N\bigl(\varepsilon, \operatorname{conv}(\calF), H\bigr)
-- > \le K_{C,V}\,\varepsilon^{-2V/(V+2)}\log(1/\varepsilon). \]
-- class: full, stated with explicit constant `3 · hullSharpConst (C · 2^V) V` and finite nets for the
-- covering numbers.
theorem lem_convex_hull_entropy_part1 (F : Set H) {C V : ℝ} (hC : 1 ≤ C) (hV : 0 ≤ V)
    (hb : ∀ x ∈ F, ‖x‖ ≤ 1)
    (cover : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ S : Finset H,
      (S.card : ℝ) ≤ C * t^(-V) ∧ ∀ x ∈ F, ∃ y ∈ S, ‖x - y‖ ≤ t)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1/2) :
    ∃ U : Finset H, (U.card : ℝ) ≤
        exp ((3 * hullSharpConst (C * 2 ^ V) V) * ε^(-(2*V/(V+2))) * log (1/ε)) ∧
      ∀ x ∈ convexHull ℝ F, ∃ u ∈ U, ‖x - u‖ ≤ ε :=
  CoupledPhaseBandits.hull_poly_external (F := F) (C := C) (V := V) (hC := hC) (hV := hV) (hb := hb) (cover := cover) (ε := ε) (hε := hε) (hε2 := hε2)

-- ---- \ref{lem:convex-hull-entropy} ----
-- > \item \emph{(Power-law metric entropy \citep[Corollary~2.6.12]{vaart1996weak}.)}
-- > \par\noindent If $\log N(\varepsilon, \calF, H) \le C\varepsilon^{-\rho_0}$ for all $\varepsilon \in (0, 1]$ with $C > 0$ and $\rho_0 \in (0, 2)$, then there exists $K_{C,\rho_0} < \infty$ depending only on $(C, \rho_0)$ such that for all $\varepsilon \in (0, 1/2]$,
-- > \[
-- > \log N\bigl(\varepsilon, \operatorname{conv}(\calF), H\bigr)
-- > \le K_{C,\rho_0}\,\varepsilon^{-2}\bigl(\log(1/\varepsilon)\bigr)^{1 - 2/\rho_0},
-- > \]
-- > and in particular $\int_0^1 \sqrt{\log N(\varepsilon, \operatorname{conv}(\calF), H)}\,d\varepsilon < \infty$ whenever $\rho_0 \in (0, 2/3)$.
-- class: full, with explicit constant `hullPowerConst C ρ₀`.
theorem lem_convex_hull_entropy_part2 (F : Set H) {C ρ₀ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ₀) (hρ2 : ρ₀ < 2)
    (hb : ∀ x ∈ F, ‖x‖ ≤ 1)
    (cover : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ S : Finset H,
      (S.card : ℝ) ≤ exp (C * t ^ (-ρ₀)) ∧ ∀ x ∈ F, ∃ y ∈ S, ‖x - y‖ ≤ t)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1/2) :
    (∃ U : Finset H, (U.card : ℝ) ≤
        exp (hullPowerConst C ρ₀ * ε ^ (-2 : ℝ) * (log (1/ε)) ^ (1 - 2 / ρ₀)) ∧
      ∀ x ∈ convexHull ℝ F, ∃ u ∈ U, ‖x - u‖ ≤ ε) ∧
    (ρ₀ < 2/3 →
      let N := fun t : ℝ => Metric.externalCoveringNumber t.toNNReal (convexHull ℝ F)
      (∀ t > 0, N t ≠ ⊤) ∧
        IntegrableOn (fun t : ℝ => √(log ((N t).toNat : ℝ))) (Set.Ioc 0 1) volume) :=
  ⟨hull_power_net F hC hρ0 hρ2 hb cover hε hε2,
    fun h => hull_power_dudley F hC hρ0 h hb cover⟩

-- ---- \ref{lem:convex-hull-entropy} ----
-- > and in particular $\int_0^1 \sqrt{\log N(\varepsilon, \operatorname{conv}(\calF), H)}\,d\varepsilon < \infty$ whenever $\rho_0 \in (0, 2/3)$.
-- class: full. The integral uses the minimum external covering cardinality on (0, 1].
theorem lem_convex_hull_entropy_dudley (F : Set H) {C ρ₀ : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ₀) (hρ23 : ρ₀ < 2/3)
    (hb : ∀ x ∈ F, ‖x‖ ≤ 1)
    (cover : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ S : Finset H,
      (S.card : ℝ) ≤ exp (C * t ^ (-ρ₀)) ∧ ∀ x ∈ F, ∃ y ∈ S, ‖x - y‖ ≤ t) :
    let N := fun t : ℝ => Metric.externalCoveringNumber t.toNNReal (convexHull ℝ F)
    (∀ t > 0, N t ≠ ⊤) ∧
      IntegrableOn (fun t : ℝ => √(log ((N t).toNat : ℝ))) (Set.Ioc 0 1) volume :=
  hull_power_dudley F hC hρ0 hρ23 hb cover

-- ---- \ref{lem:truncation-reduction} ----
-- > \begin{lemma}[Shift reduction and third-moment pathwise truncation]
-- > \label{lem:truncation-reduction}
-- > Under the hypotheses of \Cref{thm:super-donsker}, set $B_n = n^{1/3}(\log(n+2))^{1/4}$ and $\mathcal{A}_n = \bigl\{\max_{1 \le t \le n,\, 0 \le j < K}\abs{\varepsilon_t(j)} \le B_n\bigr\}$.
-- > \begin{enumerate}
-- > \item On each virtual table and on the realized path, hold the assignments, policies and multipliers fixed.
-- > Subtracting $\theta_k$ from the rewards on arm $k$ subtracts $\theta_k$ from both $\hat\theta_k^{\mathrm{CP-AR}}$ and $\hat\theta_k^{\mathrm{CP-Bal}}$ and leaves $\widehat V_{k,0}^{\mathrm{CP}}$ unchanged.
-- > Thus for arm $k$ we may take $\theta_k=0$ and $\norm{\mu_k}_\infty\le B_\mu$.
-- class: full. The two arms may use different fallback decisions. The variance
-- identity holds for all fixed weights, hence for those of either estimator.
omit [MeasurableSpace E] in
theorem lem_truncation_reduction_part1 {n B : ℕ} [NeZero K] {ker : E → E → ℝ}
    {X : Fin n → E} {A : Fin n → Fin K} {η : ℝ} (hK : PSDKernel ker) (hη : 0 < η)
    (k : Fin K) (hNk : 2 ≤ Fintype.card (Arm A k)) (hN0 : 2 ≤ Fintype.card (Arm A 0))
    (hB : 0 < B) (Ek E0 : Fin B → Prop) [DecidablePred Ek] [DecidablePred E0]
    (Z : Fin n → Fin B → ℂ) (hZ : ∀ j, (1 / (B : ℝ)) * ∑ a, (Z j a).re = 1)
    (hk : ∀ a, Ek a → AcceptedColumn ker X A k η (fun j => Z j a))
    (h0 : ∀ a, E0 a → AcceptedColumn ker X A 0 η (fun j => Z j a))
    (γ : E → ℝ) (Y : Fin n → ℝ) (θ : Fin K → ℝ) :
    let Y' := fun t => Y t - θ (A t)
    thetaAR ker X A k η γ Ek Z Y' = thetaAR ker X A k η γ Ek Z Y - θ k ∧
    thetaBal ker X A k η Ek Z Y' = thetaBal ker X A k η Ek Z Y - θ k ∧
    ∀ (wk : Arm A k → ℝ) (w0 : Arm A 0 → ℝ),
      Vhat ker X A η k Ek E0 Z wk w0 Y' = Vhat ker X A η k Ek E0 Z wk w0 Y := by
  have ht := (prop_algebra_part1 hK hη hNk hB Ek Z hZ hk γ Y (-θ)).2.2
  have hv := (TCP_shift hK hη k hNk hN0 hB Ek E0 Z hZ
    (fun a ha => accepted_column_denominator hK hη hNk (hk a ha))
    (fun a ha => accepted_column_denominator hK hη hN0 (h0 a ha)) γ Y (-θ) 0).1
  exact ⟨ht.1, ht.2, hv⟩

-- ---- \ref{lem:truncation-reduction} ----
-- > \item $\Pr(\mathcal{A}_n^c) \le K M (\log(n+2))^{-3/4} \to 0$, and on $\mathcal{A}_n$ every realized outcome satisfies $Y_t(j) = \mu_j(X_t) + m_{n,j}(X_t) + \tilde{\varepsilon}_{n,t}(j)$, where $m_{n,j}(x) = \E[\varepsilon_t(j)\ind{\abs{\varepsilon_t(j)} \le B_n} \mid X_t = x]$ satisfies $\norm{m_{n,j}}_\infty \le M B_n^{-2} = M n^{-2/3}(\log(n+2))^{-1/2}$ and $\tilde{\varepsilon}_{n,t}(j) = \varepsilon_t(j)\ind{\abs{\varepsilon_t(j)} \le B_n} - m_{n,j}(X_t)$ satisfies $\E[\tilde{\varepsilon}_{n,t}(j) \mid X_t] = 0$, $\E[\tilde{\varepsilon}_{n,t}(j)^2 \mid X_t] \le M^{2/3} =: \bar{\sigma}^2$, and $\abs{\tilde{\varepsilon}_{n,t}(j)} \le 2 B_n$. By outcome linearity of~\eqref{eq:cp-estimators}, whenever $\sum_{s=1}^{N_k}(\bar{w}_{k,s}^{\mathrm{CP}})^2 = O_p(n^{-1})$, the truncation-bias shift $\sum_{s=1}^{N_k}\bar{w}_{k,s}^{\mathrm{CP}} m_{n,k}(X_{i_s})$ is $O_p(n^{-2/3}(\log n)^{-1/2}) = o_p(n^{-1/2})$.
-- class: full. Each arm's error kernel disintegrates the same row law. The index
-- type S can depend on the experimental path, including the phases and arm draws.
open scoped ReaderProbability in
theorem lem_truncation_reduction_part2
    (P : Measure E) [IsProbabilityMeasure P]
    (Pt : Measure (E × (Fin K → ℝ))) [IsProbabilityMeasure Pt]
    (Q : Fin K → Kernel E ℝ) [∀ k, IsMarkovKernel (Q k)]
    (hk : ∀ k, Pt.map (fun z => (z.1, z.2 k)) = P ⊗ₘ Q k)
    {M : ℝ} (hM : 0 ≤ M) (hmean : ∀ k x, ∫ y, y ∂Q k x = 0)
    (h3 : ∀ k x, Integrable (fun y : ℝ => |y| ^ 3) (Q k x))
    (hb : ∀ k x, ∫ y, |y| ^ 3 ∂Q k x ≤ M) :
    (Tendsto (fun n : ℕ => (K : ℝ) * M * (log ((n : ℝ) + 2)) ^ (-(3:ℝ)/4)) atTop (𝓝 0) ∧
    ∀ (n : ℕ) [NeZero n],
      let B := thirdMomentCutoff n
      (Measure.pi fun _ : Fin n => Pt).real {z | ∃ t k, B < |(z t).2 k|} ≤
        (K : ℝ) * M * (log ((n : ℝ) + 2)) ^ (-(3:ℝ)/4) ∧
      M / B ^ 2 = M * (n : ℝ) ^ (-(2:ℝ)/3) * (log ((n : ℝ) + 2)) ^ (-(1:ℝ)/2) ∧
      ∀ k x, let m := CP4Instance.truncMean (Q k) B x
             let e := CP4Instance.truncErr (Q k) B x
             |m| ≤ M / B ^ 2 ∧
             (∀ μ y : ℝ, |y| ≤ B → μ + y = μ + m + e y) ∧
             (∫ y, e y ∂Q k x) = 0 ∧ (∫ y, e y ^ 2 ∂Q k x) ≤ M ^ ((2:ℝ)/3) ∧
             ∀ y, |e y| ≤ 2 * B) ∧
    ∀ {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] (Pr : ∀ n, Measure (W n))
      [∀ n, IsProbabilityMeasure (Pr n)] (S : ∀ n, W n → Type*) [∀ n ω, Fintype (S n ω)],
      (∀ n ω, Fintype.card (S n ω) ≤ n) →
      ∀ (w : ∀ n ω, S n ω → ℝ) (X : ∀ n ω, S n ω → E) (k : Fin K),
        (fun n ω => ∑ s, (w n ω s) ^ 2) =Oₚ[Pr] (fun n => (n : ℝ)⁻¹) →
        let bias := fun n ω => ∑ s, w n ω s *
          CP4Instance.truncMean (Q k) (thirdMomentCutoff n) (X n ω s)
        bias =Oₚ[Pr] (fun n => (thirdMomentCutoff n ^ 2)⁻¹) ∧
        bias =oₚ[Pr] (fun n => (√(n : ℝ))⁻¹) := by
  have h := truncation_with_joint_law P Pt Q hk hM hmean h3 hb
  refine ⟨h, ?_⟩
  intro W _ Pr _ S _ hcard w X k hw
  refine weighted_bias_rates Pr S hcard w
    (fun n ω s => CP4Instance.truncMean (Q k) (thirdMomentCutoff n) (X n ω s)) hM ?_ hw
  intro n hn ω s
  have : NeZero n := ⟨by omega⟩
  exact ((h.2 n).2.2 k (X n ω s)).1

-- ---- \ref{lem:policy-grid} ----
-- > \begin{lemma}[Virtual-table policy-grid coupling]
-- > \label{lem:policy-grid}
-- > Under \Cref{assump:batched-policy}, set $P_{\mathrm{tot},n} = T_n K d_{\mathrm{pol}}$. There exists a deterministic finite net $\mathcal{N}_n \subset \{1, \dots, \bar{\tau}_n\} \times \mathcal{P}_n$ of cardinality $\abs{\mathcal{N}_n} \le \bar{\tau}_n (C_0 n^{2 + \nu_\Theta})^{P_{\mathrm{tot},n}}$ such that for $J_0 = \ceil{(3 + \nu_\Theta)P_{\mathrm{tot},n}} + 4$, with probability at least $1 - O(n^{-3})$, every $\boldsymbol{\Xi} = (\tau, \boldsymbol{\Theta}) \in \{1, \dots, \bar{\tau}_n\} \times \mathcal{P}_n$ admits a grid point $\boldsymbol{\Theta}^\dagger = (\tau, \boldsymbol{\Theta}_{\mathrm{grid}}^\dagger) \in \mathcal{N}_n$ satisfying simultaneously
-- > \begin{equation}
-- > \label{eq:grid-coupling}
-- > \sup_{1 \le t \le n}\;\sup_{x \in \mathcal{X}}\norm{g_t^{(\boldsymbol{\Xi})}(x) - g_t^{(\boldsymbol{\Theta}^\dagger)}(x)}_\infty \le n^{-2},
-- > \qquad
-- > \norm{\gamma_{n,k}^{(\boldsymbol{\Xi})} - \gamma_{n,k}^{(\boldsymbol{\Theta}^\dagger)}}_\infty \le \epsilon^{-2}n^{-2},
-- > \end{equation}
-- > and $\sum_{t=1}^n \ind{A_t(\boldsymbol{\Xi}) \ne A_t(\boldsymbol{\Theta}^\dagger)} \le J_0$.
-- > \end{lemma}
-- class: full, with explicit cardinality and failure bound, uniform in the number of batches `T`.
open Classical in
theorem lem_policy_grid {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {U : Ω → ℝ} (mX : Measurable X) (mU : Measurable U) (hind : IndepFun X U P)
    (hU : P.map U = volume.restrict (Set.Icc (0:ℝ) 1))
    {T d : ℕ} {ψ : (Fin K → ℝ) → Fin K → ℝ} {Lψ : NNReal} (hψ : LipschitzWith Lψ ψ)
    (hsum : ∀ v, ∑ k, ψ v k = 1) {ε : ℝ} (hε : 0 < ε) (hfloor : ∀ v k, ε ≤ ψ v k)
    {Φ : E → Fin d → ℝ} (mΦ : Measurable Φ) {BΦ : ℝ} (hB : 0 ≤ BΦ)
    (hΦ : ∀ x j, |Φ x j| ≤ BΦ) {CΘ ν : ℝ} (hC : 0 ≤ CΘ) (hν : 0 ≤ ν)
    {n τ_bar : ℕ} [NeZero n] (_hτ_le : τ_bar ≤ n) (batch : Fin n → Fin T) :
    let Ptot := T * K * d
    let C₀ := 2 * CΘ * (Lψ * d * BΦ + 1) + 1
    let J₀ := ⌈(3 + ν) * (Ptot : ℝ)⌉₊ + 4
    let Adm := {Θ : Fin T × Fin K × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν}
    ∃ GridTau : Finset (ℕ × (Fin T × Fin K × Fin d → ℝ)),
      (∀ p ∈ GridTau, p.1 ∈ Finset.Icc 1 τ_bar ∧ p.2 ∈ Adm) ∧
      (GridTau.card : ℝ) ≤ (τ_bar : ℝ) * (C₀ * (n : ℝ) ^ (2 + ν)) ^ Ptot ∧
      (Measure.pi fun _ : Fin n => P).real
        {x | ¬ ∀ τ ∈ Finset.Icc 1 τ_bar, ∀ Θ ∈ Adm, ∃ p ∈ GridTau, p.1 = τ ∧
          (∀ t y k, |policyAtTau ψ Φ batch τ Θ t y k - policyAtTau ψ Φ batch p.1 p.2 t y k| ≤
            ((n : ℝ) ^ 2)⁻¹) ∧
          (∀ k y, |retroWeightTau ψ Φ batch τ Θ k y - retroWeightTau ψ Φ batch p.1 p.2 k y| ≤
            (ε ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹) ∧
          flipsTau ψ Φ batch X U τ Θ p.1 p.2 x ≤ J₀} ≤
        (τ_bar : ℝ) * (2 * (K : ℝ) ^ 2) ^ 5 *
          (C₀ * (2 * (K : ℝ) ^ 2) ^ (3 + ν) / (n : ℝ)) ^ Ptot * ((n : ℝ) ^ 4)⁻¹ :=
  CoupledPhaseBandits.policy_grid_coupling_zero_burnin (P := P) (X := X) (U := U) (mX := mX) (mU := mU) (hind := hind) (hU := hU) (T := T) (d := d) (ψ := ψ) (Lψ := Lψ) (hψ := hψ) (hsum := hsum) (ε := ε) (hε := hε) (hfloor := hfloor) (Φ := Φ) (mΦ := mΦ) (BΦ := BΦ) (hB := hB) (hΦ := hΦ) (CΘ := CΘ) (ν := ν) (hC := hC) (hν := hν) (n := n) (τ_bar := τ_bar) (_hτ_le := _hτ_le) (batch := batch)

end Lemmas

/-! ## Guard concentration and comparison with a grid policy (CPPolicyGrid) -/

section Guard
universe uPhase
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped RealInnerProductSpace
open Matrix ComplexBilinearNeumann
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

open CP4Instance CP4Adaptive CP4Bridge CP4NoFlip CP4GuardUnion CP4Trunc CP4TruncReal
  CP4Full CP4Part2Full GuardSwap
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section
variable {ιφ : Type*}
    (P : Measure X) [IsProbabilityMeasure P]
    {Kf : X → H} {κ ε : ℝ}
    (hK_sm : StronglyMeasurable Kf) (hK_bd : ∀ x, ‖Kf x‖ ≤ κ)
    (htot : ∀ f : H, (∀ x, ⟪f, Kf x⟫_ℝ = 0) → f = 0) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (e : H) (he : (e = 0 ∧ ∀ f : H, (∫ x, ⟪Kf x, f⟫_ℝ ∂P) = 0) ∨ (∀ x, ⟪Kf x, e⟫_ℝ = 1))
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) {C₁' δL : ℝ} (hδL : 0 < δL) (hδL1 : δL ≤ 1)
    (hLev : ∀ n, 1 ≤ n →
      leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) (hη n) ≤
        C₁' * (n : ℝ) ^ (1 - δL))
    {nA d : ℕ} {ψ : (Fin nA → ℝ) → Fin nA → ℝ} {Lψ : NNReal} (hψ : LipschitzWith Lψ ψ)
    (hsum : ∀ v, ∑ j, ψ v j = 1) (hfloor : ∀ v j, ε ≤ ψ v j)
    {Φ : X → Fin d → ℝ} (mΦ : Measurable Φ) {BΦ : ℝ} (hB : 0 ≤ BΦ)
    (hΦ : ∀ x j, |Φ x j| ≤ BΦ) {CΘ ν : ℝ} (hC : 0 ≤ CΘ) (hν : 0 ≤ ν)
    (T : ℕ → ℕ) (batch : ∀ n, Fin n → Fin (T n)) {CT ζ : ℝ} (hCT : 0 ≤ CT) (hζ0 : 0 ≤ ζ)
    (hT : ∀ n, 1 ≤ n → (T n : ℝ) ≤ CT * (n : ℝ) ^ ζ)
    (φ : HilbertBasis ιφ ℝ (Lp ℝ 2 P)) (l : ιφ → ℝ) (hl : ∀ i, 0 ≤ l i)
    (heig : ∀ i, rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)
      ((rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)).adjoint (φ i)) =
      l i • φ i)
    {M_μ κμ : ℝ} (μ_fn : Fin nA → X → ℝ) (hμ_m : ∀ k, Measurable (μ_fn k)) (hM0 : 0 ≤ M_μ)
    (hμ_bd : ∀ k x, |μ_fn k x| ≤ M_μ) (hμ_mem : ∀ k, MemLp (μ_fn k) 2 P)
    (hκμ0 : 0 ≤ κμ) (hκμ1 : κμ ≤ 1)
    (hμ_int : ∀ k, MemInterpSpace φ l κμ ((hμ_mem k).toLp (μ_fn k)))
    (Pt : Measure (X × (Fin nA → ℝ))) [IsProbabilityMeasure Pt] (hP : Pt.map Prod.fst = P)
    (hζδ : ζ < δL)
    {Ω_Z : Type uPhase} [MeasurableSpace Ω_Z] (PZ : Measure Ω_Z) [IsProbabilityMeasure PZ]
    (Z : Fin 5 → Ω_Z → ℂ) (hZm : ∀ a, Measurable (Z a))
    (hZb : ∀ a u, ‖Z a u‖ ≤ 2) (hZe : ∀ a, ∫ u, Z a u ∂PZ = 1)
    (hlast : Z (Fin.last 4) = fun _ => 1) (hZ : ∀ a u, Z a u ≠ 0)
    (θ : Fin nA → ℝ)
    (Θh : ∀ n, VTTable n (X × (Fin nA → ℝ)) ℝ Ω_Z → (Fin (T n) × Fin nA × Fin d → ℝ))
    (hbatch : ∀ n, Monotone (batch n))
    (hobs : ∀ n (b : Fin (T n)), obsMeasurable ψ Φ (batch n) θ μ_fn (Θh n) b)
    (hΘ : Tendsto (fun n => (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw
      PZ).real {ω | Θh n ω ∉
        {Θ : Fin (T n) × Fin nA × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν}}) atTop (𝓝 0))

include htot hε hε1 hκ he hδL hδL1 hLev hψ hsum hfloor mΦ hB hΦ hC hν hCT hζ0 hT
  hl heig hμ_m hM0 hμ_bd hκμ0 hκμ1 hμ_int hP hζδ hZm hZb hZe hlast hZ hbatch hobs hΘ

-- ---- \ref{lem:guard-swap} ----
-- > \begin{lemma}[Conditioning and agreement with the realized assignments]
-- > \label{lem:guard-swap}
-- > Assume the hypotheses of \Cref{thm:super-donsker}(a) or (b).
-- > \begin{enumerate}
-- > \item Given $\mathcal D_n$ with $N_k\ge2$, put $\widehat L_{n,k}=1\vee\max_t\norm{\widehat R_k^{1/2}\tilde K_{X_t}}^2$, where $\widehat R_k=\widetilde A_{k,\mathbf1}^{-1}$. For each column $a$,
-- > \[
-- >  \Pr_Z\left(\left.\norm{\widehat R_k^{1/2}(\widetilde A_{k,Z_{\cdot a}}-\widetilde A_{k,\mathbf1})\widehat R_k^{1/2}}_{\mathrm{op}}
-- >  \ge\tfrac12\right|\mathcal D_n\right)
-- >  \le8\widehat L_{n,k}\exp(-c_0 n/\widehat L_{n,k}).
-- > \]
-- > Moreover $\widehat L_{n,k}=O_p(L(\eta_n))$ and under \textrm{CP4} all guards pass with probability tending to one.
-- class: full. The fixed-table bound uses the empirical inverse square root
-- and the maximum over all rows. The second conjunct uses observed history.
open Classical in
theorem lem_guard_swap_part1 {δ : ℝ} (hδ : 0 < δ) :
    (∀ {n : ℕ} [NeZero n] {Ω : Type uPhase} [MeasurableSpace Ω] (Pcol : Measure Ω)
    [IsProbabilityMeasure Pcol] (K : Fin n → H) (r : Fin n → ℝ) (hr : ∀ t, 0 ≤ r t)
    (_hr1 : ∀ t, r t ≤ 1) (hit : ∃ t, r t = 1) {η : ℝ} (hη : 0 < η)
    (Zc : Fin n → Ω → ℂ) (_hi : iIndepFun Zc Pcol)
    (_hmZ : ∀ t, AEStronglyMeasurable (Zc t) Pcol)
    (_hbZ : ∀ t, ∀ᵐ ω ∂Pcol, ‖Zc t ω - 1‖ ≤ 3)
    (_hz : ∀ t, ∫ ω, Zc t ω ∂Pcol = 1),
    let S := empiricalRoot K r hr hit hη
    let L := empiricalLeverage K S
    Pcol.real {ω | (1/2 : ℝ) ≤ ‖whitenedOp (fun t => ofReal (empiricalRow K r S t))
      (fun t => Zc t ω) - ContinuousLinearMap.id ℂ (Complexify (AugH H))‖} ≤
      8 * L * Real.exp (- guardBernsteinConst * (n : ℝ) / L)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw PZ).real
        {ω | ¬ (let I := realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω)
                ∀ k : Fin nA,
                  LeverageBound (fun t => Kf (ω t).1.1.1.1)
                    (fun t => I k t (ω t).1.1.1.1 (ω t).1.2) (hη n)
                    (max 1 (8 / 7 * (2 * (1 + κ * ‖e‖) ^ 2 / ε) *
                      leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) (hη n))) ∧
                  ∀ A : Fin n → Fin nA,
                    (∀ t, ind A k t = (I k t (ω t).1.1.1.1 (ω t).1.2 : ℂ)) →
                    ∀ a, pass Kf (η n) (I k) (projT ω) A k (Z a))} ≤ δ := by
  refine ⟨?_, ?_⟩
  · intro n _ Ω _ Pcol _ K r hr hr1 hit η hη Zc hi hm hb hz
    exact empirical_tail Pcol K r hr hr1 hit hη Zc hi hm hb hz
  have hd := near_design P hK_sm hK_bd htot hε hε1 hκ e he hη hδL hδL1 hLev hψ hsum hfloor
    mΦ hB hΦ hC hν T batch hCT hζ0 hT φ l hl heig μ_fn hμ_m hM0 hμ_bd hμ_mem hκμ0 hκμ1
    hμ_int Pt hP hζδ PZ Z hZm hZb hZe θ Θh hbatch hobs hΘ hδ
  filter_upwards [hd] with n hn'
  intro hn0
  have hn : 1 ≤ n := NeZero.one_le
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hn' hn)
  intro ω hw hD
  apply hw
  intro I k
  refine ⟨leverage_bound _ _ _ ?_ ?_ ?_, pass_of_near P hK_sm hK_bd hn hε (hη n) hlast hZ hD k⟩
  · have := one_le_leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) (hη n)
    exact mul_nonneg (by positivity) (zero_le_one.trans this)
  · intro t
    unfold I realArm
    rw [intervalArm_eq_ite]
    split_ifs <;> simp
  · exact fun i => leverage_of_near P hK_sm hK_bd e he hn hε hε1 (hη n) hlast hD k (ω i).1.1.1.1

-- ---- \ref{lem:guard-swap} ----
-- > Moreover $\widehat L_{n,k}=O_p(L(\eta_n))$ and under \textrm{CP4} all guards pass with probability tending to one.
-- class: full. For CP4 use cpCols, whose last column is one.
-- For CP1 use signs. Its four identical phase slots require only one solve.
open Classical in
theorem lem_guard_swap_guard_pass {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw PZ).real
        {ω | ¬ (let I := realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω)
                ∀ k : Fin nA,
                  LeverageBound (fun t => Kf (ω t).1.1.1.1)
                    (fun t => I k t (ω t).1.1.1.1 (ω t).1.2) (hη n)
                    (max 1 (8 / 7 * (2 * (1 + κ * ‖e‖) ^ 2 / ε) *
                      leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) (hη n))) ∧
                  ∀ A : Fin n → Fin nA,
                    (∀ t, ind A k t = (I k t (ω t).1.1.1.1 (ω t).1.2 : ℂ)) →
                    ∀ a, pass Kf (η n) (I k) (projT ω) A k (Z a))} ≤ δ :=
  (lem_guard_swap_part1 P hK_sm hK_bd htot hε hε1 hκ e he hη hδL hδL1 hLev hψ hsum hfloor
    mΦ hB hΦ hC hν T batch hCT hζ0 hT φ l hl heig μ_fn hμ_m hM0 hμ_bd hμ_mem hκμ0 hκμ1
    hμ_int Pt hP hζδ PZ Z hZm hZb hZe hlast hZ θ Θh hbatch hobs hΘ hδ).2

-- ---- \ref{lem:guard-swap} ----
-- > \item On the $1-O(n^{-3})$ event of \Cref{lem:policy-grid}, choose a grid point $\boldsymbol\Theta^\dagger$ satisfying~\eqref{eq:grid-coupling} for the realized parameters when they lie in the covered set.
-- > With probability tending to one all assignments agree. With $I_{t,k}$ denoting the realized indicators,
-- > \[
-- > \begin{aligned}
-- >  &\hat{\theta}_k^{\mathrm{CP-AR}}(\widehat{\boldsymbol{\Theta}}) - \hat{\theta}_k^{\mathrm{CP-AR}}(\boldsymbol{\Theta}^\dagger)\\
-- >  &\qquad= \frac1n\sum_{t=1}^n I_{t,k}\Bigl[\gamma_{n,k}^{(\widehat{\boldsymbol{\Theta}})}(X_t) - \gamma_{n,k}^{(\boldsymbol{\Theta}^\dagger)}(X_t)\Bigr]\varepsilon_t(k) + o_p(n^{-1/2}).
-- > \end{aligned} \]
-- class: full. CloseScores compares every policy within both grid tolerances
-- on the shared draws. Fin.castSucc selects the four sphere columns. A single
-- zero index selects the sign column. Both choices share the same error bound.
set_option maxHeartbeats 1200000 in
open Classical in
theorem lem_guard_swap_part2
    (Kerr : Fin nA → Kernel X ℝ) [∀ k, IsMarkovKernel (Kerr k)]
    (hk : ∀ k, Pt.map (fun z : X × (Fin nA → ℝ) => (z.1, z.2 k)) = P ⊗ₘ Kerr k)
    {M3 : ℝ} (hM3_0 : 0 ≤ M3)
    (h3 : ∀ k x, Integrable (fun y : ℝ => |y| ^ 3) (Kerr k x))
    (hM3 : ∀ k x, ∫ y, |y| ^ 3 ∂Kerr k x ≤ M3)
    {B : ℕ} [NeZero B] (σ : Fin B → Fin 5) (k : Fin nA)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw PZ).real
        {ω | ¬ CloseScores Kf (η n) ε s (policyAtTau ψ Φ (batch n) (tauHat nA ω)
          (Θh n ω)) Z σ θ μ_fn k ω} ≤ δ := by
  have hδ3 : 0 < δ / 3 := by positivity
  have hd := near_design P hK_sm hK_bd htot hε hε1 hκ e he hη hδL hδL1 hLev hψ hsum hfloor
    mΦ hB hΦ hC hν T batch hCT hζ0 hT φ l hl heig μ_fn hμ_m hM0 hμ_bd hμ_mem hκμ0 hκμ1
    hμ_int Pt hP hζδ PZ Z hZm hZb hZe θ Θh hbatch hobs hΘ hδ3
  have hr := part1a_trunc_rate 0 (9 / 7 * nA * ε⁻¹) ε (1 / 100) M3 (|θ k| + M_μ)
  simp only [zero_mul, zero_add] at hr
  have hK : 0 < nA := Nat.pos_of_ne_zero fun h => by
    subst h
    simpa using hsum 0
  obtain ⟨-, hPt3, hPtM3, -⟩ := third_moment_consequences P Pt Kerr hk hM3_0 h3 hM3
  filter_upwards [eventually_ge_atTop 1, hd, eventually_le_of_tendsto_zero hr hs,
    eventually_le_of_tendsto_zero (tendsto_tail M3) hδ3,
    eventually_le_of_tendsto_zero (tendsto_const_div_nat (2 * nA * ((nA - 1 : ℕ) : ℝ))) hδ3]
    with n hn hnD hrate ht hf
  have : NeZero n := ⟨by omega⟩
  have hpred := policy_predictable hK hψ mΦ (batch n) (hbatch n) (Θh n)
    (hΘpred_of_obs hK hψ mΦ (batch n) (hbatch n) θ hμ_m (Θh n) (hobs n))
    Pt (errSlot X (Fin nA → ℝ)) PZ
  have hN := CP4NoFlip.noFlip_actions (P := vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw PZ)
    (fun t ω => policyAtTau ψ Φ (batch n) (tauHat nA ω) (Θh n ω) t (ω t).1.1.1.1)
    (fun t ω => (ω t).1.2) (fun t => (hpred t).1)
    (fun t => (measurable_snd.comp measurable_fst).comp (measurable_pi_apply t))
    (fun t => (hpred t).2) (fun t => vtTableLaw_map_u Pt (errSlot X (Fin nA → ℝ)) PZ t)
    (fun t ω => policyAtTau_sum hsum hfloor Φ (batch n) (tauHat nA ω) (Θh n ω) t (ω t).1.1.1.1)
    (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹)
  rw [CP4NoFlip.noFlip_rate (by positivity)] at hN
  have hx := vtRowLaw_map_x Pt (errSlot X (Fin nA → ℝ)) armLaw PZ
  have htail : ∀ k : Fin nA,
      (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw PZ).real
        {ω | ∃ t, (thirdMomentCutoff n) < |(ω t).1.1.1.2 k|} ≤ n * (M3 / (thirdMomentCutoff n) ^ 3) := by
    intro k
    have mg : Measurable (fun z : X × (Fin nA → ℝ) => |z.2 k| ^ 3) :=
      ((measurable_pi_apply k).comp measurable_snd).abs.pow_const 3
    have mh : Measurable
        (fun r : VTRow (X × (Fin nA → ℝ)) ℝ Ω_Z => r.1.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_fst)
    have hi := hPt3 k
    have hm := hPtM3 k
    rw [← hx] at hi hm
    rw [integral_map mh.aemeasurable mg.aestronglyMeasurable] at hm
    have hi' : Integrable (fun r : VTRow (X × (Fin nA → ℝ)) ℝ Ω_Z => |r.1.1.1.2 k| ^ 3)
        (vtRowLaw Pt (errSlot X (Fin nA → ℝ)) armLaw PZ) :=
      (integrable_map_measure mg.aestronglyMeasurable mh.aemeasurable).mp hi
    have hm' : ∫ r : VTRow (X × (Fin nA → ℝ)) ℝ Ω_Z, |r.1.1.1.2 k| ^ 3
        ∂(vtRowLaw Pt (errSlot X (Fin nA → ℝ)) armLaw PZ) ≤ M3 := hm
    have key := pi_tail_le n (vtRowLaw Pt (errSlot X (Fin nA → ℝ)) armLaw PZ)
      (fun r => r.1.1.1.2 k) ((measurable_pi_apply k).comp (measurable_snd.comp mh)) (thirdMomentCutoff_pos n) hi' hm'
    unfold vtTableLaw
    exact key
  refine (measureReal_le_of_three (hnD hn) (hN.trans hf) ((htail k).trans ht) ?_).trans
    (by linarith)
  intro ω hD hnf he hw
  apply hw
  refine close_scores_of_near P hK_sm hK_bd hn hε hε1 (hη n) hlast hZ hZb σ θ μ_fn hμ_bd k _
    (fun t x i => hε.le.trans (policyAtTau_lo hsum hfloor Φ (batch n) (tauHat nA ω)
      (Θh n ω) t x i))
    (policyAtTau_sum hsum hfloor Φ (batch n) (tauHat nA ω) (Θh n ω)) ω (not_not.mp hD)
    (not_not.mp hnf) ?_ hrate
  intro t
  have hle : |(ω t).1.1.1.2 k| ≤ thirdMomentCutoff n := le_of_not_gt fun h => he ⟨t, h⟩
  linarith [abs_nonneg ((ω t).1.1.1.2 k)]

end
end Guard

/-! ## Spanning-tree moment bound (CPSpanningTree, composed in CPTreeComposed) -/

section Tree
open MeasureTheory ProbabilityTheory Filter Set Finset ComplexConjugate
open scoped BigOperators Topology ENNReal NNReal InnerProductSpace

-- ---- \ref{lem:2q-tree} ----
-- > \begin{lemma}[Moments on a fixed virtual table]
-- > \label{lem:2q-tree}
-- > For either phase law, fix a deterministic table parameter $\boldsymbol\Theta$ and an integer $q\ge1$.
-- > Assume $\norm{\mu_k-\theta_k}_\infty\le B_\mu$ and use errors centered given $X_t$, with conditional second moments bounded by $\bar\sigma^2$ and $\abs{\tilde\varepsilon_t(k)}\le2\sqrt n$.
-- > If $L(\eta)\le n$ and $2\le j\le\ceil{\log_2 n}+1$, the following bounds hold with $C_q=C_*q$ for a constant depending only on $\epsilon,B_\mu,\bar\sigma,M_K,D$.
-- > \begin{enumerate}
-- > \item For $p = \infty$ (\textrm{CP4}),
-- > \[
-- > \bigl(\E\abs{F_j(\boldsymbol{\Theta})}^{2q}\bigr)^{1/(2q)}
-- > \le (C_q j)^j\,n^{-j/2}\,L(\eta)^{(j-1)/2}. \]
-- class: full. The table uses uniform arm draws and the specified sphere column.
-- The bound holds for every j ≥ 2 and every centered error within the stated envelope.
open CP4Instance in
theorem lem_2q_tree_cp4 {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure X} [IsProbabilityMeasure P] {Kf : X → H} {κ ε : ℝ}
    (hK_sm : StronglyMeasurable Kf) (hK_bd : ∀ x, ‖Kf x‖ ≤ κ)
    (e : H) (he : (e = 0 ∧ ∀ f : H, (∫ x, ⟪Kf x, f⟫_ℝ ∂P) = 0) ∨ (∀ x, ⟪Kf x, e⟫_ℝ = 1))
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (K_err : Kernel X ℝ) [IsMarkovKernel K_err]
    {n q nK : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (g : Fin n → X → Fin nK → ℝ) (hg_m : ∀ t j, Measurable fun x => g t x j)
    (hg_lo : ∀ t x j, ε ≤ g t x j) (hg_sum : ∀ t x, ∑ j, g t x j = 1)
    (k : Fin nK) (a : Fin 4)
    {η σ_bar M_μ : ℝ} (hη : 0 < η)
    (hLn : leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) hη ≤ (n : ℝ))
    (err : X → ℝ → ℝ) (merr : Measurable (fun z : X × ℝ => err z.1 z.2))
    (herr : ∀ x y, |err x y| ≤ 2 * Real.sqrt (n : ℝ))
    (hmean : ∀ x, ∫ y, err x y ∂K_err x = 0)
    (hσ0 : 0 ≤ σ_bar)
    (hvar : ∀ x, ∫ y, err x y ^ 2 ∂K_err x ≤ σ_bar ^ 2)
    (μ_fn : X → ℝ) (hμ_m : Measurable μ_fn) (hM0 : 0 ≤ M_μ) (hμ_bd : ∀ x, |μ_fn x| ≤ M_μ)
    (j : ℕ) (hj : 2 ≤ j) :
    let hμ_mem : MemLp μ_fn 2 P := MemLp.of_bound hμ_m.aestronglyMeasurable M_μ
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hμ_bd x)
    let L := leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) hη
    let D : ℝ := 1 + κ * ‖e‖
    let C_ε : ℝ := 2 * D ^ 2 / ε
    let C_star : ℝ := 256 * (1 + 2) * C_ε * ε⁻¹ ^ 4 * (1 + M_μ) ^ 2 * (1 + σ_bar ^ 2)
    0 < C_star ∧
    (∫ ω,
      ‖vtFj P hK_sm hK_bd (π_step := fun t x => g t x k) (fun t => hg_m t k)
          (fun t x => hg_lo t x k) (policy_le_one hε.le hg_lo hg_sum k) hn hε hη
          (intervalArm g k) err (ComplexPhase.phaseCol a) μ_fn hμ_mem j ω‖ ^
        (2 * q) ∂vtTableLaw n P K_err armLaw ComplexPhase.unifS3) ^ (1 / (2 * (q : ℝ))) ≤
      ((C_star * (q : ℝ)) * (j : ℝ)) ^ j *
        (n : ℝ) ^ (-((j : ℝ) / 2)) * L ^ (((j : ℝ) - 1) / 2) := by
  intro hμ_mem
  have hg_nn : ∀ t x j, 0 ≤ g t x j := fun t x j => hε.le.trans (hg_lo t x j)
  obtain ⟨hZ_m, hZ_bd, hZ_mean, hZ_higher⟩ := phaseCol_hyps a
  exact lem_2q_tree_cp4_explicit hK_sm hK_bd e he hε hε1 K_err armLaw ComplexPhase.unifS3
    hn hq (fun t => hg_m t k) (fun t x => hg_lo t x k) (policy_le_one hε.le hg_lo hg_sum k) hη
    hLn (intervalArm g k) (measurable_intervalArm hg_m k) (intervalArm_bounds g k)
    (integral_intervalArm hg_nn hg_sum k) err merr
    (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ)) (by linarith [Real.sqrt_nonneg (n : ℝ)])
    herr hmean hσ0 hvar
    (ComplexPhase.phaseCol a) hZ_m (by norm_num) hZ_bd hZ_mean hZ_higher
    μ_fn hμ_m hM0 hμ_bd hμ_mem j hj

-- ---- \ref{lem:2q-tree} ----
-- > \item For $p = 2$ (\textrm{CP1}, $Z_i = 1 + \ii\xi_i$),
-- > \[
-- > \bigl(\E\abs{\operatorname{Re} F_2(\boldsymbol{\Theta})}^{2q}\bigr)^{1/(2q)}
-- > \le C_* q^2 \sqrt{L(\eta)}/n,
-- > \]
-- > and for $j \ge 3$,
-- > \[
-- > \bigl(\E\abs{F_j(\boldsymbol{\Theta})}^{2q}\bigr)^{1/(2q)}
-- > \le (C_q j)^j\,n^{-j/2}\,L(\eta)^{(j-1)/2}\max_{0 \le r \le 2qj/3}\left(\frac{L(\eta)^2}{n}\right)^{r/(4q)}. \]
-- class: full. A fair sign supplies the single column. One constant covers the
-- real second-order term and all higher orders under the same error assumptions.
open CP1Instance in
theorem lem_2q_tree_cp1 {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure X} [IsProbabilityMeasure P] {Kf : X → H} {κ ε : ℝ}
    (hK_sm : StronglyMeasurable Kf) (hK_bd : ∀ x, ‖Kf x‖ ≤ κ)
    (e : H) (he : (e = 0 ∧ ∀ f : H, (∫ x, ⟪Kf x, f⟫_ℝ ∂P) = 0) ∨ (∀ x, ⟪Kf x, e⟫_ℝ = 1))
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (K_err : Kernel X ℝ) [IsMarkovKernel K_err]
    {n q nK : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (g : Fin n → X → Fin nK → ℝ) (hg_m : ∀ t j, Measurable fun x => g t x j)
    (hg_lo : ∀ t x j, ε ≤ g t x j) (hg_sum : ∀ t x, ∑ j, g t x j = 1)
    (k : Fin nK)
    {η σ_bar M_μ : ℝ} (hη : 0 < η)
    (hLn : leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) hη ≤ (n : ℝ))
    (err : X → ℝ → ℝ) (merr : Measurable (fun z : X × ℝ => err z.1 z.2))
    (herr : ∀ x y, |err x y| ≤ 2 * Real.sqrt (n : ℝ))
    (hmean : ∀ x, ∫ y, err x y ∂K_err x = 0)
    (hσ0 : 0 ≤ σ_bar)
    (hvar : ∀ x, ∫ y, err x y ^ 2 ∂K_err x ≤ σ_bar ^ 2)
    (μ_fn : X → ℝ) (hμ_m : Measurable μ_fn) (hM0 : 0 ≤ M_μ) (hμ_bd : ∀ x, |μ_fn x| ≤ M_μ) :
    let hμ_mem : MemLp μ_fn 2 P := MemLp.of_bound hμ_m.aestronglyMeasurable M_μ
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hμ_bd x)
    let L := leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) hη
    let D : ℝ := 1 + κ * ‖e‖
    let C_ε : ℝ := 2 * D ^ 2 / ε
    let c_A : ℝ := 2 * ε⁻¹ ^ 2 * Real.sqrt C_ε
    let c_W : ℝ := (5 + (2 + 2 * Real.sqrt C_ε) * M_μ) * Real.sqrt C_ε + 4 * ε⁻¹ ^ 2 * M_μ
    let C_F2 : ℝ := 128 * c_A * c_W * Real.sqrt (1 + σ_bar ^ 2)
    let C_star : ℝ := 768 * C_ε * ε⁻¹ ^ 4 * (1 + M_μ) ^ 2 * (1 + σ_bar ^ 2)
    let C_common : ℝ := max C_F2 C_star
    0 < C_common ∧
    (∫ ω,
      |(vtFj P hK_sm hK_bd (π_step := fun t x => g t x k) (fun t => hg_m t k)
          (fun t x => hg_lo t x k) (CP4Instance.policy_le_one hε.le hg_lo hg_sum k) hn hε hη
          (CP4Instance.intervalArm g k) err radPhase μ_fn hμ_mem 2 ω).re| ^
        (2 * q) ∂vtTableLaw n P K_err CP4Instance.armLaw radLaw) ^ (1 / (2 * (q : ℝ))) ≤
      (C_common * (q : ℝ) ^ 2) * Real.sqrt L / (n : ℝ) ∧
    ∀ (j : ℕ), 3 ≤ j →
      (∫ ω,
        ‖vtFj P hK_sm hK_bd (π_step := fun t x => g t x k) (fun t => hg_m t k)
            (fun t x => hg_lo t x k) (CP4Instance.policy_le_one hε.le hg_lo hg_sum k) hn hε hη
            (CP4Instance.intervalArm g k) err radPhase μ_fn hμ_mem j ω‖ ^
          (2 * q) ∂vtTableLaw n P K_err CP4Instance.armLaw radLaw) ^ (1 / (2 * (q : ℝ))) ≤
      ((C_common * (q : ℝ)) * (j : ℝ)) ^ j *
        (n : ℝ) ^ (-((j : ℝ) / 2)) * L ^ (((j : ℝ) - 1) / 2) *
        Finset.sup' (Finset.range ((2 * q * j) / 3 + 1)) Finset.nonempty_range_add_one
          (fun r => (L ^ 2 / (n : ℝ)) ^ ((r : ℝ) / (4 * (q : ℝ)))) := by
  intro hμ_mem
  have hg_nn : ∀ t x j, 0 ≤ g t x j := fun t x j => hε.le.trans (hg_lo t x j)
  exact lem_2q_tree_cp1_explicit hK_sm hK_bd e he hε hε1 K_err CP4Instance.armLaw radLaw
    hn hq (fun t => hg_m t k) (fun t x => hg_lo t x k)
    (CP4Instance.policy_le_one hε.le hg_lo hg_sum k) hη hLn
    (CP4Instance.intervalArm g k) (CP4Instance.measurable_intervalArm hg_m k)
    (CP4Instance.intervalArm_bounds g k) (CP4Instance.integral_intervalArm hg_nn hg_sum k)
    err merr
    (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ)) (by linarith [Real.sqrt_nonneg (n : ℝ)])
    herr hmean hσ0 hvar
    radPhase radSign (measurable_of_countable _) (fun _ => rfl) radSign_sq integral_radSign
    μ_fn hμ_m hM0 hμ_bd hμ_mem

end Tree

/-! ## Logged CP4-AR and propensity-free CP4-Balance (CPObsHistory, CPObsHistoryAR) -/

section SuperDonsker
open MeasureTheory ProbabilityTheory Finset Filter ComplexBilinearNeumann
open scoped BigOperators InnerProductSpace Topology
open CP4Instance CP4Adaptive CP4Bridge CP4NoFlip CP4GuardUnion CP4Trunc CP4TruncReal CP4Full
  CP4NoiseW CP4ResidGrid CP4ResidGridG CP4ResidReturn CP4NoiseGrid CP4NoiseRate2 CP4Rate CP4Part2Full CP4Eta
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- ---- \ref{thm:super-donsker} (a) CP4-AR proved to the ground; (b) CP1-AR not formalized ----
-- > \begin{theorem}[Coupled-phase estimation with logged propensities]
-- > \label{thm:super-donsker}
-- > Suppose \Cref{assump:batched-policy} holds.
-- > For every arm $k$, suppose $\mu_k-\theta_k\in[\hh]^{\kappa_\mu}$ for some common $\kappa_\mu\in(0,1]$,
-- > $\norm{\mu_k-\theta_k}_\infty\le B_\mu$ and $\sup_x\E[\abs{\varepsilon_t(k)}^3\mid X_t=x]\le M<\infty$.
-- > Fix $\delta>0$ and $0\le\zeta<\delta/8$.
-- > Let the deterministic penalties $\eta_n\to0$ and batch counts $T_n\le C_T n^\zeta$ satisfy $\eta_n^{\kappa_\mu}T_n\log n\to0$.
-- > \begin{enumerate}
-- > \item[(a)] For \textrm{CP4-AR}, if $\delta<1$ and $L(\eta_n)\le C_1 n^{1-\delta}$, then $\Pr(\bigcap_{k,a}\widehat{\mathcal E}_{k,a})\to1$ and for every arm $k$,
-- > \begin{equation}
-- > \label{eq:cp-ar-expansion}
-- > \hat{\theta}_k^{\mathrm{CP-AR}} - \theta_k
-- > = \frac{1}{n}\sum_{t=1}^n \Bigl[\mu_k(X_t) - \theta_k + I_{t,k}\gamma_{n,k}(X_t)\varepsilon_t(k)\Bigr]
-- >   + o_p(n^{-1/2}).
-- > \end{equation}
-- class: full for (a). The eigenbasis expresses membership in the printed range
-- space. The row law retains all potential errors, and hobs uses only observed history.
-- The conclusion is joint over arms and controls the guards and the scaled error.
open Classical in
theorem thm_super_donsker_part1a_cp4 {ιφ : Type*}
    (P : Measure X) [IsProbabilityMeasure P]
    {Kf : X → H} {κ ε : ℝ}
    (hK_sm : StronglyMeasurable Kf) (hK_bd : ∀ x, ‖Kf x‖ ≤ κ)
    (htot : ∀ f : H, (∀ x, ⟪f, Kf x⟫_ℝ = 0) → f = 0) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (e : H) (he : (e = 0 ∧ ∀ f : H, (∫ x, ⟪Kf x, f⟫_ℝ ∂P) = 0) ∨ (∀ x, ⟪Kf x, e⟫_ℝ = 1))
    {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) {C₁' δL : ℝ} (hδL : 0 < δL) (hδL1 : δL < 1)
    (hLev : ∀ n, 1 ≤ n →
      leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) (hη n) ≤
        C₁' * (n : ℝ) ^ (1 - δL))
    {nA d : ℕ} {ψ : (Fin nA → ℝ) → Fin nA → ℝ} {Lψ : NNReal} (hψ : LipschitzWith Lψ ψ)
    (hsum : ∀ v, ∑ j, ψ v j = 1) (hfloor : ∀ v j, ε ≤ ψ v j)
    {Φ : X → Fin d → ℝ} (mΦ : Measurable Φ) {BΦ : ℝ} (hB : 0 ≤ BΦ)
    (hΦ : ∀ x j, |Φ x j| ≤ BΦ) {CΘ ν : ℝ} (hC : 0 ≤ CΘ) (hν : 0 ≤ ν)
    (T : ℕ → ℕ) (batch : ∀ n, Fin n → Fin (T n)) {CT ζ : ℝ} (hCT : 0 ≤ CT) (hζ0 : 0 ≤ ζ)
    (hT : ∀ n, 1 ≤ n → (T n : ℝ) ≤ CT * (n : ℝ) ^ ζ)
    (φ : HilbertBasis ιφ ℝ (Lp ℝ 2 P)) (l : ιφ → ℝ) (hl : ∀ i, 0 ≤ l i)
    (heig : ∀ i, rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)
      ((rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)).adjoint (φ i)) =
      l i • φ i)
    {M_μ κμ : ℝ} (μ_fn : Fin nA → X → ℝ) (hμ_m : ∀ k, Measurable (μ_fn k)) (hM0 : 0 ≤ M_μ)
    (hμ_bd : ∀ k x, |μ_fn k x| ≤ M_μ) (hμ_mem : ∀ k, MemLp (μ_fn k) 2 P)
    (hκμ0 : 0 ≤ κμ) (hκμ1 : κμ ≤ 1)
    (hμ_int : ∀ k, MemInterpSpace φ l κμ ((hμ_mem k).toLp (μ_fn k)))
    (Pt : Measure (X × (Fin nA → ℝ))) [IsProbabilityMeasure Pt] (hP : Pt.map Prod.fst = P)
    (Kerr : Fin nA → Kernel X ℝ) [∀ k, IsMarkovKernel (Kerr k)]
    (hk : ∀ k, Pt.map (fun z : X × (Fin nA → ℝ) => (z.1, z.2 k)) = P ⊗ₘ Kerr k)
    {M3 : ℝ} (hM3_0 : 0 ≤ M3)
    (h3 : ∀ k x, Integrable (fun y : ℝ => |y| ^ 3) (Kerr k x))
    (hmean : ∀ k x, ∫ y, y ∂Kerr k x = 0) (hM3 : ∀ k x, ∫ y, |y| ^ 3 ∂Kerr k x ≤ M3)
    (θ : Fin nA → ℝ)
    (hζδ : ζ < δL / 8)
    (hbias : Tendsto (fun n : ℕ => η n ^ κμ * (T n : ℝ) * Real.log n) atTop (𝓝 0))
    (Θh : ∀ n, VTTable n (X × (Fin nA → ℝ)) ℝ (Fin 4 → ℝ) → (Fin (T n) × Fin nA × Fin d → ℝ))
    (hbatch : ∀ n, Monotone (batch n))
    (hobs : ∀ n (b : Fin (T n)), obsMeasurable ψ Φ (batch n) θ μ_fn (Θh n) b)
    (hΘ : Tendsto (fun n => (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw
      ComplexPhase.unifS3).real {ω | Θh n ω ∉
        {Θ : Fin (T n) × Fin nA × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν}}) atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 ≤ n →
      (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw ComplexPhase.unifS3).real
        {ω | ¬ (∀ (k : Fin nA) (Aω : Fin n → Fin nA),
          (∀ j, ind Aω k j =
            (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k j (ω j).1.1.1.1 (ω j).1.2 : ℂ)) →
          ∀ Y : Fin n → ℝ, (∀ j, Aω j = k → Y j = θ k + μ_fn k (ω j).1.1.1.1 + (ω j).1.1.1.2 k) →
            (∀ c, cpGuard Kf (η n) (1 / 100) (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k) (projT ω)
              Aω k c) ∧
            Real.sqrt n * |thetaAR (kerKf Kf) (fun j => (ω j).1.1.1.1) Aω k (η n)
                (vtInvProp n (fun t x => policyAtTau ψ Φ (batch n) (tauHat nA ω) (Θh n ω) t x k))
                (cpGuard Kf (η n) (1 / 100) (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k)
                  (projT ω) Aω k)
                (fun j c => ComplexPhase.phaseCol c (ω j).2) Y - θ k -
              (n : ℝ)⁻¹ * ∑ t, (μ_fn k (ω t).1.1.1.1 +
                realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k t (ω t).1.1.1.1 (ω t).1.2 *
                  vtInvProp n (fun t x => policyAtTau ψ Φ (batch n) (tauHat nA ω) (Θh n ω) t x k)
                    (ω t).1.1.1.1 *
                  (ω t).1.1.1.2 k)| ≤ s)} ≤ δ := by
  have hPtot := parameters_of_batches nA d hT
  obtain ⟨hint, hPt3, hPtM3, hsq, hvar, _⟩ :=
    third_moment_consequences P Pt Kerr hk hM3_0 h3 hM3
  exact part1a_adaptive_obs P hK_sm hK_bd htot hε hε1 hκ e he hη hδL hδL1 hLev hψ hsum
    hfloor mΦ hB hΦ hC hν T batch (by positivity) hζ0 hPtot φ l hl heig μ_fn hμ_m hM0 hμ_bd
    hμ_mem hκμ0 hκμ1 hμ_int Pt hP Kerr hk hM3_0 hint h3 hmean hM3 hPt3 hPtM3
    (Real.sqrt_nonneg _) hsq hvar θ hζδ hbias Θh hbatch hobs hΘ hs hδ

-- ---- \ref{thm:cp-balance} ----
-- > \begin{theorem}[Propensity-free coupled-phase balancing]
-- > \label{thm:cp-balance}
-- > Suppose the policy, regressions and errors satisfy the assumptions of \Cref{thm:super-donsker}.
-- > Let $L(\eta)\le C_L\eta^{-\alpha}$ for $0<\eta\le1$ and some $0<\alpha<1$.
-- > For some $\kappa_\gamma\in(0,1]$ with $\kappa_\mu+\kappa_\gamma>\alpha$, suppose the function
-- > \[
-- >  x\longmapsto\left\{\sum_{b=1}^{T_n}\frac{\abs{B_b}}n\psi_k(\Theta_{b-1}\Phi(x))\right\}^{-1}
-- > \]
-- > has $[\hh]^{\kappa_\gamma}$ norm at most $C_\gamma$ for every $n$, arm $k$ and tuple with $\max_b\norm{\Theta_{b-1}}_{\mathrm F}\le C_\Theta n^{\nu_\Theta}$.
-- > Let $\eta_n\asymp n^{-a}$ be deterministic and $T_n\le C_T n^\zeta$, where
-- > \[
-- >  \frac{1}{\kappa_\mu+\kappa_\gamma}<a<\frac1\alpha,\qquad
-- >  a(\alpha-\kappa_\gamma)<\frac13,\qquad
-- >  0\le\zeta<\min\left\{\frac{1-a\alpha}{8},a\kappa_\mu\right\}.
-- > \]
-- > Then~\eqref{eq:cp-ar-expansion} holds with $\hat\theta_k^{\mathrm{CP-Bal}}$ in place of $\hat\theta_k^{\mathrm{CP-AR}}$ under \textrm{CP4}.
-- > \end{theorem}
-- class: full. This is the strict interpolation result, in the main reader as well
-- as CPStrictReader. The proof chooses the initialization cutoff internally.
open Classical in
theorem thm_super_donsker_part2_interp {a c₁ c₂ : ℝ} {η : ℕ → ℝ} (hc₁ : 0 < c₁)
    (hηev : ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ (-a) ≤ η n ∧ η n ≤ c₂ * (n : ℝ) ^ (-a)) {ιφ : Type*}
    (P : Measure X) [IsProbabilityMeasure P]
    {Kf : X → H} {κ ε : ℝ}
    (hK_sm : StronglyMeasurable Kf) (hK_bd : ∀ x, ‖Kf x‖ ≤ κ)
    (htot : ∀ f : H, (∀ x, ⟪f, Kf x⟫_ℝ = 0) → f = 0) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (e : H) (he : (e = 0 ∧ ∀ f : H, (∫ x, ⟪Kf x, f⟫_ℝ ∂P) = 0) ∨ (∀ x, ⟪Kf x, e⟫_ℝ = 1))
    {C_L α : ℝ} (hCL : 0 < C_L) (hα : 0 ≤ α)
    (hlev : ∀ (v : ℝ) (hv : 0 < v), v ≤ 1 →
      leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) hv ≤ C_L * v ^ (-α))
    {nA d : ℕ} {ψ : (Fin nA → ℝ) → Fin nA → ℝ} {Lψ : NNReal} (hψ : LipschitzWith Lψ ψ)
    (hsum : ∀ v, ∑ j, ψ v j = 1) (hfloor : ∀ v j, ε ≤ ψ v j)
    {Φ : X → Fin d → ℝ} (mΦ : Measurable Φ) {BΦ : ℝ} (hB : 0 ≤ BΦ)
    (hΦ : ∀ x j, |Φ x j| ≤ BΦ) {CΘ ν : ℝ} (hC : 0 ≤ CΘ) (hν : 0 ≤ ν)
    (T : ℕ → ℕ) (batch : ∀ n, Fin n → Fin (T n)) {CT ζ : ℝ} (hCT : 0 ≤ CT) (hζ0 : 0 ≤ ζ)
    (hT : ∀ n, 1 ≤ n → (T n : ℝ) ≤ CT * (n : ℝ) ^ ζ)
    (φ : HilbertBasis ιφ ℝ (Lp ℝ 2 P)) (l : ιφ → ℝ) (hl : ∀ i, 0 ≤ l i)
    (heig : ∀ i, rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)
      ((rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)).adjoint (φ i)) =
      l i • φ i)
    {κγ : ℝ} (hκγ0 : 0 < κγ) (hκγ1 : κγ ≤ 1) {I : ℝ} (hI : 0 < I)
    (hγ_int : ∀ (k : Fin nA) (n : ℕ),
      ∀ Θ ∈ {Θ : Fin (T n) × Fin nA × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν},
      MemInterpSpace φ l κγ ((memLp_retroWeight P hε hsum hfloor hψ mΦ (batch n) Θ k).toLp
        (retroWeight ψ Φ (batch n) Θ k)) ∧
      interpNorm φ l κγ ((memLp_retroWeight P hε hsum hfloor hψ mΦ (batch n) Θ k).toLp
        (retroWeight ψ Φ (batch n) Θ k)) ≤ I)
    {M_μ κμ : ℝ} (μ_fn : Fin nA → X → ℝ) (hμ_m : ∀ k, Measurable (μ_fn k)) (hM0 : 0 ≤ M_μ)
    (hμ_bd : ∀ k x, |μ_fn k x| ≤ M_μ) (hμ_mem : ∀ k, MemLp (μ_fn k) 2 P)
    (hκμ0 : 0 ≤ κμ) (hκμ1 : κμ ≤ 1)
    (hμ_int : ∀ k, MemInterpSpace φ l κμ ((hμ_mem k).toLp (μ_fn k)))
    (Pt : Measure (X × (Fin nA → ℝ))) [IsProbabilityMeasure Pt] (hP : Pt.map Prod.fst = P)
    (Kerr : Fin nA → Kernel X ℝ) [∀ k, IsMarkovKernel (Kerr k)]
    (hk : ∀ k, Pt.map (fun z : X × (Fin nA → ℝ) => (z.1, z.2 k)) = P ⊗ₘ Kerr k)
    {M3 : ℝ} (hM3_0 : 0 ≤ M3)
    (h3 : ∀ k x, Integrable (fun y : ℝ => |y| ^ 3) (Kerr k x))
    (hmean : ∀ k x, ∫ y, y ∂Kerr k x = 0) (hM3 : ∀ k x, ∫ y, |y| ^ 3 ∂Kerr k x ≤ M3)
    (θ : Fin nA → ℝ)
    (ha : 1 / (κμ + κγ) < a) (hd : a * (α - κγ) < 1 / 3)
    (hζ : ζ < min ((1 - a * α) / 8) (a * κμ))
    (Θh : ∀ n, VTTable n (X × (Fin nA → ℝ)) ℝ (Fin 4 → ℝ) → (Fin (T n) × Fin nA × Fin d → ℝ))
    (hbatch : ∀ n, Monotone (batch n))
    (hobs : ∀ n (b : Fin (T n)), obsMeasurable ψ Φ (batch n) θ μ_fn (Θh n) b)
    (hΘ : Tendsto (fun n => (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw
      ComplexPhase.unifS3).real {ω | Θh n ω ∉
        {Θ : Fin (T n) × Fin nA × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν}}) atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 ≤ n →
      (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw ComplexPhase.unifS3).real
        {ω | ¬ (∀ (k : Fin nA) (Aω : Fin n → Fin nA),
          (∀ j, ind Aω k j =
            (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k j (ω j).1.1.1.1 (ω j).1.2 : ℂ)) →
          ∀ Y : Fin n → ℝ, (∀ j, Aω j = k → Y j = θ k + μ_fn k (ω j).1.1.1.1 + (ω j).1.1.1.2 k) →
            (∀ c, cpGuard Kf (η n) (1 / 100) (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k)
              (projT ω) Aω k c) ∧
            Real.sqrt n * |thetaBal (kerKf Kf) (fun j => (ω j).1.1.1.1) Aω k (η n)
                (cpGuard Kf (η n) (1 / 100) (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k)
                  (projT ω) Aω k)
                (fun j c => ComplexPhase.phaseCol c (ω j).2) Y - θ k -
              (n : ℝ)⁻¹ * ∑ t, (μ_fn k (ω t).1.1.1.1 +
                realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k t (ω t).1.1.1.1 (ω t).1.2 *
                  vtInvProp n (fun t x => policyAtTau ψ Φ (batch n) (tauHat nA ω) (Θh n ω) t x k)
                    (ω t).1.1.1.1 *
                  (ω t).1.1.1.2 k)| ≤ s)} ≤ δ := by
  exact thm_super_donsker_part2_interp_strict hc₁ hηev P hK_sm hK_bd htot hε hε1 hκ e he
    hCL hα hlev hψ hsum hfloor mΦ hB hΦ hC hν T batch hCT hζ0 hT φ l hl heig hκγ0 hκγ1 hI
    hγ_int μ_fn hμ_m hM0 hμ_bd hμ_mem hκμ0 hκμ1 hμ_int Pt hP Kerr hk hM3_0 h3 hmean hM3 θ
    ha hd hζ Θh hbatch hobs hΘ hs hδ

-- ---- \ref{thm:cp-balance} ----
-- > \begin{theorem}[Propensity-free coupled-phase balancing]
-- > \label{thm:cp-balance}
-- > Suppose the policy, regressions and errors satisfy the assumptions of \Cref{thm:super-donsker}.
-- > Let $L(\eta)\le C_L\eta^{-\alpha}$ for $0<\eta\le1$ and some $0<\alpha<1$.
-- > For some $\kappa_\gamma\in(0,1]$ with $\kappa_\mu+\kappa_\gamma>\alpha$, suppose the function
-- > \[
-- >  x\longmapsto\left\{\sum_{b=1}^{T_n}\frac{\abs{B_b}}n\psi_k(\Theta_{b-1}\Phi(x))\right\}^{-1}
-- > \]
-- > has $[\hh]^{\kappa_\gamma}$ norm at most $C_\gamma$ for every $n$, arm $k$ and tuple with $\max_b\norm{\Theta_{b-1}}_{\mathrm F}\le C_\Theta n^{\nu_\Theta}$.
-- > Let $\eta_n\asymp n^{-a}$ be deterministic and $T_n\le C_T n^\zeta$, where
-- > \[
-- >  \frac{1}{\kappa_\mu+\kappa_\gamma}<a<\frac1\alpha,\qquad
-- >  a(\alpha-\kappa_\gamma)<\frac13,\qquad
-- >  0\le\zeta<\min\left\{\frac{1-a\alpha}{8},a\kappa_\mu\right\}.
-- > \]
-- > Then~\eqref{eq:cp-ar-expansion} holds with $\hat\theta_k^{\mathrm{CP-Bal}}$ in place of $\hat\theta_k^{\mathrm{CP-AR}}$ under \textrm{CP4}.
-- > \end{theorem}
-- class: full via the weaker approximation condition. The bound follows from
-- the printed interpolation assumption by approxRate_of_interp in CPApproxRate.
open Classical in
theorem thm_super_donsker_part2_approx {a c₁ c₂ : ℝ} {η : ℕ → ℝ} (hc₁ : 0 < c₁)
    (hηev : ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ (-a) ≤ η n ∧ η n ≤ c₂ * (n : ℝ) ^ (-a)) {ιφ : Type*}
    (P : Measure X) [IsProbabilityMeasure P]
    {Kf : X → H} {κ ε : ℝ}
    (hK_sm : StronglyMeasurable Kf) (hK_bd : ∀ x, ‖Kf x‖ ≤ κ)
    (htot : ∀ f : H, (∀ x, ⟪f, Kf x⟫_ℝ = 0) → f = 0) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (e : H) (he : (e = 0 ∧ ∀ f : H, (∫ x, ⟪Kf x, f⟫_ℝ ∂P) = 0) ∨ (∀ x, ⟪Kf x, e⟫_ℝ = 1))
    {C_L α : ℝ} (hCL : 0 < C_L) (hα : 0 ≤ α)
    (hlev : ∀ (v : ℝ) (hv : 0 < v), v ≤ 1 →
      leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) hv ≤ C_L * v ^ (-α))
    {nA d : ℕ} {ψ : (Fin nA → ℝ) → Fin nA → ℝ} {Lψ : NNReal} (hψ : LipschitzWith Lψ ψ)
    (hsum : ∀ v, ∑ j, ψ v j = 1) (hfloor : ∀ v j, ε ≤ ψ v j)
    {Φ : X → Fin d → ℝ} (mΦ : Measurable Φ) {BΦ : ℝ} (hB : 0 ≤ BΦ)
    (hΦ : ∀ x j, |Φ x j| ≤ BΦ) {CΘ ν : ℝ} (hC : 0 ≤ CΘ) (hν : 0 ≤ ν)
    (T : ℕ → ℕ) (batch : ∀ n, Fin n → Fin (T n)) {CT ζ : ℝ} (hCT : 0 ≤ CT) (hζ0 : 0 ≤ ζ)
    (hT : ∀ n, 1 ≤ n → (T n : ℝ) ≤ CT * (n : ℝ) ^ ζ)
    (φ : HilbertBasis ιφ ℝ (Lp ℝ 2 P)) (l : ιφ → ℝ) (hl : ∀ i, 0 ≤ l i)
    (heig : ∀ i, rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)
      ((rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)).adjoint (φ i)) =
      l i • φ i)
    {κγ : ℝ} (hκγ0 : 0 < κγ) {I : ℝ} (hI : 0 < I)
    (hγ_int : ∀ (k : Fin nA) (n : ℕ),
      ∀ Θ ∈ {Θ : Fin (T n) × Fin nA × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν},
      ApproxRate (feature_memLp_of_bound (P := P) hK_sm hK_bd) κγ I
        ((memLp_retroWeight P hε hsum hfloor hψ mΦ (batch n) Θ k).toLp
        (retroWeight ψ Φ (batch n) Θ k)))
    {M_μ κμ : ℝ} (μ_fn : Fin nA → X → ℝ) (hμ_m : ∀ k, Measurable (μ_fn k)) (hM0 : 0 ≤ M_μ)
    (hμ_bd : ∀ k x, |μ_fn k x| ≤ M_μ) (hμ_mem : ∀ k, MemLp (μ_fn k) 2 P)
    (hκμ0 : 0 ≤ κμ) (hκμ1 : κμ ≤ 1)
    (hμ_int : ∀ k, MemInterpSpace φ l κμ ((hμ_mem k).toLp (μ_fn k)))
    (Pt : Measure (X × (Fin nA → ℝ))) [IsProbabilityMeasure Pt] (hP : Pt.map Prod.fst = P)
    (Kerr : Fin nA → Kernel X ℝ) [∀ k, IsMarkovKernel (Kerr k)]
    (hk : ∀ k, Pt.map (fun z : X × (Fin nA → ℝ) => (z.1, z.2 k)) = P ⊗ₘ Kerr k)
    {M3 : ℝ} (hM3_0 : 0 ≤ M3)
    (h3 : ∀ k x, Integrable (fun y : ℝ => |y| ^ 3) (Kerr k x))
    (hmean : ∀ k x, ∫ y, y ∂Kerr k x = 0) (hM3 : ∀ k x, ∫ y, |y| ^ 3 ∂Kerr k x ≤ M3)
    (θ : Fin nA → ℝ)
    (ha : 1 / (κμ + κγ) < a) (hd : a * (α - κγ) < 1 / 3)
    (hζ : ζ < min ((1 - a * α) / 8) (a * κμ))
    (Θh : ∀ n, VTTable n (X × (Fin nA → ℝ)) ℝ (Fin 4 → ℝ) → (Fin (T n) × Fin nA × Fin d → ℝ))
    (hbatch : ∀ n, Monotone (batch n))
    (hobs : ∀ n (b : Fin (T n)), obsMeasurable ψ Φ (batch n) θ μ_fn (Θh n) b)
    (hΘ : Tendsto (fun n => (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw
      ComplexPhase.unifS3).real {ω | Θh n ω ∉
        {Θ : Fin (T n) × Fin nA × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν}}) atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 ≤ n →
      (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw ComplexPhase.unifS3).real
        {ω | ¬ (∀ (k : Fin nA) (Aω : Fin n → Fin nA),
          (∀ j, ind Aω k j =
            (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k j (ω j).1.1.1.1 (ω j).1.2 : ℂ)) →
          ∀ Y : Fin n → ℝ, (∀ j, Aω j = k → Y j = θ k + μ_fn k (ω j).1.1.1.1 + (ω j).1.1.1.2 k) →
            (∀ c, cpGuard Kf (η n) (1 / 100) (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k)
              (projT ω) Aω k c) ∧
            Real.sqrt n * |thetaBal (kerKf Kf) (fun j => (ω j).1.1.1.1) Aω k (η n)
                (cpGuard Kf (η n) (1 / 100) (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k)
                  (projT ω) Aω k)
                (fun j c => ComplexPhase.phaseCol c (ω j).2) Y - θ k -
              (n : ℝ)⁻¹ * ∑ t, (μ_fn k (ω t).1.1.1.1 +
                realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k t (ω t).1.1.1.1 (ω t).1.2 *
                  vtInvProp n (fun t x => policyAtTau ψ Φ (batch n) (tauHat nA ω) (Θh n ω) t x k)
                    (ω t).1.1.1.1 *
                  (ω t).1.1.1.2 k)| ≤ s)} ≤ δ := by
  have hPtot := parameters_of_batches nA d hT
  obtain ⟨hint, hPt3, hPtM3, hsq, hvar, hK1P, hKp, hKpP⟩ :=
    third_moment_consequences P Pt Kerr hk hM3_0 h3 hM3
  obtain ⟨τbar, hτn, hτ, hτbar_top⟩ := exists_init_cutoff
  obtain ⟨Iμ, hIμ, hIμ_bd⟩ := finite_arm_bound
    (fun k => interpNorm φ l κμ ((hμ_mem k).toLp (μ_fn k)))
  have hsumκ := add_pos_of_nonneg_of_pos hκμ0 hκγ0
  have ha0 := (one_div_pos.mpr hsumκ).trans ha
  have hbias : 1 < a * (κγ + κμ) := by
    rw [add_comm κγ κμ]
    exact (div_lt_iff₀ hsumκ).mp ha
  exact FixedEpoch.balance_expansion_adaptive_asymp_obs_ar_strict hc₁ hηev P hK_sm hK_bd htot
    hε hε1 hκ e he ha0.le hCL hα hlev hψ hsum hfloor mΦ hB hΦ hC hν T batch (by positivity)
    hζ0 hPtot τbar hτn zero_le_one hτ φ l hl heig hκγ0.le hI hγ_int μ_fn hμ_m hM0 hμ_bd
    hμ_mem hκμ0 hκμ1 hμ_int hIμ hIμ_bd Pt hP Kerr hk hM3_0 hint h3 hmean hM3 hPt3 hPtM3
    (Real.sqrt_nonneg _) hsq hvar hK1P hKp hKpP θ (lt_min_iff.mp hζ).1 (mul_pos ha0 hκγ0)
    hd (lt_min_iff.mp hζ).2 hbias Θh hbatch hobs hτbar_top hΘ hs hδ

end SuperDonsker

end CoupledPhaseBandits.Reader


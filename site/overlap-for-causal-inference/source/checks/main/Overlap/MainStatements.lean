import RowJoint
import DesignWeightChoice
import DesignWeightFinite
import DesignWeightPopulation
import PowerOverlapMain
import RelativeGram
import SpatialInverse
import SpatialLocalization

open MeasureTheory ProbabilityTheory Real Filter Topology InferenceToolkit
namespace Overlap.Reader
section Windows
open Bregman.FiveLink Bregman.FiveLink.Rows Bregman.H1Space

-- ---- \ref{thm:five-link-windows} (Independent rows with a fixed mixture, i.i.d. converse and population bias) ----
-- > Let $\eta=n^{-a}$, $a>0$. The pointwise column gives exactly those powers for which $(\hat\psi-\psi)/\widehat{\mathrm{se}}\Rightarrow N(0,1)$ holds for both $\psi=\tau_n\mu_w$ and $\psi=\tau\mu_w$, for every fixed $\mu_w\in H^1$ and all row laws with this mixture design satisfying the stated moment conditions. At every other power the limit fails for some such $\mu_w$ and independent, identically distributed rows. Within these windows the standard error is of order $(n\ell_\eta)^{-1/2}$. The last column gives the powers in the window for which the worst bias on $\|\mu_w^{\prime}\|_2\le1$ is negligible in standard-error units. Put $h=\sqrt{2\eta}$.
-- proved by: Overlap.Reader.independent_windows from Overlap.Windows
def windows : Prop :=
    (∀ L a, 0 < a → (PointwiseWindow L a ↔ ∀ R : Designs, r_CLTHolds R L a)) ∧
    (∀ L a, 0 < a → ¬ PointwiseWindow L a → ¬ CLTHolds L a) ∧
    (∀ L a, PointwiseWindow L a → ∀ R : Designs,
      r_SEOrder R L a ∧ (UniformWindow L a ↔ r_WorstBiasNegligible R L a)) ∧
    (∀ L, ∃ c C η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ ∀ η ∈ Set.Ioc 0 η₀,
      c * dScale L η ^ (3/2 : ℝ) ≤ popBias L η ∧ popBias L η ≤ C * dScale L η ^ (3/2 : ℝ))

-- ---- \ref{thm:five-link-windows} (Both targets and the feasible standard error from joint row laws) ----
-- > At matched $\ell_\eta$, the worst-case population regularization bias is of order $\ell_\eta^{3/2}$ for all five links. One feasible standard error for both targets is $\{\sum_i u_i^2(Y_i-\check\mu_w(X_i))^2\}^{1/2}$, with $\check\mu_w$ the treated bin means on $\lceil n^{1/6}\rceil$ equal intervals.
-- proved by: Bregman.FiveLink.Rows.joint_studentized from RowJoint
set_option linter.unusedVariables false in
def from_joint_laws : Prop :=
  ∀ (J : Joint) {L : Link} {a : ℝ} (h : PointwiseWindow L a)
    (μw : H1) {c C : ℝ} (hc : 0 < c) (hm : ∀ n i, treated c C (J.law n i))
    (conv : (n : ℕ) → (Fin n → Site) × (Fin n → ℝ) → ℝ) (hconv : ∀ n, Measurable (conv n)),
    TendstoInDistribution (fun n => tstat L (etaN a n) μw (psiSample μw) (conv n)) atTop id
        (arrayLaw J) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n => tstat L (etaN a n) μw (fun _ => psiPop μw) (conv n)) atTop id
        (arrayLaw J) (gaussianReal 0 1) ∧
    ExactOrderInProb (arrayLaw J) (fun n p => seHat L (etaN a n) μw p.1 p.2)
        (fun n => 1 / Real.sqrt (n * dN L a n)) ∧
    InferenceToolkit.VanishesInProbability (arrayLaw J) atTop (fun n p =>
      seHat L (etaN a n) μw p.1 p.2 /
        Real.sqrt (r_Vw (conditional J) p.1 (u L (etaN a n) p.1)) - 1) ∧
    (UniformWindow L a ↔ r_WorstBiasNegligible J.designs L a)

end Windows

-- ---- \ref{thm:design-weight-choice} (Product designs and row kernels, with population test conditions on all of F) ----
-- > \item For the sample target, $(\hat\psi-\tau_n \mu)/\widehat s_{\rm sam}\to_d N(0,1)$.
open ProbabilityTheory InferenceToolkit Bregman.DesignWeight in
/-- Studentized inference for sample and population targets after design-based weight selection under independent row laws. -/
theorem design_weight_choice {𝒵 𝒳 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    {R : Row 𝒵 𝒳} {F : Submodule ℝ (𝒳 → ℝ)} {ρ : Seminorm ℝ F}
    {P : (n : ℕ) → Fin n → Measure 𝒵} [∀ n i, IsProbabilityMeasure (P n i)]
    {κ : (n : ℕ) → Kernel (Fin n → 𝒵) (Fin n → ℝ)} [∀ n, IsMarkovKernel (κ n)]
    {η : (n : ℕ) → Fin n → Kernel 𝒵 ℝ} [∀ n i, IsMarkovKernel (η n i)]
    (h : Hyp R F ρ P κ η) :
    TendstoInDistribution (fun n p ↦
      (psiHat R (h.γh n p.1) h.μ (h.μhat n p) p.1 p.2 - tauN R p.1 h.μ) /
        sSam R (h.γh n p.1) h.μ (h.μσ n p) p.1 p.2) atTop id
      (fun n ↦ Measure.pi (P n) ⊗ₘ κ n) (gaussianReal 0 1) ∧
    (∀ (hp : PopHyp h) (fh : FinHyp hp),
      VanishesInProbability (fun n ↦ Measure.pi (P n)) atTop
        (fun n ω ↦ sqMean (h.γh n ω) - ∫ x, fh.g x ^ 2 ∂hp.μact) ∧
      VanishesInProbability (fun n ↦ Measure.pi (P n) ⊗ₘ κ n) atTop (fun n p ↦
        √(n : ℝ) * (psiHat R (h.γh n p.1) h.μ (h.μhat n p) p.1 p.2 - hp.τ h.μ) -
          ifSum R (P n) h.μ fh.g p.1 p.2) ∧
      TendstoInDistribution (fun n p ↦
        (psiHat R (h.γh n p.1) h.μ (h.μhat n p) p.1 p.2 - hp.τ h.μ) /
          sPop R (h.γh n p.1) h.μ (h.μσ n p) p.1 p.2) atTop id
        (fun n ↦ Measure.pi (P n) ⊗ₘ κ n) (gaussianReal 0 1)) ∧
    (∀ (hp : PopHyp h),
      (∀ M > (0 : ℝ), ∃ f : F, M * √(∫ x, (f : 𝒳 → ℝ) x ^ 2 ∂hp.μact) < |hp.τ f|) →
      (∀ M : ℝ, Tendsto (fun n ↦ (Measure.pi (P n)).real {ω | sqMean (h.γh n ω) ≤ M})
        atTop (𝓝 0)) ∧
      TendstoInDistribution (fun n p ↦
        (psiHat R (h.γh n p.1) h.μ (h.μhat n p) p.1 p.2 - hp.τ h.μ) /
          sPop R (h.γh n p.1) h.μ (h.μσ n p) p.1 p.2) atTop id
        (fun n ↦ Measure.pi (P n) ⊗ₘ κ n) (gaussianReal 0 1)) :=
  ⟨sample_target F ρ h, fun _ fh => population_finite fh, fun hp hinf => population_infinite hp hinf⟩


open Bregman.DesignWeight Bregman.PowerOverlap Bregman.Asymp
-- ---- \ref{eq:power-overlap-rates} (Conditional on P1–P7, i.i.d. cube design and a menu containing the quadratic grid) ----
-- proved by: Bregman.PowerOverlap.design_power_overlap_ae from PowerOverlapMain
set_option linter.unusedVariables false in
def quadratic_grid : Prop :=
  ∀ {d k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (S : SettingAE d k 𝒵) {γh : (n : ℕ) → (Fin n → 𝒵) → Fin n → ℝ}
    {M : (n : ℕ) → (Fin n → 𝒵) → Set (Fin n → ℝ)} (hM : IsMenu S.reg M)
    (hγ : ∀ n, Measurable (γh n)) (hsel : IsSel S.reg M γh),
    DesignConclusion S.reg γh ∧
    (S.β < k → VanishesInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ S.P₀) atTop
      (fun n ω ↦ sqMean (γh n ω) - ∫ x, (1 / S.π x) ^ 2 ∂S.muAct))

-- ---- \ref{app:design-power-overlap} (Both pivots for the same quadratic grid under P1–P7 and a common cube design) ----
-- proved by: Bregman.PowerOverlap.studentized_power_overlap_ae from PowerOverlapMain
set_option linter.unusedVariables false in
def quadratic_grid_pivots : Prop :=
  ∀ {d k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (S : SettingAE d k 𝒵)
    (κ : (n : ℕ) → Kernel (Fin n → 𝒵) (Fin n → ℝ)) [∀ n, IsMarkovKernel (κ n)]
    (η : (n : ℕ) → Fin n → Kernel 𝒵 ℝ) [∀ n i, IsMarkovKernel (η n i)]
    (hind : ∀ n ω, iIndepFun (fun i (e : Fin n → ℝ) ↦ e i) (κ n ω))
    (hmarg : ∀ n ω i, (κ n ω).map (fun e ↦ e i) = η n i (ω i))
    (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hmom : ∀ n i z, z ∈ S.R.act → MemLp id 4 (η n i z) ∧ ∫ x, x ∂η n i z = 0 ∧
      c ≤ condVar (η n i) z ∧ condVar (η n i) z ≤ C ∧ ∫ x, x ^ 4 ∂η n i z ≤ C)
    (μ : S.F) {M : (n : ℕ) → (Fin n → 𝒵) → Set (Fin n → ℝ)} (hM : IsMenu S.reg M)
    {γh : (n : ℕ) → (Fin n → 𝒵) → Fin n → ℝ} (hγ : ∀ n, Measurable (γh n))
    (hsel : IsSel S.reg M γh),
    TendstoInDistribution (fun n p ↦
      (psiHat S.R (γh n p.1) (μ : (Fin d → ℝ) → ℝ) (fun _ ↦ 0) p.1 p.2 -
        tauN S.R p.1 (μ : (Fin d → ℝ) → ℝ)) /
        sSam S.R (γh n p.1) (μ : (Fin d → ℝ) → ℝ)
          (muSig S.reg (Jn n) (μ : (Fin d → ℝ) → ℝ) p.1 p.2) p.1 p.2) atTop id
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ S.reg.P₀) ⊗ₘ κ n) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n p ↦
      (psiHat S.R (γh n p.1) (μ : (Fin d → ℝ) → ℝ) (fun _ ↦ 0) p.1 p.2 -
        tauP S.reg (μ : (Fin d → ℝ) → ℝ)) /
        sPop S.R (γh n p.1) (μ : (Fin d → ℝ) → ℝ)
          (muSig S.reg (Jn n) (μ : (Fin d → ℝ) → ℝ) p.1 p.2) p.1 p.2) atTop id
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ S.reg.P₀) ⊗ₘ κ n) (gaussianReal 0 1)


open RelativeGram TopologicalSpace
-- ---- \ref{lem:gram} (Real and complex Hilbert spaces, expectation and tail at probability 1/n) ----
-- > Let $B_i$ be independent positive operators of rank at most one on a separable Hilbert space. If $\|B_i\|\le CL$ and $\|n^{-1}\sum_i\E B_i\|\le C$, then
-- The proof uses operator Bernstein. The average expectation controls the variance.
set_option linter.unusedVariables false in
theorem curvature :
    (∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {B : Fin n → Ω → H →L[ℝ] H} {C L : ℝ}
    (hn : 0 < n) (hc : 0 < C) (hl : 0 ≤ L)
    (hi : letI : MeasurableSpace (H →L[ℝ] H) := borel _
          iIndepFun B μ)
    (hm : ∀ i, AEStronglyMeasurable (B i) μ)
    (hp : ∀ i, ∀ᵐ ω ∂μ, (B i ω).IsPositive)
    (hr : ∀ i, ∀ᵐ ω ∂μ, Module.rank ℝ (LinearMap.range (B i ω).toLinearMap) ≤ 1)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖B i ω‖ ≤ C*L)
    (ha : ‖(n:ℝ)⁻¹ • ∑ i, ∫ ω, B i ω ∂μ‖ ≤ C),
    (∫ ω, error μ B ω ∂μ) ≤ 12*C*rate n L ∧
    μ.real {ω | 8*C*rate n L < error μ B ω} ≤ 1/n) ∧
    (∀ {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {B : Fin n → Ω → E →L[ℂ] E} {C L : ℝ}
    (hn : 0 < n) (hc : 0 < C) (hl : 0 ≤ L)
    (hi : letI : MeasurableSpace (E →L[ℂ] E) := borel _
          iIndepFun B μ)
    (hm : ∀ i, AEStronglyMeasurable (B i) μ)
    (hp : ∀ i, ∀ᵐ ω ∂μ, (B i ω).IsPositive)
    (hr : ∀ i, ∀ᵐ ω ∂μ, Module.rank ℂ (LinearMap.range (B i ω).toLinearMap) ≤ 1)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖B i ω‖ ≤ C*L)
    (ha : ‖∑ i, ∫ ω, B i ω ∂μ‖ / n ≤ C),
    (∫ ω, ‖∑ i, (B i ω - ∫ w, B i w ∂μ)‖ / n ∂μ) ≤ 12*C*rate n L ∧
    μ.real {ω | 8*C*rate n L < ‖∑ i, (B i ω - ∫ w, B i w ∂μ)‖ / n} ≤ 1/n) :=
  ⟨@RelativeGram.relative_empirical_curvature, @RelativeGram.complex_relative_empirical_curvature⟩

-- ---- \ref{sec:local-link-proof} (Inverse estimate given the block recurrence and smoothing bound) ----
-- proved by: Offset.Spatial.uniform_inverse from SpatialInverse
set_option linter.unusedVariables false in
def inverse_bound : Prop :=
  ∀ {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ι → E →ₗ[ℝ] E) (a : ι → ℕ → ℝ) {B r p : ℝ} (hB : 0 ≤ B)
    (hr : 0 < r) (hr1 : r < 1) (hp : 1 ≤ p) (hp2 : p < 2)
    (pos : ∀ i k, 0 ≤ a i k) (start : ∀ i, a i 0 ≤ B)
    (step : ∀ i k, a i (k+1) ≤ B*(a i k)^p)
    (bd : ∀ i y, ‖D i y‖ ≤ B*‖y‖)
    (smooth : ∀ i (k : ℕ) x, ‖(⇑(D i))^[2^k+1] x‖ ≤ B*(r^(2^k : ℕ)*a i k)*‖x‖),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖x‖ ≤ C*‖x-D i x‖

-- ---- \ref{sec:local-link-proof} (Height from the inverse, score, fluctuation and remainder bounds) ----
-- proved by: Offset.Spatial.height from SpatialLocalization
set_option linter.unusedVariables false in
def height_bound : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] (D : E → E)
    (u score fluct residual : E) {C a b e : ℝ} (hC : 0 ≤ C)
    (inverse : ∀ v, ‖v‖ ≤ C*‖v-D v‖)
    (eqn : u-D u = score + fluct + residual)
    (first : ‖score‖ ≤ a) (second : ‖fluct‖ ≤ b*(1+‖u‖))
    (remainder : ‖residual‖ ≤ e*‖u‖) (small : C*(b+e) ≤ 1/2),
    ‖u‖ ≤ 2*C*(a+b)

-- ---- \ref{sec:local-link-proof} (Strict local minimum of a convex objective on its finite domain) ----
-- proved by: Offset.Spatial.unique_on_segments from SpatialLocalization
set_option linter.unusedVariables false in
def unique_minimum : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r)
    (strict : ∀ y, y ≠ x → ‖y-x‖ < r → L x < L y)
    (conv : ∀ y, ∀ s : ℝ, 0 < s → s ≤ 1 → L (x+s • (y-x)) ≤ (1-s)*L x+s*L y),
    ∀ y, y ≠ x → L x < L y

-- ---- \ref{sec:local-link-proof} (Final rate inequality given curvature and both Gram bounds) ----
-- proved by: Offset.Spatial.tube from SpatialLocalization
set_option linter.unusedVariables false in
def tube_bounds : Prop :=
  ∀ {D J q m s g z c L ε : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (he : 0 ≤ ε) (hj : 0 ≤ J)
    (lower : 2*c*s^2 ≤ q+2*J) (upper : m ≤ L*s^2)
    (curv : q-ε*m ≤ 2*D) (small : ε*L ≤ c)
    (weight : g ≤ L*m) (compare : D+J ≤ z*s),
    s^2 ≤ 4*z^2/c^2 ∧ D ≤ 2*z^2/c ∧ g ≤ 4*L^2*z^2/c^2

end Overlap.Reader

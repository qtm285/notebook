import SurvivalFeatureMap
import DynStatementsVisits
import Mathlib.Probability.Kernel.Basic

/-!
# The (A2) parenthetical of `\ref{thm:bellman-balancing}` (statement only, for checking)
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace SurvivalDynamics

-- ---- \ref{thm:bellman-balancing} (same inequality, matrix Bernstein criterion) ----
-- > With probability tending to $1$, $|(\hP_{\mathrm{RB}} - \P_{\mathrm{RB}})[R_s w_0\delta^2]| \le \frac{1}{2}\P_{\mathrm{RB}}[R_s w_0\delta^2] + \frac{c_\Gamma\eta_\Gamma}{4}\|\delta\|_\Gamma^2$ for all $\delta \in \Gamma$.
-- Alternative sufficient condition from the earlier manuscript. The effective-dimension proof
-- for the present A2 is indexed under spinoff3/MainStatements.lean.
-- proved by: a2Automatic from A2Final
/-- **Matrix Bernstein criterion for (A2).** `Γ` is a separable RKHS with bounded kernel: a separable
Hilbert space `𝒜` with feature map `K` (`δ(z) = ⟨δ, k_z⟩`, `‖k_z‖ ≤ κ`), `c_Γ = 1`. One record `o ∼ P`
contributes the measure `m_n(o)(dz) = ∫ R_s w_0 dν` on time–history points `z`, of mass at most
`C` (`R_s ≤ 1`, `w_0 ≤ \bar w`, `ν` a probability); `w_0` may depend on `n` (it is the curvature
weight at `\tilde γ_n`). The `n` people are independent, person `i` with law `P_{n,i}` (not
identically distributed). `\hP_{RB}` averages the `n` records and `\P_{RB} = \E \hP_{RB}`
(L4374) averages their laws. -/
def A2Automatic : Prop :=
  ∀ (𝒜 : Type) [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    [TopologicalSpace.SeparableSpace 𝒜] (Z : Type) [MeasurableSpace Z] (K : FeatureMap 𝒜 Z)
    (α : Type) [MeasurableSpace α] (P : (n : ℕ) → Fin n → Measure α),
    (∀ n i, IsProbabilityMeasure (P n i)) →
    ∀ (mR : ℕ → Kernel α Z) (C : ℝ),
    -- D: from the printed localization `\ddot χ ≤ C_χ` on `U_0` (`w_0 ≤ C_χ`, `R_s ≤ 1`, `ν(1) = 1`)
    (∀ n o, mR n o Set.univ ≤ ENNReal.ofReal C) →
    ∀ η : ℕ → ℝ, (∀ n, 0 < η n) →
    -- `$n\eta_\Gamma/\log n \to \infty$` (alternative tuning)
    Tendsto (fun n : ℕ => n * η n / Real.log n) atTop atTop →
    let Q : ℕ → 𝒜 → ℝ := fun n δ =>
      (n : ℝ)⁻¹ * ∑ i, ∫ o, ∫ z, ⟪δ, K.k z⟫_ℝ ^ 2 ∂(mR n o) ∂(P n i)
    let Qh : (n : ℕ) → (Fin n → α) → 𝒜 → ℝ := fun n ω δ =>
      (n : ℝ)⁻¹ * ∑ i, ∫ z, ⟪δ, K.k z⟫_ℝ ^ 2 ∂(mR n (ω i))
    Tendsto (fun n => (Measure.pi (P n))
      {ω | ¬ ∀ δ, |Qh n ω δ - Q n δ| ≤ 1 / 2 * Q n δ + η n / 4 * ‖δ‖ ^ 2}) atTop (𝓝 0)

end SurvivalDynamics

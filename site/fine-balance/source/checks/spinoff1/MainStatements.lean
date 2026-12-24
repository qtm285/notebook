import FineBalance.OffsetProof

open MeasureTheory Set
open scoped ENNReal NNReal
open BalancingWeights.Offset
namespace FineBalance.MainStatements
open FineBalance.Offset

local instance {Z : Type*} [MeasurableSpace Z] {n : ℕ} [NeZero n]
    (Pᵢ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Pᵢ i)] :
    IsProbabilityMeasure (averageLaw Pᵢ) :=
  averageLaw_prob Pᵢ (Nat.pos_of_ne_zero (NeZero.ne n))

-- ---- \ref{prop:ipw-shift} ----
/-- Every admissible dispersion gives exact kernel balance and IPW shift equivariance. -/
theorem exactKernelBalance {Z S Q : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} [NeZero n]
    {point dot : Z → S →ₗ[ℝ] ℝ} {ρ : Seminorm ℝ S} {π : S →ₗ[ℝ] Q} {ζ : ℝ≥0 → ℝ≥0∞}
    (w : Fin n → Z) (χ : BalancingWeights.Deterministic.SampleDispersion (Atom w))
    (d : Design point dot ρ π ζ w χ) (k : S) (hk : ρ k = 0) :
    ipw d (fun i => point (w i) k) = empiricalTarget dot w k ∧
      ∀ (y : Fin n → ℝ) (c : ℝ), ipw d (fun i => y i + c * point (w i) k) =
        ipw d y + c * empiricalTarget dot w k :=
  balance_shift d k hk

-- ---- \ref{prop:fine-balance-offset} proves constant 9/(u^4 r_0^4) rather than printed 4/(u^4 r_0^4) ----
/-- Concentration of the distance from the fitted quadratic weights to the population minimizer
under independent observations `Zᵢ ~ Pᵢ` with average law `P̄ = averageLaw Pᵢ`. -/
theorem quadraticOffsetConcentration {Z S Q : Type*} [MeasurableSpace Z] [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} [NeZero n]
    {point dot : Z → S →ₗ[ℝ] ℝ} {ρ : Seminorm ℝ S} {π : S →ₗ[ℝ] Q} {ζ : ℝ≥0 → ℝ≥0∞}
    (Pᵢ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Pᵢ i)]
    [(averageLaw Pᵢ).IsComplete] (B : PopulationProblem (averageLaw Pᵢ) point dot ρ π ζ)
    (D : ∀ w : Fin n → Z, Design point dot ρ π ζ w (squaredDispersion (Atom w)))
    (M : ℝ → (Fin n → Z) → ℝ) (V : ℝ → ℝ) (anchor : S) (r₀ u : ℝ)
    (hr : 0 < r₀) (hu : 0 < u) (hu' : u < 1) (C : OffsetConditions Pᵢ B M V anchor r₀ u) :
    (Measure.pi Pᵢ).real {w | u*r₀ ≤ |radius B D w-r₀|} ≤
      9/(u^4*r₀^4)*(V ((1-u)*r₀) + V r₀ + V ((1+u)*r₀)) :=
  tail Pᵢ B D C hr hu hu'

-- ---- \ref{prop:cost} ----
/-- The relative price of enforcing the coordinates V in the finite Gaussian experiment. -/
theorem gaussianCost {J : Type*} [Fintype J] (V : Finset J) (eigenvalue g : J → ℝ) (τ : NNReal)
    (hl : ∀ j, 0 < eigenvalue j) (ht : 0 < (τ : ℝ)) (hden : 0 < ∑ j, g j^2 * shrink (eigenvalue j) τ) :
    ∃ R₀ Rᵥ : ℝ, IsLeast (attainedRisks eigenvalue g τ ∅) R₀ ∧ IsLeast (attainedRisks eigenvalue g τ V) Rᵥ ∧
      (Rᵥ - R₀) / R₀ = (∑ j ∈ V, g j^2 * (1 - shrink (eigenvalue j) τ)) / (∑ j, g j^2 * shrink (eigenvalue j) τ) :=
  gaussian_price V eigenvalue g τ hl ht hden

end FineBalance.MainStatements

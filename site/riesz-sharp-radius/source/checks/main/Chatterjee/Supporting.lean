import Chatterjee.Results
import OffsetCostDeviation

open Set MeasureTheory ProbabilityTheory
namespace BalancingWeights.Chatterjee
open Offset

variable {Z F : Type*} [MeasurableSpace Z] {n : ℕ}
  (Pᵢ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Pᵢ i)]
local notation "Ω" => Fin n → Z
local notation "P" => averageLaw Pᵢ
local notation "𝔓" => Measure.pi Pᵢ
local notation "P̂[" w "," h "]" => empiricalMean w h

-- ---- \ref{main/lem:efron-stein} ----
-- > Let $Z_1,\ldots,Z_n$ be independent and $U=g(Z_1,\ldots,Z_n)$ square-integrable.
/-- In the i-th expectation p.1 is the full sample and p.2 is an independent
draw from the law of its i-th coordinate. Only that coordinate is replaced. -/
theorem efron_stein (U : Ω → ℝ) (hU : MemLp U 2 𝔓) :
    Var[U; 𝔓] ≤ ∑ i,
      ∫ p : Ω × Z, (max (U p.1 - U (Function.update p.1 i p.2)) 0)^2
        ∂((𝔓).prod (Pᵢ i)) :=
  PositiveReplacement.variance_le Pᵢ U hU

-- ---- \ref{main/cor:fixed-variance} ----
-- > Suppose $\E Y^2$ and $\sigma_{q,\calH}^2$ are finite.
/-- Y is the best gain over q among the candidates in H with finite gap.
Both second-moment suprema use all of H. By linearity, Δ f is the residual of f - q. -/
theorem fixed_variance (hn : 0 < n) (ν : F → Z → ℝ) (G : F → ℝ) (q : F)
    (H K : Set F) (Y : Ω → ℝ) (emp : Ω → ℝ) (pop : ℝ)
    (hY : MemLp Y 2 𝔓) (hi : Integrable emp 𝔓) :
    let Δ := fun f z => ν f z - ν q z
    let gain := fun (w : Ω) f => P[Δ f] - P̂[w, Δ f] - (G f - G q)
    let σ₂ := 𝔓[emp] + pop
    (∀ f ∈ H ∩ K, Measurable (Δ f) ∧ MemLp (Δ f) 2 P) →
    (∀ᵐ w ∂𝔓, IsLUB (gain w '' (H ∩ K)) (Y w)) →
    (∀ᵐ w ∂𝔓, IsLUB ((fun f => P̂[w, fun z => (Δ f z)^2]) '' H) (emp w)) →
    IsLUB ((fun f => P[fun z => (Δ f z)^2]) '' H) pop →
    Var[Y; 𝔓] ≤ 2 * σ₂ / n := by
  intro Δ gain σ₂ tests sup sample population
  refine anchored_fixed_variance Pᵢ hn ν (fun f => G f - G q) q
    (fun f : ↥(H ∩ K) => f.val) Y emp hY
    (fun f => (tests f.val f.property).1) (fun f => (tests f.val f.property).2) ?_ hi ?_ pop ?_
  · filter_upwards [sup] with w hw
    change IsLUB (range fun f : ↥(H ∩ K) => gain w f.val) (Y w)
    rw [show (range fun f : ↥(H ∩ K) => gain w f.val) = gain w '' (H ∩ K) by
      ext y
      exact ⟨fun ⟨f, h⟩ => ⟨f, f.property, h⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩]
    exact hw
  · exact sample.mono fun _ h f => h.1 (mem_image_of_mem _ f.property.1)
  · exact fun f => population.1 (mem_image_of_mem _ f.property.1)

-- ---- \ref{main/cor:quadratic-comparison} ----
-- > Suppose $\E U^2$ and $\tau^2$ are finite.
/-- For the comparison of balls take g f z = (f z - γ₀ z)² / 2. For either
sign of the deviation, the empirical and population second moments are the same. -/
theorem cost_deviation (hn : 0 < n) (g : F → Z → ℝ) (H : Set F)
    (U emp : Ω → ℝ) (pop : ℝ) (hU : MemLp U 2 𝔓) (hi : Integrable emp 𝔓) (t : ℝ) :
    let Δ := fun (w : Ω) f => P[g f] - P̂[w, g f]
    let τ₂ := 𝔓[emp] + pop
    (∀ f ∈ H, Measurable (g f) ∧ MemLp (g f) 2 P) →
    (∀ᵐ w ∂𝔓, IsLUB ((fun f => |Δ w f|) '' H) (U w)) →
    (∀ᵐ w ∂𝔓, IsLUB ((fun f => P̂[w, fun z => (g f z)^2]) '' H) (emp w)) →
    IsLUB ((fun f => P[fun z => (g f z)^2]) '' H) pop →
    𝔓[U] < t →
    (𝔓).real {w | t < U w} ≤ min 1 (2 * τ₂ / n / (t - 𝔓[U])^2) := by
  intro Δ τ₂ tests sup sample population small
  have varU := absolute_variance_average Pᵢ hn g H U emp pop hU hi tests sup sample population
  exact upper_tail hU varU small

end BalancingWeights.Chatterjee

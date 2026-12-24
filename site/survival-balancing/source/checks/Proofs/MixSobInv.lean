import MixSobGelfand

/-!
# `\ref{lem:mixed-sobolev-properties}`, Part 2, step 5: `1/f`

If `f ∈ H^s_mix([0,1]^D)` is bounded away from zero on the cube, no character kills its
complexification `iota f` (characters are cube evaluations, step 4). By Mathlib's
`WeakDual.CharacterSpace.exists_apply_eq_zero`, `iota f` is a unit of the Banach algebra
`HAlg s D`. Its inverse has the real values `1/f(x)` on the cube, so the real part of any
representative is an element of `H^s_mix([0,1]^D)` equal to `1/f` on the cube.
-/

open Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)] {D : ℕ}

/-- `f` is a unit of the complexified algebra as soon as it has no zero on the cube. -/
theorem isUnit_iota {f : Hmix s D} (hf : ∀ x ∈ cube D, evalH s f x ≠ 0) :
    IsUnit (iota s D f) := by
  by_contra hnu
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
  obtain ⟨x, rfl⟩ := char_eq_charPt s χ
  rw [charPt_apply, iota_fn, Complex.ofReal_eq_zero] at hχ
  exact hf x x.2 hχ

/-- `1/f ∈ H^s_mix([0,1]^D)` when `f` has no zero on the cube. -/
theorem inv_mem_of_ne_zero {f : Hmix s D} (hf : ∀ x ∈ cube D, evalH s f x ≠ 0) :
    ∃ g : Hmix s D, ∀ x ∈ cube D, evalH s g x = 1 / evalH s f x := by
  obtain ⟨G, hG⟩ := (isUnit_iota s hf).exists_left_inv
  obtain ⟨g, hg⟩ := exists_real_of_fn s D G
  refine ⟨g, fun x hx => ?_⟩
  have h1 := congrArg (fun F : HAlg s D => F.fn ⟨x, hx⟩) hG
  simp only [HAlg.fn_mul, Pi.mul_apply, HAlg.fn_one, Pi.one_apply, iota_fn] at h1
  have h2 : G.fn ⟨x, hx⟩ = ((1 / evalH s f x : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
    exact eq_div_of_mul_eq (by exact_mod_cast hf x hx) h1
  rw [hg x hx, h2, Complex.ofReal_re]

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> In particular, if $f \in H_{\mathrm{mix}}^s([0,1]^D)$ is bounded away from zero on $[0,1]^D$, then $1/f \in H_{\mathrm{mix}}^s([0,1]^D)$
/-- Part 2, `1/f`: if `f ∈ H^s_mix([0,1]^D)` is bounded away from zero on `[0,1]^D`, then
`1/f ∈ H^s_mix([0,1]^D)`: it agrees on the cube with some `g`, so `mixNorm (1/f) < ∞`. -/
theorem inv_mem (f : Hmix s D) (hf : ∃ c > 0, ∀ x ∈ cube D, c ≤ |evalH s f x|) :
    (∃ g : Hmix s D, ∀ x ∈ cube D, evalH s g x = 1 / evalH s f x) ∧
      mixNorm s D (fun x => 1 / evalH s f x) < ⊤ := by
  obtain ⟨c, hc, hfc⟩ := hf
  have hne : ∀ x ∈ cube D, evalH s f x ≠ 0 := fun x hx h => by
    have := hfc x hx
    rw [h, abs_zero] at this
    linarith
  obtain ⟨g, hg⟩ := inv_mem_of_ne_zero s hne
  exact ⟨⟨g, hg⟩, (mixNorm_lt_top_iff s _).mpr ⟨g, fun x hx => (hg x hx).symm⟩⟩

end MixSob
end SurvivalDynamics

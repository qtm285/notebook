import MixSobBump

/-!
# `\ref{lem:mixed-sobolev-properties}`, Part 2, step 4b: the Gelfand spectrum is `[0,1]^D`

`charPt s x` is evaluation at `x ∈ [0,1]^D`, as a character of the complex Banach algebra
`HAlg s D`. A character `χ` gives the multiplicative functional `a ↦ χ [F_a]` on the periodic
space, so by step 3 it is evaluation at some `y ∈ ℝ^D`. It kills `I_{[0,1]^D}`, so by the bump
of step 4a, `y mod 2` lies on the cube (`char_eq_charPt`). Distinct cube points are separated by
`e^{π i x_ℓ}` (`charPt_injective`). Hence `charPt` is a bijection from `[0,1]^D` onto the
character space (`gelfand_spectrum`), and the spectrum of `f` is `f([0,1]^D)` (`spectrum_iota`).
-/

open Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)] {D : ℕ}

/-- Evaluation at a point of the cube, as an algebra homomorphism. -/
def evalAlgHom (x : cube D) : HAlg s D →ₐ[ℂ] ℂ where
  toFun f := f.fn x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Evaluation at a point of the cube, as a character of `HAlg s D`. -/
def charPt (x : cube D) : WeakDual.characterSpace ℂ (HAlg s D) :=
  WeakDual.CharacterSpace.equivAlgHom.symm (evalAlgHom s x)

theorem charPt_apply (x : cube D) (f : HAlg s D) : charPt s x f = f.fn x := rfl

/-- `e^{π i k·y}` depends only on `y mod 2`. -/
theorem ex_periodic (k : Fin D → ℤ) (y t : Fin D → ℝ) (h : ∀ l, ∃ n : ℤ, y l = t l + 2 * n) :
    ex k y = ex k t := by
  choose n hn using h
  have hy : y = t + fun l => 2 * (n l : ℝ) := funext fun l => hn l
  have h1 : ex k (fun l => 2 * (n l : ℝ)) = 1 := by
    rw [ex]
    have harg : (↑Real.pi * Complex.I * ↑(∑ l, (k l : ℝ) * (2 * (n l : ℝ))) : ℂ) =
        ((∑ l, k l * n l : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hy, ex_add_right, h1, mul_one]

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> so the characters vanishing on $I_{[0,1]^D}$ are precisely the evaluations at points of $[0,1]^D$.
/-- Part 2: every character of `H^s_mix([0,1]^D; ℂ) = H^s_mix(𝕋^D; ℂ) / I_{[0,1]^D}` is
evaluation at a point of `[0,1]^D`. -/
theorem char_eq_charPt (χ : WeakDual.characterSpace ℂ (HAlg s D)) :
    ∃ x : cube D, χ = charPt s x := by
  have hχ : ∀ f : HAlg s D, ‖χ f‖ ≤ ‖f‖ := fun f =>
    spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum χ f)
  let ψ : L2 D →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun a => χ (qA s D a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by simp only [map_smul, RingHom.id_apply] }
    (Cmul s D) (fun a => (hχ _).trans (norm_qA_le s D a))
  have hψ : ∀ a, ψ a = χ (qA s D a) := fun a => rfl
  have hmul : ∀ a b c : L2 D, (∀ x, evC s c x = evC s a x * evC s b x) → ψ c = ψ a * ψ b := by
    intro a b c h
    rw [hψ, hψ, hψ, ← map_mul]
    congr 1
    exact HAlg.ext (funext fun x => by
      rw [HAlg.fn_mul, Pi.mul_apply, qA_fn, qA_fn, qA_fn]; exact h x)
  have hone : ψ oneL = 1 := by rw [hψ, qA_oneL, map_one]
  obtain ⟨y, hy⟩ := perChar_eq_eval s ψ hmul hone
  have ht : (fun l => 2 * Int.fract (y l / 2)) ∈ cube D := by
    by_contra hnot
    obtain ⟨F, hF, hFy⟩ := exists_bump s y hnot
    have hq : qA s D (F : L2 D) = 0 := by
      apply HAlg.ext
      funext x
      rw [qA_fn, evC_real s F.2, re_evC_psi, (mem_Vsub s).mp hF x x.2]
      simp
    have h0 := hy F
    rw [hψ, hq, map_zero, evC_real s F.2, re_evC_psi, hFy] at h0
    simp at h0
  have hyt : ∀ l, ∃ n : ℤ, y l = (fun l => 2 * Int.fract (y l / 2)) l + 2 * n := fun l =>
    ⟨⌊y l / 2⌋, by
      show y l = 2 * Int.fract (y l / 2) + 2 * (⌊y l / 2⌋ : ℝ)
      linarith [Int.floor_add_fract (y l / 2)]⟩
  have hper : ∀ a : L2 D, evC s a y = evC s a (fun l => 2 * Int.fract (y l / 2)) := by
    intro a
    rw [evC_eq, evC_eq]
    exact tsum_congr fun k => by rw [ex_periodic k y _ hyt]
  refine ⟨⟨_, ht⟩, ?_⟩
  apply WeakDual.CharacterSpace.ext
  intro f
  obtain ⟨a, rfl⟩ := qA_surjective s D f
  rw [charPt_apply, ← hψ, hy, hper, qA_fn]

theorem charPt_injective : Function.Injective (charPt s (D := D)) := by
  intro x x' h
  apply Subtype.ext
  funext l
  have key : ∀ z : cube D, (charPt s z) (qA s D (expL s (Pi.single l 1))) =
      Complex.exp (↑(Real.pi * (z : Fin D → ℝ) l) * Complex.I) := by
    intro z
    rw [charPt_apply, qA_fn, evC_expL, ex_eq,
      Finset.sum_eq_single l (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ l) h)]
    simp
  have h1 := congrArg (fun χ : WeakDual.characterSpace ℂ (HAlg s D) =>
    χ (qA s D (expL s (Pi.single l 1)))) h
  simp only [key] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h2
  have hxl := Set.mem_univ_pi.mp x.2 l
  have hxl' := Set.mem_univ_pi.mp x'.2 l
  have hmem : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → Real.pi * u ∈ Icc 0 Real.pi := fun u hu =>
    ⟨mul_nonneg Real.pi_pos.le hu.1, mul_le_of_le_one_right Real.pi_pos.le hu.2⟩
  have h3 := Real.injOn_cos (hmem _ hxl) (hmem _ hxl') h2
  exact mul_left_cancel₀ Real.pi_ne_zero h3

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> $H_{\mathrm{mix}}^s([0,1]^D)$ is a unital commutative Banach algebra whose Gelfand spectrum is $[0,1]^D$.
/-- Part 2, Gelfand spectrum: `x ↦ (evaluation at x)` is a bijection from `[0,1]^D` onto the
character space of the complexified algebra `HAlg s D` (the print's "Gelfand spectrum" is that
of the complexification; see the note at L5134 of the print). -/
theorem gelfand_spectrum : Function.Bijective (charPt s (D := D)) :=
  ⟨charPt_injective s, fun χ => by
    obtain ⟨x, hx⟩ := char_eq_charPt s χ
    exact ⟨x, hx.symm⟩⟩

theorem spectrum_eq_range (F : HAlg s D) : spectrum ℂ F = Set.range F.fn := by
  ext z
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists]
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨x, rfl⟩ := char_eq_charPt s χ
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨charPt s x, rfl⟩

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> Therefore the spectrum of $f \in H_{\mathrm{mix}}^s([0,1]^D)$ is $f([0,1]^D)$
/-- Part 2: the spectrum of `f ∈ H^s_mix([0,1]^D)` (in the complexified algebra) is `f([0,1]^D)`. -/
theorem spectrum_iota (f : Hmix s D) :
    spectrum ℂ (iota s D f) = (fun x => (evalH s f x : ℂ)) '' cube D := by
  rw [spectrum_eq_range]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, (iota_fn s D f x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, iota_fn s D f ⟨x, hx⟩⟩

end MixSob
end SurvivalDynamics

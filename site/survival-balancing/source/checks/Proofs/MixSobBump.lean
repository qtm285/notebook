import MixSobChar

/-!
# `\ref{lem:mixed-sobolev-properties}`, Part 2, step 4a: smooth periodic bumps

`bump0` is a `C^∞` bump on `ℝ`, positive exactly on `(1/2, 1)`. Its Fourier transform is a
Schwartz function (`bumpS`), so `(1+|n|)^{2s} |\hat β(n)|²` is summable for every `s`
(`summable_bump_coef`). For a coordinate `ℓ`, `bumpL s ℓ ∈ ℓ²(ℤ^D)` has Fourier coefficients
`\hat β(k_ℓ)` on the line `k = n e_ℓ` and `0` elsewhere. By Poisson summation its function is
the `2`-periodization `x ↦ ∑_n β(x_ℓ/2 + n)` of the bump (`evC_bumpL`). That function vanishes
on `[0,1]^D` (`evC_bumpL_cube`), and it is positive at every `y` with `y_ℓ mod 2 ∈ (1, 2)`
(`evC_bumpL_at`).

`exists_bump`: for every `y ∈ 𝕋^D ∖ [0,1]^D` (`y mod 2 ∉ [0,1]^D`) there is a real element of
`I_{[0,1]^D}` equal to `1` at `y`.
-/

open Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace FourierTransform SchwartzMap

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

/-- A `C^∞` bump on `ℝ`, positive exactly on `(1/2, 1)`. -/
def bump0 : ContDiffBump (3 / 4 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem bump0_rOut : bump0.rOut = 1 / 4 := rfl

theorem bump0_eq_zero {u : ℝ} (h : u ≤ 1 / 2 ∨ 1 ≤ u) : bump0 u = 0 := by
  by_contra hne
  have hm : u ∈ Function.support (bump0 : ℝ → ℝ) := Function.mem_support.mpr hne
  rw [bump0.support_eq, Real.ball_eq_Ioo, bump0_rOut] at hm
  obtain ⟨h1, h2⟩ := hm
  rcases h with h | h <;> linarith

theorem bump0_pos {u : ℝ} (h1 : 1 / 2 < u) (h2 : u < 1) : 0 < bump0 u := by
  apply bump0.pos_of_mem_ball
  rw [Real.ball_eq_Ioo, bump0_rOut]
  constructor <;> linarith

/-- The bump, as a complex Schwartz function. -/
def bumpS : 𝓢(ℝ, ℂ) :=
  (bump0.hasCompactSupport.comp_left Complex.ofReal_zero :
      HasCompactSupport (fun u : ℝ => ((bump0 u : ℝ) : ℂ))).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump0.contDiff)

theorem bumpS_apply (u : ℝ) : bumpS u = ((bump0 u : ℝ) : ℂ) := rfl

/-- Schwartz decay of the Fourier transform of the bump. -/
theorem fourier_bump_decay (N : ℕ) : ∃ K : ℝ, ∀ ξ : ℝ, (1 + |ξ|) ^ N * ‖𝓕 bumpS ξ‖ ≤ K := by
  refine ⟨2 ^ N * ((Finset.Iic (N, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 bumpS),
    fun ξ => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl
    (𝓕 bumpS) ξ
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h

/-- `∑_n (1+|n|)^{2s} |\hat β(n)|² < ∞`. -/
theorem summable_bump_coef (s : ℝ) :
    Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ (2 * s) * ‖𝓕 bumpS (n : ℝ)‖ ^ 2 := by
  obtain ⟨K, hK⟩ := fourier_bump_decay (⌈s⌉₊ + 1)
  have hbound : ∀ n : ℤ, (1 + |(n : ℝ)|) ^ (2 * s) * ‖𝓕 bumpS (n : ℝ)‖ ^ 2 ≤
      K ^ 2 * ((1 + |(n : ℝ)|) ^ (2 : ℝ))⁻¹ := by
    intro n
    have hx1 : (1 : ℝ) ≤ 1 + |(n : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
    have hx0 : (0 : ℝ) < 1 + |(n : ℝ)| := by linarith
    have hx0' : (1 + |(n : ℝ)|) ≠ 0 := hx0.ne'
    have h1 : (1 + |(n : ℝ)|) ^ (2 * s) ≤ (1 + |(n : ℝ)|) ^ (2 * ⌈s⌉₊) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [Nat.le_ceil s])
    have h2 : ‖𝓕 bumpS (n : ℝ)‖ ≤ K / (1 + |(n : ℝ)|) ^ (⌈s⌉₊ + 1) := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact hK n
    have h3 : ‖𝓕 bumpS (n : ℝ)‖ ^ 2 ≤ (K / (1 + |(n : ℝ)|) ^ (⌈s⌉₊ + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc (1 + |(n : ℝ)|) ^ (2 * s) * ‖𝓕 bumpS (n : ℝ)‖ ^ 2
        ≤ (1 + |(n : ℝ)|) ^ (2 * ⌈s⌉₊) * (K / (1 + |(n : ℝ)|) ^ (⌈s⌉₊ + 1)) ^ 2 :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = K ^ 2 * ((1 + |(n : ℝ)|) ^ (2 : ℝ))⁻¹ := by
          rw [Real.rpow_two]
          field_simp
          ring
  have hsum : Summable fun n : ℤ => K ^ 2 * ((1 + |(n : ℝ)|) ^ (2 : ℝ))⁻¹ :=
    (summable_one_add_abs_rpow_inv (b := 2) one_lt_two).mul_left _
  exact Summable.of_nonneg_of_le (fun n => by positivity) hbound hsum

variable (s : ℝ) [hs : Fact (1 / 2 < s)] {D : ℕ}

/-- The line `n ↦ n e_ℓ` in `ℤ^D`. -/
abbrev lineE (l : Fin D) : ℤ → Fin D → ℤ := fun n => Pi.single l n

theorem lineE_injective (l : Fin D) : Function.Injective (lineE l) :=
  Pi.single_injective (M := fun _ : Fin D => ℤ) l

/-- Coordinates of the line bump: `√w_k \hat β(k_ℓ)` on `k = k_ℓ e_ℓ`, and `0` elsewhere. -/
def bumpF (l : Fin D) (k : Fin D → ℤ) : ℂ :=
  if k = Pi.single l (k l) then ((Real.sqrt (mixWeight s k) : ℝ) : ℂ) * 𝓕 bumpS (k l : ℝ) else 0

theorem bumpF_single (l : Fin D) (n : ℤ) :
    bumpF s l (Pi.single l n) =
      ((Real.sqrt (mixWeight s (Pi.single l n)) : ℝ) : ℂ) * 𝓕 bumpS (n : ℝ) := by
  simp [bumpF]

theorem bumpF_eq_zero (l : Fin D) {k : Fin D → ℤ}
    (hk : k ∉ Set.range (lineE l)) : bumpF s l k = 0 := by
  simp only [bumpF, ite_eq_right_iff]
  intro h
  exact absurd ⟨k l, h.symm⟩ hk

theorem memℓp_bumpF (l : Fin D) : Memℓp (bumpF s l) 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two]
  have hinj := lineE_injective l
  have hf : ∀ k ∉ Set.range (lineE l), ‖bumpF s l k‖ ^ 2 = 0 :=
    fun k hk => by rw [bumpF_eq_zero s l hk, norm_zero]; norm_num
  refine (hinj.summable_iff (f := fun k => ‖bumpF s l k‖ ^ 2) hf).mp ?_
  refine (summable_bump_coef s).congr fun n => ?_
  show _ = ‖bumpF s l (Pi.single l n)‖ ^ 2
  rw [bumpF_single, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (mixWeight_pos s _).le, mixWeight_single]

/-- The line bump in `ℓ²(ℤ^D)`. -/
def bumpL (l : Fin D) : L2 D := ⟨bumpF s l, memℓp_bumpF s l⟩

theorem bumpL_apply (l : Fin D) (k : Fin D → ℤ) : (bumpL s l : L2 D) k = bumpF s l k := rfl

/-- By Poisson summation, the line bump is the periodization `x ↦ ∑_n β(x_ℓ/2 + n)`. -/
theorem evC_bumpL (l : Fin D) (x : Fin D → ℝ) :
    evC s (bumpL s l) x = ∑' n : ℤ, ((bump0 (x l / 2 + n) : ℝ) : ℂ) := by
  have hinj := lineE_injective l
  have hsupp : Function.support (fun k => coef s (bumpL s l) k * ex k x) ⊆
      Set.range (lineE l) := by
    intro k hk
    by_contra hr
    apply hk
    show coef s (bumpL s l) k * ex k x = 0
    rw [coef, bumpL_apply, bumpF_eq_zero s l hr, mul_zero, zero_mul]
  rw [evC_eq, ← hinj.tsum_eq hsupp]
  have hP := SchwartzMap.tsum_eq_tsum_fourier bumpS (x l / 2)
  simp only [bumpS_apply] at hP
  rw [hP]
  refine tsum_congr fun n => ?_
  show coef s (bumpL s l) (Pi.single l n) * ex (Pi.single l n) x =
    𝓕 bumpS (n : ℝ) * fourier n ((x l / 2 : ℝ) : UnitAddCircle)
  have hw := (Real.sqrt_pos.mpr (mixWeight_pos s (Pi.single l n))).ne'
  rw [coef, bumpL_apply, bumpF_single, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hw,
    Complex.ofReal_one, one_mul, ex_single, fourier_coe_apply]
  congr 2
  push_cast
  ring

theorem evC_bumpL_cube (l : Fin D) {x : Fin D → ℝ} (hx : x ∈ cube D) :
    evC s (bumpL s l) x = 0 := by
  rw [evC_bumpL]
  have hxl : x l ∈ Icc (0 : ℝ) 1 := Set.mem_univ_pi.mp hx l
  refine (tsum_congr fun n => ?_).trans tsum_zero
  rw [bump0_eq_zero, Complex.ofReal_zero]
  rcases le_or_gt n 0 with h | h
  · left
    have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [hxl.2]
  · right
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n from h)
    linarith [hxl.1]

theorem evC_bumpL_at (l : Fin D) (y : Fin D → ℝ) :
    evC s (bumpL s l) y = ((bump0 (Int.fract (y l / 2)) : ℝ) : ℂ) := by
  rw [evC_bumpL, tsum_eq_single (-⌊y l / 2⌋)]
  · rw [show y l / 2 + ((-⌊y l / 2⌋ : ℤ) : ℝ) = Int.fract (y l / 2) by
      rw [← Int.self_sub_floor]; push_cast; ring]
  · intro n hn
    rw [bump0_eq_zero, Complex.ofReal_zero]
    have hf0 := Int.fract_nonneg (y l / 2)
    have hf1 := Int.fract_lt_one (y l / 2)
    have hsplit : y l / 2 + n = Int.fract (y l / 2) + ((n + ⌊y l / 2⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor]; push_cast; ring
    rw [hsplit]
    have hm : n + ⌊y l / 2⌋ ≠ 0 := fun h => hn (by omega)
    rcases lt_or_gt_of_ne hm with h | h
    · left
      have : ((n + ⌊y l / 2⌋ : ℤ) : ℝ) ≤ -1 := by
        exact_mod_cast (show n + ⌊y l / 2⌋ ≤ -1 by omega)
      linarith
    · right
      have : (1 : ℝ) ≤ ((n + ⌊y l / 2⌋ : ℤ) : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ n + ⌊y l / 2⌋ by omega)
      linarith

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> For every $y \in \mathbb{T}^D \setminus [0,1]^D$ there exists a smooth periodic bump function in $I_{[0,1]^D}$ equal to $1$ at $y$
/-- Part 2: for every `y ∈ 𝕋^D ∖ [0,1]^D` (the representative `2 fract(y/2) ∈ [0,2)^D` lies off the
cube) there is a real element of `I_{[0,1]^D}` equal to `1` at `y`. It is a multiple of the
periodized `C^∞` bump `x ↦ ∑_n β(x_ℓ/2 + n)` (`evC_bumpL`). -/
theorem exists_bump (y : Fin D → ℝ) (hy : (fun l => 2 * Int.fract (y l / 2)) ∉ cube D) :
    ∃ F : realSub D, F ∈ Vsub s D ∧ ⟪psi s y, F⟫_ℝ = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, 1 / 2 < Int.fract (y l / 2) := by
    by_contra h
    simp only [not_exists, not_lt] at h
    apply hy
    refine Set.mem_univ_pi.mpr fun l => ?_
    show 0 ≤ 2 * Int.fract (y l / 2) ∧ 2 * Int.fract (y l / 2) ≤ 1
    constructor <;> linarith [Int.fract_nonneg (y l / 2), h l]
  obtain ⟨v, hv_def⟩ : ∃ v, v = bump0 (Int.fract (y l / 2)) := ⟨_, rfl⟩
  have hv : 0 < v := hv_def ▸ bump0_pos hl (Int.fract_lt_one _)
  refine ⟨realPart (((v⁻¹ : ℝ) : ℂ) • bumpL s l), ?_, ?_⟩
  · rw [mem_Vsub]
    intro x hx
    rw [inner_psi_realPart, evC_smul, evC_bumpL_cube s l hx, mul_zero, Complex.zero_re]
  · rw [inner_psi_realPart, evC_smul, evC_bumpL_at, ← hv_def, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hv.ne', Complex.ofReal_re]

end MixSob
end SurvivalDynamics

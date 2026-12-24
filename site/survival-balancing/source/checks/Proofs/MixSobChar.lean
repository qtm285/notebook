import MixSobAlg

/-!
# `\ref{lem:mixed-sobolev-properties}`, Part 2, step 3: characters of the periodic algebra

A multiplicative linear functional on `H^s_mix(𝕋^D)` is a continuous linear `ψ : L2 D →L[ℂ] ℂ`
with `ψ(1) = 1` and `ψ(c) = ψ(a) ψ(b)` whenever `F_c = F_a F_b` pointwise on `ℝ^D`
(the product of step 1).

`perChar_eq_eval`: every such `ψ` is evaluation at a point `y ∈ ℝ^D`, i.e. at a point of
`𝕋^D = (ℝ/2ℤ)^D`. The proof follows the print:
`‖e^{π i m x_ℓ}‖ = (1 + m)^s`, so `|ψ(e^{π i x_ℓ})|^m ≤ ‖ψ‖ (1 + m)^s` for every `m`, and
`|ψ(e^{π i x_ℓ})| ≤ 1` (`le_one_of_pow_le`). The same bound for `e^{-π i x_ℓ}` gives
`|ψ(e^{π i x_ℓ})| = 1`, hence `ψ(e^{π i x_ℓ}) = e^{π i y_ℓ}`. Multiplicativity gives
`ψ(e^{π i k·x}) = e^{π i k·y}`, and continuity extends this to all of `ℓ²` (the trigonometric
polynomials `lp.single` are dense).
-/

open Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

/-- Polynomial growth of `r^m` forces `r ≤ 1`. -/
theorem le_one_of_pow_le {r C t : ℝ}
    (h : ∀ m : ℕ, r ^ m ≤ C * (1 + (m : ℝ)) ^ t) : r ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hC : 1 ≤ C := by simpa using h 0
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt ⌈t⌉₊ hlt
  have hK : 0 < C * 2 ^ ⌈t⌉₊ := mul_pos (by linarith) (by positivity)
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ ⌈t⌉₊ / r ^ m < (C * 2 ^ ⌈t⌉₊)⁻¹ :=
    hlim.eventually (gt_mem_nhds (inv_pos.mpr hK))
  obtain ⟨m, hm, hm1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hrm : 0 < r ^ m := pow_pos (by linarith) m
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h1 : (1 + (m : ℝ)) ^ t ≤ (1 + (m : ℝ)) ^ ((⌈t⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil t)
  have h2 : (1 + (m : ℝ)) ^ ((⌈t⌉₊ : ℕ) : ℝ) ≤ 2 ^ ⌈t⌉₊ * (m : ℝ) ^ ⌈t⌉₊ := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : r ^ m ≤ (m : ℝ) ^ ⌈t⌉₊ * (C * 2 ^ ⌈t⌉₊) := by
    calc r ^ m ≤ C * (1 + (m : ℝ)) ^ t := h m
      _ ≤ C * (2 ^ ⌈t⌉₊ * (m : ℝ) ^ ⌈t⌉₊) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
      _ = _ := by ring
  have h4 : (m : ℝ) ^ ⌈t⌉₊ / r ^ m * (C * 2 ^ ⌈t⌉₊) < 1 := by
    calc (m : ℝ) ^ ⌈t⌉₊ / r ^ m * (C * 2 ^ ⌈t⌉₊) < (C * 2 ^ ⌈t⌉₊)⁻¹ * (C * 2 ^ ⌈t⌉₊) :=
          mul_lt_mul_of_pos_right hm hK
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have h5 : 1 ≤ (m : ℝ) ^ ⌈t⌉₊ / r ^ m * (C * 2 ^ ⌈t⌉₊) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hrm, one_mul]
    linarith [h3]
  linarith

variable (s : ℝ) [hs : Fact (1 / 2 < s)] {D : ℕ}

theorem mixWeight_single (l : Fin D) (n : ℤ) :
    mixWeight s (Pi.single l n) = (1 + |(n : ℝ)|) ^ (2 * s) := by
  rw [mixWeight, Finset.prod_eq_single l]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ l) h

theorem ex_single (l : Fin D) (n : ℤ) (x : Fin D → ℝ) :
    ex (Pi.single l n) x = Complex.exp (↑Real.pi * Complex.I * ↑((n : ℝ) * x l)) := by
  rw [ex, Finset.sum_eq_single l]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ l) h

theorem single_eq_zsmul (l : Fin D) (n : ℤ) : (Pi.single l n : Fin D → ℤ) = n • Pi.single l 1 := by
  ext j
  by_cases h : j = l
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem sqrt_mixWeight_nsmul (l : Fin D) (n : ℕ) (ε : ℤ) (hε : |(ε : ℝ)| = 1) :
    Real.sqrt (mixWeight s (n • Pi.single l ε)) = (1 + (n : ℝ)) ^ s := by
  have hk : (n • Pi.single l ε : Fin D → ℤ) = Pi.single l ((n : ℤ) * ε) := by
    ext j
    by_cases h : j = l
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [hk, mixWeight_single]
  have habs : |(((n : ℤ) * ε : ℤ) : ℝ)| = n := by
    push_cast; rw [abs_mul, hε, mul_one, Nat.abs_cast]
  rw [habs, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> Because $\lim_{m\to\infty}\|e^{\pi i m x_\ell}\|_{H_{\mathrm{mix}}^s(\mathbb{T}^D)}^{1/m} = 1$, every multiplicative linear functional on $H_{\mathrm{mix}}^s(\mathbb{T}^D)$ is evaluation at a point of $\mathbb{T}^D$.
/-- Part 2: every multiplicative linear functional on `H^s_mix(𝕋^D)` is evaluation at a point
`y ∈ ℝ^D` (a point of `𝕋^D`). -/
theorem perChar_eq_eval (ψ : L2 D →L[ℂ] ℂ)
    (hmul : ∀ a b c : L2 D, (∀ x, evC s c x = evC s a x * evC s b x) → ψ c = ψ a * ψ b)
    (hone : ψ oneL = 1) : ∃ y : Fin D → ℝ, ∀ a, ψ a = evC s a y := by
  -- products of characters
  have hprod2 : ∀ k k' : Fin D → ℤ, ψ (expL s (k + k')) = ψ (expL s k) * ψ (expL s k') :=
    fun k k' => hmul _ _ _ fun x => by rw [evC_expL, evC_expL, evC_expL, ex_add]
  have hzero : ψ (expL s 0) = 1 := by
    have h1 := hmul oneL oneL (expL s (0 : Fin D → ℤ))
      (fun x => by rw [evC_expL, evC_oneL, ex_zero, mul_one])
    rw [h1, hone, mul_one]
  have hsum : ∀ (f : Fin D → Fin D → ℤ) (S : Finset (Fin D)),
      ψ (expL s (∑ l ∈ S, f l)) = ∏ l ∈ S, ψ (expL s (f l)) := by
    intro f S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, hzero]
    | insert j S hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, hprod2, ih]
  have hpow : ∀ (k : Fin D → ℤ) (n : ℕ), ψ (expL s (n • k)) = ψ (expL s k) ^ n := by
    intro k n
    induction n with
    | zero => rw [zero_smul, pow_zero, hzero]
    | succ n ih => rw [succ_nsmul, hprod2, ih, pow_succ]
  -- the generators have modulus at most one
  obtain ⟨C, -, hC⟩ := ψ.bound
  have hbound : ∀ (l : Fin D) (ε : ℤ), |(ε : ℝ)| = 1 → ‖ψ (expL s (Pi.single l ε))‖ ≤ 1 := by
    intro l ε hε
    refine le_one_of_pow_le (C := C) (t := s) fun m => ?_
    rw [← norm_pow, ← hpow]
    exact (hC _).trans (le_of_eq (by rw [norm_expL, sqrt_mixWeight_nsmul s l m ε hε]))
  obtain ⟨z, hz⟩ : ∃ z : Fin D → ℂ, ∀ l, z l = ψ (expL s (Pi.single l 1)) := ⟨_, fun _ => rfl⟩
  have hz1 : ∀ l, ‖z l‖ = 1 := by
    intro l
    have h1 : ‖z l‖ ≤ 1 := by rw [hz]; exact hbound l 1 (by simp)
    have h2 : ‖ψ (expL s (Pi.single l (-1)))‖ ≤ 1 := hbound l (-1) (by simp)
    have h3 : z l * ψ (expL s (Pi.single l (-1))) = 1 := by
      rw [hz, ← hprod2, ← Pi.single_add, add_neg_cancel, Pi.single_zero, hzero]
    have h4 : ‖z l‖ * ‖ψ (expL s (Pi.single l (-1)))‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (z l), norm_nonneg (ψ (expL s (Pi.single l (-1))))]
  have hz0 : ∀ l, z l ≠ 0 := fun l h => by simpa [h] using hz1 l
  -- the point `y`
  obtain ⟨y, hy⟩ : ∃ y : Fin D → ℝ, ∀ l, y l = Real.pi⁻¹ * Complex.arg (z l) :=
    ⟨_, fun _ => rfl⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzexp : ∀ l, Complex.exp (↑(Complex.arg (z l)) * Complex.I) = z l := by
    intro l
    have := Complex.norm_mul_exp_arg_mul_I (z l)
    rwa [hz1 l, Complex.ofReal_one, one_mul] at this
  have hzpow : ∀ (l : Fin D) (n : ℤ), ψ (expL s (n • Pi.single l 1)) = z l ^ n := by
    intro l n
    induction n using Int.induction_on with
    | zero => rw [zero_smul, zpow_zero, hzero]
    | succ n ih => rw [add_smul, one_smul, hprod2, ih, zpow_add_one₀ (hz0 l), hz]
    | pred n ih =>
        have h := hprod2 (((-(n : ℤ)) - 1) • Pi.single l 1) (Pi.single l 1)
        have e : ((-(n : ℤ)) - 1) • (Pi.single l 1 : Fin D → ℤ) + Pi.single l 1 =
            (-(n : ℤ)) • Pi.single l 1 := by rw [sub_smul, one_smul, sub_add_cancel]
        rw [e, ih] at h
        rw [zpow_sub_one₀ (hz0 l), h, ← hz, mul_inv_cancel_right₀ (hz0 l)]
  have hsingle : ∀ (l : Fin D) (n : ℤ), ψ (expL s (Pi.single l n)) = ex (Pi.single l n) y := by
    intro l n
    rw [single_eq_zsmul, hzpow, ← single_eq_zsmul, ex_single, ← hzexp l, ← Complex.exp_int_mul]
    congr 1
    have key : (Real.pi : ℂ) * ((y l : ℝ) : ℂ) = (Complex.arg (z l) : ℂ) := by
      rw [hy]; push_cast; exact mul_inv_cancel_left₀ hπ _
    push_cast
    rw [show (Real.pi : ℂ) * Complex.I * ((n : ℂ) * ((y l : ℝ) : ℂ)) =
      (n : ℂ) * (((Real.pi : ℂ) * ((y l : ℝ) : ℂ)) * Complex.I) by ring, key]
  have hexp : ∀ k : Fin D → ℤ, ψ (expL s k) = ex k y := by
    intro k
    have hk : ∑ l, Pi.single l (k l) = k := Finset.univ_sum_single k
    rw [← hk, hsum, ex_eq_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hsingle, ex_single, hk]
  -- density of trigonometric polynomials
  refine ⟨y, fun a => ?_⟩
  have hsk : ∀ (k : Fin D → ℤ) (c : ℂ),
      ψ (lp.single 2 k c) = innerSL ℂ (phi s y) (lp.single 2 k c) := by
    intro k c
    have hw : ((Real.sqrt (mixWeight s k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mixWeight_pos s k)).ne'
    have hsplit : lp.single 2 k c = (c * ((Real.sqrt (mixWeight s k) : ℝ) : ℂ)⁻¹) • expL s k := by
      rw [expL, ← lp.single_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one]
    have hE : innerSL ℂ (phi s y) (expL s k) = ex k y := evC_expL s k y
    rw [hsplit, map_smul, map_smul, hexp, hE]
  have h1 := lp.hasSum_single (p := 2) (by norm_num) a
  have hψ : HasSum (fun k => ψ (lp.single 2 k (a k))) (ψ a) := ψ.hasSum h1
  have hE : HasSum (fun k => innerSL ℂ (phi s y) (lp.single 2 k (a k))) (evC s a y) :=
    (innerSL ℂ (phi s y)).hasSum h1
  have hfun : (fun k => ψ (lp.single 2 k (a k))) =
      fun k => innerSL ℂ (phi s y) (lp.single 2 k (a k)) := funext fun k => hsk k (a k)
  rw [hfun] at hψ
  exact hψ.unique hE

end MixSob
end SurvivalDynamics

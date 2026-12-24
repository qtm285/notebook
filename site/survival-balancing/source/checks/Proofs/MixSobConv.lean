import MixSobSpace

/-!
# `\ref{lem:mixed-sobolev-properties}`, Part 2, step 1: the periodic convolution algebra

The periodic space `H^s_mix(𝕋^D)` is coordinatized as `L2 D = ℓ²(ℤ^D; ℂ)` by `a_k = √w_k \hat F_k`
(`MixSobSpace`). Here `L2 D` is used as a *complex* Banach space, with no symmetry condition.

* `evC s a x = ⟪phi_x, a⟫_ℂ = ∑_k \hat F_k e^{π i k·x}` is the complex value at `x ∈ ℝ^D`
  (`evC_eq`). For a real element it is real, and its real part is the real pairing of
  `MixSobSpace` (`re_evC`).
* `conv s a b` is the coefficient sequence of the pointwise product: `\hat{(FG)}_k = ∑_m \hat F_m
  \hat G_{k-m}`. The printed one-dimensional convolution bound
  `sup_k ∑_m (1+|k|)^{2s} {(1+|m|)(1+|k-m|)}^{-2s} ≤ cConv s < ∞` (`tsum_rat1_le`) factors over
  coordinates (`tsum_ratio_le`) and gives `‖a ⋆ b‖ ≤ √(cConv s ^ D) ‖a‖ ‖b‖` (`norm_conv_le`).
  The product is pointwise: `evC (a ⋆ b) x = evC a x · evC b x` on all of `ℝ^D` (`evC_conv`).
* `oneL` represents the constant `1`, and `expL k` represents `e^{π i k·x}`.

The constant is `C_s^D := √(cConv s ^ D)`, not `1`: the product bound holds up to this constant.
-/

open Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

/-! ## Cauchy products over an additive group -/

/-- The Cauchy product of two absolutely summable families on an additive group `G`:
`∑_k ∑_m f_m g_{k-m} = (∑ f)(∑ g)`, with every summability needed along the way. -/
theorem cauchy_group {G R : Type*} [AddCommGroup G] [NormedCommRing R] [CompleteSpace R]
    {f g : G → R} (hf : Summable fun m => ‖f m‖) (hg : Summable fun n => ‖g n‖) :
    (Summable fun q : G × G => ‖f q.2 * g (q.1 - q.2)‖) ∧
    (∀ k, Summable fun m => ‖f m * g (k - m)‖) ∧
    (Summable fun k => ∑' m, f m * g (k - m)) ∧
    ∑' k, ∑' m, f m * g (k - m) = (∑' m, f m) * ∑' n, g n := by
  let e : G × G ≃ G × G :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun q => by simp
      right_inv := fun p => by simp }
  have hn : Summable fun p : G × G => ‖f p.1 * g p.2‖ := Summable.mul_norm hf hg
  have hn' : Summable fun q : G × G => ‖f q.2 * g (q.1 - q.2)‖ :=
    (e.summable_iff (f := fun p : G × G => ‖f p.1 * g p.2‖)).mpr hn
  have hs : Summable fun q : G × G => f q.2 * g (q.1 - q.2) := hn'.of_norm
  refine ⟨hn', fun k => hn'.prod_factor k, hs.prod, ?_⟩
  calc ∑' k, ∑' m, f m * g (k - m) = ∑' q : G × G, f q.2 * g (q.1 - q.2) := hs.tsum_prod.symm
    _ = ∑' p : G × G, f p.1 * g p.2 := e.tsum_eq (fun p : G × G => f p.1 * g p.2)
    _ = _ := (tsum_mul_tsum_of_summable_norm hf hg).symm

variable (s : ℝ) {D : ℕ}

/-! ## Characters -/

theorem ex_add (k k' : Fin D → ℤ) (x : Fin D → ℝ) : ex (k + k') x = ex k x * ex k' x := by
  rw [ex, ex, ex, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, Complex.ofReal_add]
  ring

theorem ex_zero (x : Fin D → ℝ) : ex 0 x = 1 := by simp [ex]

theorem ex_add_right (k : Fin D → ℤ) (x y : Fin D → ℝ) : ex k (x + y) = ex k x * ex k y := by
  rw [ex, ex, ex, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add]

theorem mixWeight_zero : mixWeight s (0 : Fin D → ℤ) = 1 := by simp [mixWeight]

/-! ## Complex evaluation -/

/-- The Fourier coefficient `\hat F_k = w_k^{-1/2} a_k`. -/
def coef (a : L2 D) (k : Fin D → ℤ) : ℂ := (((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ) * a k

theorem norm_coef (a : L2 D) (k : Fin D → ℤ) :
    ‖coef s a k‖ = (Real.sqrt (mixWeight s k))⁻¹ * ‖a k‖ := by
  rw [coef, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

theorem norm_coef_le (a : L2 D) (k : Fin D → ℤ) :
    ‖coef s a k‖ ≤ ((mixWeight s k)⁻¹ + ‖a k‖ ^ 2) / 2 := by
  rw [norm_coef]
  have h1 : ((Real.sqrt (mixWeight s k))⁻¹) ^ 2 = (mixWeight s k)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (mixWeight_pos s k).le]
  nlinarith [sq_nonneg ((Real.sqrt (mixWeight s k))⁻¹ - ‖a k‖)]

variable [hs : Fact (1 / 2 < s)]

theorem summable_norm_coef (a : L2 D) : Summable fun k => ‖coef s a k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_coef_le s a)
    (((summable_winv s hs.out).add (summable_norm_sq_L2 a)).div_const 2)

/-- `evC s a x = ⟪phi_x, a⟫_ℂ`, the complex value at `x ∈ ℝ^D` of the periodic function with
coordinates `a`. -/
def evC (a : L2 D) (x : Fin D → ℝ) : ℂ := ⟪phi s x, a⟫_ℂ

theorem evC_eq (a : L2 D) (x : Fin D → ℝ) : evC s a x = ∑' k, coef s a k * ex k x := by
  rw [evC, lp.inner_eq_tsum]
  congr 1; ext k
  rw [RCLike.inner_apply, phi_apply, phiFun, coef, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

theorem evC_add (a b : L2 D) (x : Fin D → ℝ) : evC s (a + b) x = evC s a x + evC s b x :=
  inner_add_right _ _ _

theorem evC_smul (c : ℂ) (a : L2 D) (x : Fin D → ℝ) : evC s (c • a) x = c * evC s a x :=
  inner_smul_right _ _ _

theorem evC_zero (x : Fin D → ℝ) : evC s (0 : L2 D) x = 0 := inner_zero_right _

theorem evC_sub (a b : L2 D) (x : Fin D → ℝ) : evC s (a - b) x = evC s a x - evC s b x :=
  inner_sub_right _ _ _

theorem norm_phi (x : Fin D → ℝ) : ‖phi s x‖ = kappa s D := by
  have h : ‖phi s x‖ = ‖psi s x‖ := rfl
  rw [h, kappa, ← norm_psi_sq s x, Real.sqrt_sq (norm_nonneg _)]

theorem norm_evC_le (a : L2 D) (x : Fin D → ℝ) : ‖evC s a x‖ ≤ kappa s D * ‖a‖ := by
  rw [evC, ← norm_phi s x]
  exact norm_inner_le_norm _ _

theorem continuous_evC (x : Fin D → ℝ) : Continuous fun a : L2 D => evC s a x := by
  simp only [evC]; exact continuous_const.inner continuous_id

/-- The real pairing of `MixSobSpace` is the real part of the complex value. -/
theorem re_evC (a : L2 D) (x : Fin D → ℝ) : (evC s a x).re = ⟪phi s x, a⟫_ℝ := by
  rw [evC, lp.inner_eq_tsum, lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) (phi s x) a)]
  congr 1

theorem re_evC_psi (a : realSub D) (x : Fin D → ℝ) :
    (evC s (a : L2 D) x).re = ⟪psi s x, a⟫_ℝ := by
  rw [re_evC]; rfl

/-! ## The reflection `a ↦ (conj a_{-k})_k` and real parts -/

theorem memℓp_refl (a : L2 D) : Memℓp (fun k => conj ((a : L2 D) (-k))) 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two, Complex.norm_conj]
  exact ((Equiv.neg (Fin D → ℤ)).summable_iff (f := fun k => ‖(a : L2 D) k‖ ^ 2)).mpr
    (summable_norm_sq_L2 a)

/-- `a* = (conj a_{-k})_k`: the coordinates of the complex conjugate function. -/
def refl (a : L2 D) : L2 D := ⟨fun k => conj (a (-k)), memℓp_refl a⟩

theorem refl_apply (a : L2 D) (k : Fin D → ℤ) : (refl a) k = conj (a (-k)) := rfl

theorem evC_refl (a : L2 D) (x : Fin D → ℝ) : evC s (refl a) x = conj (evC s a x) := by
  rw [evC_eq, evC_eq, Complex.conj_tsum]
  refine ((Equiv.neg (Fin D → ℤ)).tsum_eq _).symm.trans (tsum_congr fun k => ?_)
  simp only [Equiv.neg_apply]
  rw [coef, coef, refl_apply, neg_neg, mixWeight_neg, ex_neg, map_mul, map_mul,
    Complex.conj_ofReal]

theorem refl_eq_self {a : L2 D} (ha : a ∈ realSub D) : refl a = a := by
  apply lp.ext; funext k
  rw [refl_apply]
  have h : (a : L2 D) (-(-k)) = conj ((a : L2 D) (-k)) := ha (-k)
  rw [neg_neg] at h
  rw [← h]

/-- A real element has real values. -/
theorem evC_real {a : L2 D} (ha : a ∈ realSub D) (x : Fin D → ℝ) :
    evC s a x = ((evC s a x).re : ℂ) := by
  have h : conj (evC s a x) = evC s a x := by rw [← evC_refl, refl_eq_self ha]
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem realPart_mem (b : L2 D) : (1 / 2 : ℂ) • (b + refl b) ∈ realSub D := by
  show ∀ k, ((1 / 2 : ℂ) • (b + refl b) : L2 D) (-k) = conj (((1 / 2 : ℂ) • (b + refl b) : L2 D) k)
  intro k
  have hc : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, refl_apply, neg_neg,
    smul_eq_mul, map_mul, map_add, Complex.conj_conj, hc]
  ring

/-- The real part `(b + b*)/2 ∈ realSub D` of a complex element. -/
def realPart (b : L2 D) : realSub D := ⟨(1 / 2 : ℂ) • (b + refl b), realPart_mem b⟩

/-- The real part represents `Re F`. -/
theorem inner_psi_realPart (b : L2 D) (x : Fin D → ℝ) :
    ⟪psi s x, realPart b⟫_ℝ = (evC s b x).re := by
  rw [← re_evC_psi]
  show (evC s ((1 / 2 : ℂ) • (b + refl b)) x).re = _
  rw [evC_smul, evC_add, evC_refl]
  have h : (1 / 2 : ℂ) * (evC s b x + conj (evC s b x)) = ((evC s b x).re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  rw [h, Complex.ofReal_re]

theorem evC_realPart (b : L2 D) (x : Fin D → ℝ) :
    evC s (realPart b : L2 D) x = ((evC s b x).re : ℂ) := by
  rw [evC_real s (realPart b).2, re_evC_psi, inner_psi_realPart]

/-! ## The constant `1` and the characters `e^{π i k·x}` as elements -/

/-- The element representing the constant function `1`. -/
def oneL : L2 D := lp.single 2 0 1

theorem evC_oneL (x : Fin D → ℝ) : evC s (oneL : L2 D) x = 1 := by
  rw [evC, oneL, lp.inner_single_right, RCLike.inner_apply, phi_apply, phiFun, mixWeight_zero,
    ex_zero]
  simp

theorem norm_oneL : ‖(oneL : L2 D)‖ = 1 := by
  rw [oneL, lp.norm_single (by norm_num), norm_one]

/-- The element representing `e^{π i k·x}`. -/
def expL (k : Fin D → ℤ) : L2 D := lp.single 2 k ((Real.sqrt (mixWeight s k) : ℝ) : ℂ)

theorem evC_expL (k : Fin D → ℤ) (x : Fin D → ℝ) : evC s (expL s k) x = ex k x := by
  rw [evC, expL, lp.inner_single_right, RCLike.inner_apply, phi_apply, phiFun, map_mul,
    Complex.conj_ofReal, Complex.conj_conj, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (mixWeight_pos s k)).ne', Complex.ofReal_one, one_mul]

theorem norm_expL (k : Fin D → ℤ) : ‖expL s k‖ = Real.sqrt (mixWeight s k) := by
  rw [expL, lp.norm_single (by norm_num), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-! ## The one-dimensional convolution bound -/

/-- `(1+|k|)^{2s} (1+|n|)^{-2s} (1+|k-n|)^{-2s}`. -/
def rat1 (k n : ℤ) : ℝ := (1 + |(k : ℝ)|) ^ (2 * s) * winv1 s n * winv1 s (k - n)

theorem rat1_nonneg (k n : ℤ) : 0 ≤ rat1 s k n := by
  have h1 := winv1_pos s n
  have h2 := winv1_pos s (k - n)
  unfold rat1
  positivity

theorem rat1_le (k n : ℤ) : rat1 s k n ≤ 2 ^ (2 * s) * (winv1 s n + winv1 s (k - n)) := by
  have ht : 0 < 2 * s := by linarith [hs.out]
  have hA1 : (1 : ℝ) ≤ 1 + |(n : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
  have hB1 : (1 : ℝ) ≤ 1 + |((k - n : ℤ) : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
  have hk : 1 + |(k : ℝ)| ≤ (1 + |(n : ℝ)|) + (1 + |((k - n : ℤ) : ℝ)|) := by
    have heq : (k : ℝ) = (n : ℝ) + ((k - n : ℤ) : ℝ) := by push_cast; ring
    have := abs_add_le (n : ℝ) ((k - n : ℤ) : ℝ)
    rw [← heq] at this
    linarith
  have hApos : 0 < (1 + |(n : ℝ)|) ^ (2 * s) := Real.rpow_pos_of_pos (by linarith) _
  have hBpos : 0 < (1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s) := Real.rpow_pos_of_pos (by linarith) _
  have h1pos : 0 < (1 + |(k : ℝ)|) := by positivity
  unfold rat1 winv1
  rcases le_total (1 + |(n : ℝ)|) (1 + |((k - n : ℤ) : ℝ)|) with h | h
  · have h2 : (1 + |(k : ℝ)|) ^ (2 * s) ≤ 2 ^ (2 * s) * (1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow h1pos.le (by linarith) ht.le
    calc (1 + |(k : ℝ)|) ^ (2 * s) * ((1 + |(n : ℝ)|) ^ (2 * s))⁻¹ *
          ((1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s))⁻¹
        ≤ 2 ^ (2 * s) * (1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s) * ((1 + |(n : ℝ)|) ^ (2 * s))⁻¹ *
          ((1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s))⁻¹ := by gcongr
      _ = 2 ^ (2 * s) * ((1 + |(n : ℝ)|) ^ (2 * s))⁻¹ := by
          rw [mul_right_comm (2 ^ (2 * s) * (1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s)),
            mul_inv_cancel_right₀ hBpos.ne']
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (inv_nonneg.mpr hBpos.le)
  · have h2 : (1 + |(k : ℝ)|) ^ (2 * s) ≤ 2 ^ (2 * s) * (1 + |(n : ℝ)|) ^ (2 * s) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow h1pos.le (by linarith) ht.le
    calc (1 + |(k : ℝ)|) ^ (2 * s) * ((1 + |(n : ℝ)|) ^ (2 * s))⁻¹ *
          ((1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s))⁻¹
        ≤ 2 ^ (2 * s) * (1 + |(n : ℝ)|) ^ (2 * s) * ((1 + |(n : ℝ)|) ^ (2 * s))⁻¹ *
          ((1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s))⁻¹ := by gcongr
      _ = 2 ^ (2 * s) * ((1 + |((k - n : ℤ) : ℝ)|) ^ (2 * s))⁻¹ := by
          rw [mul_inv_cancel_right₀ hApos.ne']
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (inv_nonneg.mpr hApos.le)

theorem summable_winv1_shift (k : ℤ) : Summable fun n : ℤ => winv1 s (k - n) :=
  ((Equiv.subLeft k).summable_iff (f := winv1 s)).mpr (summable_winv1 s hs.out).of_norm

theorem tsum_winv1_shift (k : ℤ) : ∑' n : ℤ, winv1 s (k - n) = ∑' n : ℤ, winv1 s n :=
  (Equiv.subLeft k).tsum_eq (winv1 s)

theorem summable_rat1 (k : ℤ) : Summable fun n => ‖rat1 s k n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [Real.norm_of_nonneg (rat1_nonneg s k n)]; exact rat1_le s k n)
    (((summable_winv1 s hs.out).of_norm.add (summable_winv1_shift s k)).mul_left _)

/-- The one-dimensional constant `2^{2s} · 2 ∑_n (1+|n|)^{-2s}`. -/
def cConv : ℝ := 2 ^ (2 * s) * (2 * ∑' n : ℤ, winv1 s n)

theorem cConv_nonneg : 0 ≤ cConv s :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (tsum_nonneg fun n => (winv1_pos s n).le))

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> For $s > 1/2$, the one-dimensional convolution bound $\sup_{k \in \mathbb{Z}} \sum_{m \in \mathbb{Z}} (1 + |k|)^{2s}\{(1 + |m|)(1 + |k - m|)\}^{-2s} < \infty$
/-- The printed one-dimensional convolution bound, with the explicit constant `cConv s`. -/
theorem tsum_rat1_le (k : ℤ) : ∑' n, rat1 s k n ≤ cConv s := by
  have hsum := (summable_winv1 s hs.out).of_norm
  calc ∑' n, rat1 s k n ≤ ∑' n, 2 ^ (2 * s) * (winv1 s n + winv1 s (k - n)) :=
        (summable_rat1 s k).of_norm.tsum_le_tsum (rat1_le s k)
          ((hsum.add (summable_winv1_shift s k)).mul_left _)
    _ = cConv s := by
        rw [tsum_mul_left, hsum.tsum_add (summable_winv1_shift s k), tsum_winv1_shift, cConv]
        ring

/-! ## The `D`-dimensional ratio -/

/-- `w_k w_m^{-1} w_{k-m}^{-1}`. -/
def ratio (k m : Fin D → ℤ) : ℝ := mixWeight s k * (mixWeight s m)⁻¹ * (mixWeight s (k - m))⁻¹

theorem ratio_eq_prod (k m : Fin D → ℤ) : ratio s k m = ∏ l, rat1 s (k l) (m l) := by
  rw [ratio, mixWeight_inv_eq_prod, mixWeight_inv_eq_prod, mixWeight, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  rfl

theorem ratio_nonneg (k m : Fin D → ℤ) : 0 ≤ ratio s k m := by
  rw [ratio_eq_prod]; exact Finset.prod_nonneg fun l _ => rat1_nonneg s _ _

/-- The convolution bound factors across coordinates:
`∑_m w_k w_m^{-1} w_{k-m}^{-1} ≤ cConv s ^ D` for every `k`. -/
theorem tsum_ratio_le (k : Fin D → ℤ) :
    Summable (fun m => ratio s k m) ∧ ∑' m, ratio s k m ≤ cConv s ^ D := by
  have h0 := pi_prod_summable_tsum (R := ℝ) D (fun l n => rat1 s (k l) n)
    (fun l => summable_rat1 s (k l))
  have h1 : Summable fun m : Fin D → ℤ => ‖∏ l, rat1 s (k l) (m l)‖ := h0.1
  have h2 : ∑' m : Fin D → ℤ, ∏ l, rat1 s (k l) (m l) = ∏ l, ∑' n, rat1 s (k l) n := h0.2
  simp_rw [ratio_eq_prod]
  refine ⟨h1.of_norm, ?_⟩
  rw [h2]
  calc ∏ l, ∑' n, rat1 s (k l) n ≤ ∏ _l : Fin D, cConv s :=
        Finset.prod_le_prod₀ (fun l _ => tsum_nonneg fun n => rat1_nonneg s _ _)
          (fun l _ => tsum_rat1_le s (k l))
    _ = cConv s ^ D := by simp

/-! ## The convolution product -/

/-- `(a ⋆ b)_k = √w_k ∑_m \hat a_m \hat b_{k-m}`. -/
def convF (a b : L2 D) (k : Fin D → ℤ) : ℂ :=
  ((Real.sqrt (mixWeight s k) : ℝ) : ℂ) * ∑' m, coef s a m * coef s b (k - m)

theorem sqrt_ratio (k m : Fin D → ℤ) :
    Real.sqrt (ratio s k m) = Real.sqrt (mixWeight s k) * (Real.sqrt (mixWeight s m))⁻¹ *
      (Real.sqrt (mixWeight s (k - m)))⁻¹ := by
  rw [ratio, Real.sqrt_mul (mul_nonneg (mixWeight_pos s k).le (inv_nonneg.mpr
    (mixWeight_pos s m).le)), Real.sqrt_mul (mixWeight_pos s k).le, Real.sqrt_inv, Real.sqrt_inv]

theorem cauchy_sq (a b : L2 D) :
    (∀ k, Summable fun m => ‖a m‖ ^ 2 * ‖b (k - m)‖ ^ 2) ∧
    (Summable fun k => ∑' m, ‖a m‖ ^ 2 * ‖b (k - m)‖ ^ 2) ∧
    ∑' k, ∑' m, ‖a m‖ ^ 2 * ‖b (k - m)‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have hA : Summable fun m => ‖‖(a : L2 D) m‖ ^ 2‖ := by simpa using summable_norm_sq_L2 a
  have hB : Summable fun m => ‖‖(b : L2 D) m‖ ^ 2‖ := by simpa using summable_norm_sq_L2 b
  obtain ⟨-, h2, h3, h4⟩ := cauchy_group hA hB
  refine ⟨fun k => (h2 k).of_norm, h3, ?_⟩
  rw [h4, norm_sq_L2, norm_sq_L2]

/-- The pointwise bound `|(a ⋆ b)_k|² ≤ C^D ∑_m |a_m|² |b_{k-m}|²`, by Cauchy–Schwarz. -/
theorem norm_convF_sq_le (a b : L2 D) (k : Fin D → ℤ) :
    ‖convF s a b k‖ ^ 2 ≤ cConv s ^ D * ∑' m, ‖a m‖ ^ 2 * ‖b (k - m)‖ ^ 2 := by
  obtain ⟨hrs, hrle⟩ := tsum_ratio_le s k
  have hv' : Summable fun m => ‖a m‖ ^ 2 * ‖b (k - m)‖ ^ 2 := (cauchy_sq a b).1 k
  have hu2 : Summable fun m => Real.sqrt (ratio s k m) ^ (2 : ℝ) :=
    hrs.congr fun m => by rw [Real.rpow_two, Real.sq_sqrt (ratio_nonneg s k m)]
  have hv2 : Summable fun m => (‖a m‖ * ‖b (k - m)‖) ^ (2 : ℝ) :=
    hv'.congr fun m => by rw [Real.rpow_two, mul_pow]
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun m => Real.sqrt_nonneg (ratio s k m))
    (fun m => mul_nonneg (norm_nonneg ((a : L2 D) m)) (norm_nonneg ((b : L2 D) (k - m)))) hu2 hv2
  have huv := Real.summable_mul_of_Lp_Lq_of_nonneg Real.HolderConjugate.two_two
    (fun m => Real.sqrt_nonneg (ratio s k m))
    (fun m => mul_nonneg (norm_nonneg ((a : L2 D) m)) (norm_nonneg ((b : L2 D) (k - m)))) hu2 hv2
  have hterm : ∀ m, ‖(((Real.sqrt (mixWeight s k) : ℝ) : ℂ)) * (coef s a m * coef s b (k - m))‖ =
      Real.sqrt (ratio s k m) * (‖a m‖ * ‖b (k - m)‖) := by
    intro m
    rw [norm_mul, norm_mul, norm_coef, norm_coef, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), sqrt_ratio]
    ring
  have hle : ‖convF s a b k‖ ≤ ∑' m, Real.sqrt (ratio s k m) * (‖a m‖ * ‖b (k - m)‖) := by
    rw [convF, ← tsum_mul_left]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · exact huv.congr fun m => (hterm m).symm
    · exact tsum_congr hterm
  have hA : 0 ≤ ∑' m, Real.sqrt (ratio s k m) ^ (2 : ℝ) := tsum_nonneg fun m => by positivity
  have hB : 0 ≤ ∑' m, (‖a m‖ * ‖b (k - m)‖) ^ (2 : ℝ) := tsum_nonneg fun m => by positivity
  have h0 : 0 ≤ ∑' m, Real.sqrt (ratio s k m) * (‖a m‖ * ‖b (k - m)‖) :=
    tsum_nonneg fun m => by positivity
  have hsq : (∑' m, Real.sqrt (ratio s k m) * (‖a m‖ * ‖b (k - m)‖)) ^ 2 ≤
      (∑' m, Real.sqrt (ratio s k m) ^ (2 : ℝ)) * ∑' m, (‖a m‖ * ‖b (k - m)‖) ^ (2 : ℝ) := by
    calc (∑' m, Real.sqrt (ratio s k m) * (‖a m‖ * ‖b (k - m)‖)) ^ 2
        ≤ ((∑' m, Real.sqrt (ratio s k m) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑' m, (‖a m‖ * ‖b (k - m)‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ h0 hcs 2
      _ = _ := by
          rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hU : ∑' m, Real.sqrt (ratio s k m) ^ (2 : ℝ) = ∑' m, ratio s k m :=
    tsum_congr fun m => by rw [Real.rpow_two, Real.sq_sqrt (ratio_nonneg s k m)]
  have hV : ∑' m, (‖a m‖ * ‖b (k - m)‖) ^ (2 : ℝ) = ∑' m, ‖a m‖ ^ 2 * ‖b (k - m)‖ ^ 2 :=
    tsum_congr fun m => by rw [Real.rpow_two, mul_pow]
  rw [hU, hV] at hsq
  have hVnn : 0 ≤ ∑' m, ‖a m‖ ^ 2 * ‖b (k - m)‖ ^ 2 := tsum_nonneg fun m => by positivity
  calc ‖convF s a b k‖ ^ 2 ≤ (∑' m, Real.sqrt (ratio s k m) * (‖a m‖ * ‖b (k - m)‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ _ := hsq
    _ ≤ _ := mul_le_mul_of_nonneg_right hrle hVnn

theorem summable_convF_sq (a b : L2 D) : Summable fun k => ‖convF s a b k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (norm_convF_sq_le s a b)
    ((cauchy_sq a b).2.1.mul_left _)

theorem memℓp_convF (a b : L2 D) : Memℓp (convF s a b) 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two]
  exact summable_convF_sq s a b

/-- The convolution product on `ℓ²(ℤ^D; ℂ)`, i.e. the pointwise product on `H^s_mix(𝕋^D)`. -/
def conv (a b : L2 D) : L2 D := ⟨convF s a b, memℓp_convF s a b⟩

theorem conv_apply (a b : L2 D) (k : Fin D → ℤ) : (conv s a b) k = convF s a b k := rfl

/-- The constant `C_s^D` of the product bound. -/
def Cmul (s : ℝ) (D : ℕ) : ℝ := Real.sqrt (cConv s ^ D)

theorem Cmul_nonneg : 0 ≤ Cmul s D := Real.sqrt_nonneg _

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> factors across coordinates and makes $H_{\mathrm{mix}}^s(\mathbb{T}^D)$ a unital commutative Banach algebra under pointwise multiplication.
/-- The product bound on `H^s_mix(𝕋^D)`: `‖F G‖ ≤ C_s^D ‖F‖ ‖G‖`, with `C_s^D = √(cConv s ^ D)`. -/
theorem norm_conv_le (a b : L2 D) : ‖conv s a b‖ ≤ Cmul s D * ‖a‖ * ‖b‖ := by
  have hc0 : 0 ≤ cConv s ^ D := pow_nonneg (cConv_nonneg s) D
  have h : ‖conv s a b‖ ^ 2 ≤ (Cmul s D * ‖a‖ * ‖b‖) ^ 2 := by
    rw [norm_sq_L2]
    calc ∑' k, ‖(conv s a b) k‖ ^ 2 ≤ ∑' k, cConv s ^ D * ∑' m, ‖a m‖ ^ 2 * ‖b (k - m)‖ ^ 2 :=
          (summable_convF_sq s a b).tsum_le_tsum (norm_convF_sq_le s a b)
            ((cauchy_sq a b).2.1.mul_left _)
      _ = cConv s ^ D * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by rw [tsum_mul_left, (cauchy_sq a b).2.2]
      _ = (Cmul s D * ‖a‖ * ‖b‖) ^ 2 := by rw [mul_pow, mul_pow, Cmul, Real.sq_sqrt hc0]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Cmul_nonneg s) (norm_nonneg _)) (norm_nonneg _)) two_ne_zero).mp h

theorem coef_conv (a b : L2 D) (k : Fin D → ℤ) :
    coef s (conv s a b) k = ∑' m, coef s a m * coef s b (k - m) := by
  rw [coef, conv_apply, convF, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (mixWeight_pos s k)).ne', Complex.ofReal_one, one_mul]

/-- The product is pointwise: `(F G)(x) = F(x) G(x)` for every `x ∈ ℝ^D` (Cauchy product over
`ℤ^D`). -/
theorem evC_conv (a b : L2 D) (x : Fin D → ℝ) :
    evC s (conv s a b) x = evC s a x * evC s b x := by
  have hf : Summable fun m => ‖coef s a m * ex m x‖ :=
    (summable_norm_coef s a).congr fun m => by rw [norm_mul, norm_ex, mul_one]
  have hg : Summable fun m => ‖coef s b m * ex m x‖ :=
    (summable_norm_coef s b).congr fun m => by rw [norm_mul, norm_ex, mul_one]
  obtain ⟨-, -, -, h4⟩ := cauchy_group hf hg
  rw [evC_eq, evC_eq, evC_eq, ← h4]
  congr 1; ext k
  rw [coef_conv, ← tsum_mul_right]
  congr 1; ext m
  have : ex k x = ex m x * ex (k - m) x := by rw [← ex_add]; congr 1; abel
  rw [this]; ring

end MixSob
end SurvivalDynamics

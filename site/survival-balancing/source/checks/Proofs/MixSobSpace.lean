import DynStatementsVisits

/-!
# `\ref{lem:mixed-sobolev-properties}`: the space `H^s_mix([0,1]^D)` and Part 1

Print: `spinoff3.tex` at `1e6277d`, L4897–4982 (byte-identical to `56e2f84`, which
`DynStatementsVisits.lean` cites).

**Construction (deliverable 1).**
* `L2 D = ℓ²(ℤ^D; ℂ)` is a real Hilbert space. The coordinate `a_k = √w_k · \hat F_k`, with
  `w_k = ∏_ℓ (1+|k_ℓ|)^{2s}` (`mixWeight`), is an isometry from `H^s_mix(𝕋^D)`
  (`𝕋 = ℝ/2ℤ`) onto `L2 D`.
* `realSub D ⊆ L2 D` is the closed subspace of real-valued elements, those with
  `a_{-k} = conj a_k`.
* `phi s x ∈ realSub D` is the representer of evaluation at `x`, with
  `phi s x k = w_k^{-1/2} · conj(e^{π i k·x})`. So `F(x) = ⟪phi s x, a⟫`.
* `Vsub s D ⊆ realSub D` is the closed subspace of elements vanishing on `[0,1]^D`.
* `Hmix s D := realSub D ⧸ Vsub s D` carries the quotient norm. Its inner product is carried
  over from `(Vsub s D)ᗮ` through `toPerp`, a linear isometry (`norm_toPerp`).

**Bridge (deliverable 2).** `mixNorm_eq_norm`: `mixNorm s D f = ‖g‖` whenever `f = g` on the cube.
`mixNorm_lt_top_iff`: `mixNorm s D f < ∞` iff `f` agrees on the cube with some `g : Hmix s D`.

**Part 1.** See `kernel_eq_prod`, `continuous_kernel`, `separableSpace`, `abs_evalH_le`,
`abs_evalH_sub_le`, and `uniformEquicontinuous_ball`.
-/

open Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

/-! ## Summability over `ℤ^D` -/

/-- A product of absolutely summable one-dimensional families, summed over `ℤ^D`, factors. -/
theorem pi_prod_summable_tsum {R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
    (D : ℕ) : ∀ (g : Fin D → ℤ → R), (∀ l, Summable fun n => ‖g l n‖) →
      (Summable fun k : Fin D → ℤ => ‖∏ l, g l (k l)‖) ∧
      ∑' k : Fin D → ℤ, ∏ l, g l (k l) = ∏ l, ∑' n, g l n := by
  induction D with
  | zero =>
    intro g _
    have h0 : ∀ b : Fin 0 → ℤ, b = fun i => Fin.elim0 i := fun b => funext fun i => Fin.elim0 i
    refine ⟨summable_of_ne_finset_zero (s := {fun i => Fin.elim0 i}) fun b hb =>
      (hb (by rw [Finset.mem_singleton]; exact h0 b)).elim, ?_⟩
    rw [tsum_eq_single (fun i => Fin.elim0 i) (fun b hb => (hb (h0 b)).elim)]
    simp
  | succ D ih =>
    intro g hg
    obtain ⟨hs, ht⟩ := ih (fun l => g l.succ) (fun l => hg l.succ)
    let e := Fin.consEquiv (fun _ : Fin (D + 1) => ℤ)
    have key : ∀ p : ℤ × (Fin D → ℤ),
        ∏ l, g l (e p l) = g 0 p.1 * ∏ l : Fin D, g l.succ (p.2 l) := by
      intro p
      show ∏ l, g l ((Fin.cons p.1 p.2 : Fin (D + 1) → ℤ) l) = _
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    have hn : Summable fun p : ℤ × (Fin D → ℤ) => ‖g 0 p.1 * ∏ l : Fin D, g l.succ (p.2 l)‖ :=
      Summable.mul_norm (f := g 0) (g := fun k : Fin D → ℤ => ∏ l : Fin D, g l.succ (k l)) (hg 0) hs
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      refine hn.congr fun p => ?_
      simp only [Function.comp_apply, key]
    · rw [← e.tsum_eq (fun k => ∏ l, g l (k l)), Fin.prod_univ_succ, ← ht]
      simp_rw [key]
      exact (tsum_mul_tsum_of_summable_norm (hg 0) hs).symm

/-- `∑_{n ∈ ℤ} (1+|n|)^{-b} < ∞` for `b > 1`. -/
theorem summable_one_add_abs_rpow_inv {b : ℝ} (hb : 1 < b) :
    Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ b)⁻¹ := by
  have h : Summable fun n : ℕ => ((1 + |((n : ℤ) : ℝ)|) ^ b)⁻¹ := by
    refine ((Real.summable_one_div_nat_add_rpow 1 b).mpr hb).congr fun n => ?_
    have h1 : |(n : ℝ) + 1| = 1 + |((n : ℤ) : ℝ)| := by
      rw [Int.cast_natCast, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        add_comm]
    rw [h1, one_div]
  refine Summable.of_nat_of_neg h ?_
  refine h.congr fun n => ?_
  simp [abs_neg]

variable (s : ℝ) {D : ℕ}

theorem mixWeight_pos (k : Fin D → ℤ) : 0 < mixWeight s k :=
  Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by positivity) _

theorem mixWeight_neg (k : Fin D → ℤ) : mixWeight s (-k) = mixWeight s k := by
  simp [mixWeight, abs_neg]

/-- One-dimensional factor of `w_k^{-1}`. -/
def winv1 (n : ℤ) : ℝ := ((1 + |(n : ℝ)|) ^ (2 * s))⁻¹

theorem winv1_pos (n : ℤ) : 0 < winv1 s n := by unfold winv1; positivity

theorem summable_winv1 (hs : 1 / 2 < s) : Summable fun n : ℤ => ‖winv1 s n‖ :=
  (summable_one_add_abs_rpow_inv (b := 2 * s) (by linarith)).congr fun n =>
    (Real.norm_of_nonneg (winv1_pos s n).le).symm

theorem mixWeight_inv_eq_prod (k : Fin D → ℤ) : (mixWeight s k)⁻¹ = ∏ l, winv1 s (k l) := by
  rw [mixWeight, ← Finset.prod_inv_distrib]; rfl

/-- `∑_{k ∈ ℤ^D} ∏_ℓ (1+|k_ℓ|)^{-2s} < ∞` for `s > 1/2`. -/
theorem summable_winv (hs : 1 / 2 < s) : Summable fun k : Fin D → ℤ => (mixWeight s k)⁻¹ := by
  refine (pi_prod_summable_tsum D (fun _ n => winv1 s n) fun _ => summable_winv1 s hs).1.congr
    fun k => ?_
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun l _ => (winv1_pos s _).le),
    mixWeight_inv_eq_prod]

theorem tsum_winv_pos (hs : 1 / 2 < s) : 0 < ∑' k : Fin D → ℤ, (mixWeight s k)⁻¹ :=
  (summable_winv s hs).tsum_pos (fun k => (inv_pos.mpr (mixWeight_pos s k)).le) 0
    (inv_pos.mpr (mixWeight_pos s 0))

/-! ## Characters `e^{π i k·x}` -/

/-- `e^{π i k·x}`, written exactly as in `PeriodicMix.eval`. -/
def ex (k : Fin D → ℤ) (x : Fin D → ℝ) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I * ↑(∑ l, (k l : ℝ) * x l))

theorem ex_eq (k : Fin D → ℤ) (x : Fin D → ℝ) :
    ex k x = Complex.exp (↑(Real.pi * ∑ l, (k l : ℝ) * x l) * Complex.I) := by
  rw [ex]; congr 1; push_cast; ring

theorem norm_ex (k : Fin D → ℤ) (x : Fin D → ℝ) : ‖ex k x‖ = 1 := by
  rw [ex_eq]; exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_ex (k : Fin D → ℤ) : Continuous (ex k) := by
  unfold ex; fun_prop

theorem ex_neg (k : Fin D → ℤ) (x : Fin D → ℝ) : ex (-k) x = conj (ex k x) := by
  rw [ex, ex, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg]
  ring

theorem ex_mul_conj (k : Fin D → ℤ) (x y : Fin D → ℝ) : ex k x * conj (ex k y) = ex k (x - y) := by
  rw [← ex_neg, ex, ex, ex, ← Complex.exp_add]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg,
    Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.ofReal_sub]
  ring

/-- `e^{π i k·t} = ∏_ℓ e^{π i k_ℓ t_ℓ}`. -/
theorem ex_eq_prod (k : Fin D → ℤ) (t : Fin D → ℝ) :
    ex k t = ∏ l, Complex.exp (↑Real.pi * Complex.I * ↑((k l : ℝ) * t l)) := by
  rw [ex, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-! ## The ambient real Hilbert space `ℓ²(ℤ^D; ℂ)` -/

variable (D) in
/-- `ℓ²(ℤ^D; ℂ)`, viewed as a real Hilbert space. -/
abbrev L2 := lp (fun _ : Fin D → ℤ => ℂ) 2

theorem norm_sq_L2 (a : L2 D) : ‖a‖ ^ 2 = ∑' k, ‖a k‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a
  simpa [Real.rpow_two] using this

theorem summable_norm_sq_L2 (a : L2 D) : Summable fun k => ‖a k‖ ^ 2 := by
  have := (lp.memℓp a).summable (p := 2) (by norm_num)
  simpa [Real.rpow_two] using this

theorem continuous_coord (k : Fin D → ℤ) : Continuous fun a : L2 D => a k :=
  (continuous_apply k).comp lp.uniformContinuous_coe.continuous

variable (D) in
/-- The real-valued elements: `a_{-k} = conj a_k`. -/
def realSub : Submodule ℝ (L2 D) where
  carrier := {a | ∀ k, a (-k) = conj (a k)}
  add_mem' {a b} ha hb := by
    have ha' : ∀ k, (a : _) (-k) = conj (a k) := ha
    have hb' : ∀ k, (b : _) (-k) = conj (b k) := hb
    intro k
    simp [ha' k, hb' k]
  zero_mem' := by
    intro k
    simp
  smul_mem' c a ha := by
    have ha' : ∀ k, (a : _) (-k) = conj (a k) := ha
    intro k
    simp only [lp.coeFn_smul, Pi.smul_apply, ha' k, Complex.real_smul, map_mul,
      Complex.conj_ofReal]

theorem isClosed_realSub : IsClosed (realSub D : Set (L2 D)) := by
  have : (realSub D : Set (L2 D)) = ⋂ k, {a : L2 D | a (-k) = conj (a k)} := by
    ext a; rw [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun k =>
    isClosed_eq (continuous_coord (-k)) (Complex.continuous_conj.comp (continuous_coord k))

instance : CompleteSpace (realSub D) := isClosed_realSub.completeSpace_coe

/-! ## The evaluation representer `phi s x` -/

/-- `phi_x(k) = w_k^{-1/2} conj(e^{π i k·x})`. -/
def phiFun (x : Fin D → ℝ) (k : Fin D → ℤ) : ℂ :=
  ((Real.sqrt (mixWeight s k))⁻¹ : ℝ) * conj (ex k x)

theorem norm_phiFun (x : Fin D → ℝ) (k : Fin D → ℤ) :
    ‖phiFun s x k‖ = (Real.sqrt (mixWeight s k))⁻¹ := by
  rw [phiFun, norm_mul, Complex.norm_conj, norm_ex, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

theorem norm_phiFun_sq (x : Fin D → ℝ) (k : Fin D → ℤ) :
    ‖phiFun s x k‖ ^ 2 = (mixWeight s k)⁻¹ := by
  rw [norm_phiFun, inv_pow, Real.sq_sqrt (mixWeight_pos s k).le]

theorem continuous_phiFun (k : Fin D → ℤ) : Continuous fun x : Fin D → ℝ => phiFun s x k := by
  unfold phiFun
  exact continuous_const.mul (Complex.continuous_conj.comp (continuous_ex k))

variable [hs : Fact (1 / 2 < s)]

theorem memℓp_phi (x : Fin D → ℝ) : Memℓp (phiFun s x) 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two, norm_phiFun_sq]
  exact summable_winv s hs.out

/-- `phi s x ∈ ℓ²(ℤ^D; ℂ)`. -/
def phi (x : Fin D → ℝ) : L2 D := ⟨phiFun s x, memℓp_phi s x⟩

theorem phi_apply (x : Fin D → ℝ) (k : Fin D → ℤ) : phi s x k = phiFun s x k := rfl

theorem phi_mem (x : Fin D → ℝ) : phi s x ∈ realSub D := by
  show ∀ k, phiFun s x (-k) = conj (phiFun s x k)
  intro k
  simp only [phiFun, mixWeight_neg, ex_neg, map_mul, Complex.conj_ofReal]

/-- `phi s x` as an element of `realSub D`. -/
def psi (x : Fin D → ℝ) : realSub D := ⟨phi s x, phi_mem s x⟩

/-- `⟪phi_x, a⟫ = ∑_k Re(a_k w_k^{-1/2} e^{π i k·x})`. -/
theorem inner_psi (x : Fin D → ℝ) (a : realSub D) :
    ⟪psi s x, a⟫_ℝ = ∑' k, ((a : L2 D) k * conj (phiFun s x k)).re := by
  rw [Submodule.coe_inner, lp.inner_eq_tsum]
  rfl

/-- `k(x, y) = ⟪phi_x, phi_y⟫ = ∑_k w_k^{-1} Re e^{π i k·(x-y)}` on all of `ℝ^D`. -/
theorem inner_psi_psi (x y : Fin D → ℝ) :
    ⟪psi s x, psi s y⟫_ℝ = ∑' k, (((mixWeight s k)⁻¹ : ℝ) * ex k (x - y)).re := by
  rw [inner_psi]
  congr 1; ext k
  show (phiFun s y k * conj (phiFun s x k)).re = _
  simp only [phiFun, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [show (((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ) * conj (ex k y) *
      ((((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ) * ex k x)
      = ((((Real.sqrt (mixWeight s k))⁻¹ * (Real.sqrt (mixWeight s k))⁻¹ : ℝ)) : ℂ) *
        (ex k x * conj (ex k y)) by push_cast; ring, ex_mul_conj, ← mul_inv,
    Real.mul_self_sqrt (mixWeight_pos s k).le]

/-- `‖phi_x‖² = ∑_k w_k^{-1}`. -/
theorem norm_psi_sq (x : Fin D → ℝ) : ‖psi s x‖ ^ 2 = ∑' k : Fin D → ℤ, (mixWeight s k)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq, inner_psi_psi, sub_self]
  congr 1; ext k
  have : ex k (0 : Fin D → ℝ) = 1 := by simp [ex]
  rw [this, mul_one, Complex.ofReal_re]

/-- The kernel `(x, y) ↦ ⟪phi_x, phi_y⟫` is continuous on `ℝ^D × ℝ^D`. -/
theorem continuous_inner_psi :
    Continuous fun p : (Fin D → ℝ) × (Fin D → ℝ) => ⟪psi s p.1, psi s p.2⟫_ℝ := by
  have h : (fun p : (Fin D → ℝ) × (Fin D → ℝ) => ⟪psi s p.1, psi s p.2⟫_ℝ) =
      fun p => ∑' k, ⟪phiFun s p.1 k, phiFun s p.2 k⟫_ℝ := by
    ext p; rw [Submodule.coe_inner, lp.inner_eq_tsum]; rfl
  rw [h]
  refine continuous_tsum (u := fun k => (mixWeight s k)⁻¹) (fun k => ?_) (summable_winv s hs.out)
    (fun k p => ?_)
  · exact ((continuous_phiFun s k).comp continuous_fst).inner
      ((continuous_phiFun s k).comp continuous_snd)
  · calc ‖⟪phiFun s p.1 k, phiFun s p.2 k⟫_ℝ‖ ≤ ‖phiFun s p.1 k‖ * ‖phiFun s p.2 k‖ :=
          norm_inner_le_norm _ _
      _ = (mixWeight s k)⁻¹ := by
          rw [norm_phiFun, norm_phiFun, ← mul_inv, Real.mul_self_sqrt (mixWeight_pos s k).le]

/-- A map into a real inner product space whose Gram function is continuous is continuous. -/
theorem continuous_of_continuous_inner {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ψ : X → E)
    (h : Continuous fun p : X × X => ⟪ψ p.1, ψ p.2⟫_ℝ) : Continuous ψ := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ y, ‖ψ y - ψ x‖ =
      Real.sqrt (⟪ψ y, ψ y⟫_ℝ - 2 * ⟪ψ y, ψ x⟫_ℝ + ⟪ψ x, ψ x⟫_ℝ) := by
    intro y
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  simp_rw [hsq]
  have h1 := (h.comp (continuous_id.prodMk continuous_id)).tendsto x
  have h2 := (h.comp (continuous_id.prodMk (continuous_const (y := x)))).tendsto x
  have h3 := (h1.sub (h2.const_mul 2)).add (tendsto_const_nhds (x := ⟪ψ x, ψ x⟫_ℝ))
  have h0 : ⟪ψ x, ψ x⟫_ℝ - 2 * ⟪ψ x, ψ x⟫_ℝ + ⟪ψ x, ψ x⟫_ℝ = 0 := by ring
  simp only [Function.comp_def, id] at h3
  rw [h0] at h3
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  exact h4

theorem continuous_psi : Continuous (psi s : (Fin D → ℝ) → realSub D) :=
  continuous_of_continuous_inner _ (continuous_inner_psi s)

/-! ## The vanishing subspace and the quotient (deliverable 1) -/

variable (D) in
/-- `I_{[0,1]^D} = {F : F|_{[0,1]^D} ≡ 0}`, inside the real-valued elements. -/
def Vsub : Submodule ℝ (realSub D) where
  carrier := {a | ∀ x ∈ cube D, ⟪psi s x, a⟫_ℝ = 0}
  add_mem' {a b} ha hb x hx := by rw [inner_add_right, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := inner_zero_right _
  smul_mem' c a ha x hx := by rw [real_inner_smul_right, ha x hx, mul_zero]

instance isClosed_Vsub : IsClosed (Vsub s D : Set (realSub D)) := by
  have : (Vsub s D : Set (realSub D)) = ⋂ x ∈ cube D, {a | ⟪psi s x, a⟫_ℝ = 0} := by
    ext a; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_biInter fun x _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

instance : CompleteSpace (Vsub s D) := (isClosed_Vsub s).completeSpace_coe

theorem mem_Vsub {a : realSub D} : a ∈ Vsub s D ↔ ∀ x ∈ cube D, ⟪psi s x, a⟫_ℝ = 0 := Iff.rfl

theorem psi_mem_perp {x : Fin D → ℝ} (hx : x ∈ cube D) : psi s x ∈ (Vsub s D)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [real_inner_comm]
  exact hu x hx

variable (D) in
-- ---- \ref{lem:mixed-sobolev-properties} (definition of the space) ----
--> define $H_{\mathrm{mix}}^s([0,1]^D) := H^s([0,1])^{\otimes D}$ as the restriction to
--> $[0,1]^D$ of the periodic space $H_{\mathrm{mix}}^s(\mathbb{T}^D)$ on
--> $\mathbb{T}^D = (\R / 2\mathbb{Z})^D$ with norm
--> $\|F\|_{H_{\mathrm{mix}}^s(\mathbb{T}^D)}^2 := \sum_{k \in \mathbb{Z}^D} \prod_{\ell=1}^D (1 + |k_\ell|)^{2s} |\hat F_k|^2$
--> and quotient norm $\|f\|_{H_{\mathrm{mix}}^s([0,1]^D)} := \inf\{\|F\|_{H_{\mathrm{mix}}^s(\mathbb{T}^D)} : F|_{[0,1]^D} = f\}$.
/-- `H^s_mix([0,1]^D)`: the quotient of the (real-valued) periodic space by the closed subspace of
elements vanishing on the cube, with the quotient norm. -/
def Hmix : Type := realSub D ⧸ Vsub s D

instance : NormedAddCommGroup (Hmix s D) :=
  inferInstanceAs (NormedAddCommGroup (realSub D ⧸ Vsub s D))

instance : NormedSpace ℝ (Hmix s D) := inferInstanceAs (NormedSpace ℝ (realSub D ⧸ Vsub s D))

instance : CompleteSpace (Hmix s D) := inferInstanceAs (CompleteSpace (realSub D ⧸ Vsub s D))

/-- The quotient map `F ↦ F|_{[0,1]^D}`. -/
def mkH : realSub D →ₗ[ℝ] Hmix s D := (Vsub s D).mkQ

theorem mkH_surjective : Function.Surjective (mkH s : realSub D → Hmix s D) :=
  Submodule.Quotient.mk_surjective (Vsub s D)

theorem mkH_eq_iff {a b : realSub D} : mkH s a = mkH s b ↔ a - b ∈ Vsub s D :=
  Submodule.Quotient.eq (Vsub s D)

/-- The quotient norm is `inf_{v ∈ I} ‖a - v‖`, which is `infDist a I`. -/
theorem norm_mkH (a : realSub D) : ‖mkH s a‖ = Metric.infDist a (Vsub s D) :=
  QuotientAddGroup.norm_mk (S := (Vsub s D).toAddSubgroup) a

theorem norm_mkH_le (a : realSub D) : ‖mkH s a‖ ≤ ‖a‖ :=
  Submodule.Quotient.norm_mk_le (Vsub s D) a

/-- The isometry `H^s_mix([0,1]^D) → I_{[0,1]^D}ᗮ`, which is the minimal-norm extension. -/
def toPerp : Hmix s D →ₗ[ℝ] (Vsub s D)ᗮ :=
  (Vsub s D).liftQ ((Vsub s D)ᗮ.orthogonalProjectionOnto : realSub D →ₗ[ℝ] (Vsub s D)ᗮ) (by
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal _ hv)

theorem toPerp_mkH (a : realSub D) :
    ((toPerp s (mkH s a) : realSub D)) = a - (Vsub s D).starProjection a := by
  show (((Vsub s D).liftQ ((Vsub s D)ᗮ.orthogonalProjectionOnto : realSub D →ₗ[ℝ] (Vsub s D)ᗮ)
    _ (Submodule.Quotient.mk a) : (Vsub s D)ᗮ) : realSub D) = _
  rw [Submodule.liftQ_apply, ContinuousLinearMap.coe_coe,
    ← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val]

theorem norm_toPerp (g : Hmix s D) : ‖toPerp s g‖ = ‖g‖ := by
  obtain ⟨a, rfl⟩ := mkH_surjective s g
  show ‖(toPerp s (mkH s a) : realSub D)‖ = _
  rw [toPerp_mkH, norm_mkH, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]

theorem mkH_toPerp (g : Hmix s D) : mkH s (toPerp s g : realSub D) = g := by
  obtain ⟨a, rfl⟩ := mkH_surjective s g
  rw [toPerp_mkH, mkH_eq_iff]
  simp

theorem toPerp_mkH_of_mem {b : realSub D} (hb : b ∈ (Vsub s D)ᗮ) :
    (toPerp s (mkH s b) : realSub D) = b := by
  rw [toPerp_mkH]
  have : (Vsub s D).starProjection b = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]; exact hb
  rw [this, sub_zero]

/-- The inner product on `H^s_mix([0,1]^D)`, carried over from `I_{[0,1]^D}ᗮ`. Its norm is
the quotient norm (`norm_toPerp`). -/
instance instInnerProductSpace : InnerProductSpace ℝ (Hmix s D) where
  toNormedSpace := inferInstance
  inner f g := ⟪toPerp s f, toPerp s g⟫_ℝ
  norm_sq_eq_re_inner f := by
    rw [RCLike.re_to_real, real_inner_self_eq_norm_sq, norm_toPerp]
  conj_inner_symm f g := by
    simp only [conj_trivial]; exact real_inner_comm _ _
  add_left f g h := by
    simp only [map_add, inner_add_left]
  smul_left f g r := by
    simp only [map_smul, real_inner_smul_left, conj_trivial]

theorem inner_def (f g : Hmix s D) : ⟪f, g⟫_ℝ = ⟪toPerp s f, toPerp s g⟫_ℝ := rfl

/-- Deliverable 1: `H^s_mix([0,1]^D) = realSub D ⧸ I_{[0,1]^D}` is a real Hilbert space. Its norm
is the quotient norm `‖[a]‖ = infDist a I_{[0,1]^D} = inf_{v ∈ I} ‖a - v‖`. -/
theorem hilbert_quotient :
    Hmix s D = (realSub D ⧸ Vsub s D) ∧ CompleteSpace (Hmix s D) ∧
      ∀ a : realSub D, ‖mkH s a‖ = Metric.infDist a (Vsub s D) ∧
        ‖mkH s a‖ ^ 2 = ⟪mkH s a, mkH s a⟫_ℝ :=
  ⟨rfl, inferInstance, fun a => ⟨norm_mkH s a, (real_inner_self_eq_norm_sq _).symm⟩⟩

/-! ## Evaluation and the reproducing kernel -/

/-- `g(x)`: the value at `x` of the minimal-norm extension of `g`. On the cube it is the
common value of every extension (`evalH_mk`). -/
def evalH (g : Hmix s D) (x : Fin D → ℝ) : ℝ := ⟪psi s x, (toPerp s g : realSub D)⟫_ℝ

theorem inner_psi_eq_of_mk_eq {a b : realSub D}
    (h : mkH s a = mkH s b) {x : Fin D → ℝ}
    (hx : x ∈ cube D) : ⟪psi s x, a⟫_ℝ = ⟪psi s x, b⟫_ℝ := by
  rw [mkH_eq_iff s] at h
  have := h x hx
  rw [inner_sub_right] at this
  linarith

theorem evalH_mk (a : realSub D) {x : Fin D → ℝ} (hx : x ∈ cube D) :
    evalH s (mkH s a) x = ⟪psi s x, a⟫_ℝ :=
  inner_psi_eq_of_mk_eq s (mkH_toPerp s _) hx

/-- The kernel section `k_x = [phi_x] ∈ H^s_mix([0,1]^D)`. -/
def kH (x : Fin D → ℝ) : Hmix s D := mkH s (psi s x)

theorem toPerp_kH {x : Fin D → ℝ} (hx : x ∈ cube D) : (toPerp s (kH s x) : realSub D) = psi s x :=
  toPerp_mkH_of_mem s (psi_mem_perp s hx)

/-- Reproducing property: `g(x) = ⟪g, k_x⟫` for `x ∈ [0,1]^D`. -/
theorem inner_kH {x : Fin D → ℝ} (hx : x ∈ cube D) (g : Hmix s D) :
    ⟪g, kH s x⟫_ℝ = evalH s g x := by
  rw [inner_def, Submodule.coe_inner, toPerp_kH s hx, real_inner_comm]; rfl

theorem kernel_eq_inner_psi {x y : Fin D → ℝ} (hx : x ∈ cube D) (hy : y ∈ cube D) :
    ⟪kH s x, kH s y⟫_ℝ = ⟪psi s x, psi s y⟫_ℝ := by
  rw [inner_def, Submodule.coe_inner, toPerp_kH s hx, toPerp_kH s hy]

theorem norm_kH {x : Fin D → ℝ} (hx : x ∈ cube D) :
    ‖kH s x‖ = Real.sqrt (∑' k : Fin D → ℤ, (mixWeight s k)⁻¹) := by
  rw [← norm_toPerp, ← norm_psi_sq, Real.sqrt_sq (norm_nonneg _)]
  show ‖(toPerp s (kH s x) : realSub D)‖ = _
  rw [toPerp_kH s hx]

/-- Elements of `H^s_mix([0,1]^D)` are determined by their values on the cube. -/
theorem eq_zero_of_evalH {g : Hmix s D} (h : ∀ x ∈ cube D, evalH s g x = 0) : g = 0 := by
  have hV : (toPerp s g : realSub D) ∈ Vsub s D := h
  have h0 : ⟪(toPerp s g : realSub D), (toPerp s g : realSub D)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hV (toPerp s g).2
  rw [inner_self_eq_zero] at h0
  rw [← mkH_toPerp s g, h0, map_zero]

theorem continuous_kH : Continuous (kH s : (Fin D → ℝ) → Hmix s D) := by
  have hq : Continuous (mkH s : realSub D → Hmix s D) :=
    AddMonoidHomClass.continuous_of_bound (mkH s) 1 fun a => by
      rw [one_mul]; exact norm_mkH_le s a
  exact hq.comp (continuous_psi s)

theorem continuous_evalH (g : Hmix s D) : Continuous (evalH s g) :=
  (continuous_psi s).inner continuous_const

/-! ## Deliverable 2: the bridge to `mixNorm` -/

/-- `AM–GM`: `‖c‖ ≤ (w⁻¹ + w‖c‖²)/2`. -/
theorem norm_le_amgm (c : ℂ) {w : ℝ} (hw : 0 < w) : ‖c‖ ≤ (w⁻¹ + w * ‖c‖ ^ 2) / 2 := by
  have key : w⁻¹ + w * ‖c‖ ^ 2 - 2 * ‖c‖ = w⁻¹ * (1 - w * ‖c‖) ^ 2 := by
    field_simp; ring
  nlinarith [mul_nonneg (inv_nonneg.2 hw.le) (sq_nonneg (1 - w * ‖c‖))]

theorem memℓp_ofPeriodic (F : PeriodicMix s D) :
    Memℓp (fun k => ((Real.sqrt (mixWeight s k) : ℝ) : ℂ) * F.coeff k) 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two]
  refine F.finite.congr fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (mixWeight_pos s k).le]

/-- `F ↦ (√w_k \hat F_k)_k`, the isometry `H^s_mix(𝕋^D) → ℓ²`. -/
def ofPeriodic (F : PeriodicMix s D) : realSub D :=
  ⟨⟨_, memℓp_ofPeriodic s F⟩, by
    show ∀ k, _
    intro k
    simp only [mixWeight_neg, F.real k, map_mul, Complex.conj_ofReal]⟩

theorem ofPeriodic_apply (F : PeriodicMix s D) (k : Fin D → ℤ) :
    (ofPeriodic s F : L2 D) k = ((Real.sqrt (mixWeight s k) : ℝ) : ℂ) * F.coeff k := rfl

theorem norm_ofPeriodic_sq (F : PeriodicMix s D) : ‖ofPeriodic s F‖ ^ 2 = F.normSq := by
  show ‖(ofPeriodic s F : L2 D)‖ ^ 2 = _
  rw [norm_sq_L2, PeriodicMix.normSq]
  congr 1; ext k
  rw [ofPeriodic_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (mixWeight_pos s k).le]

theorem eval_ofPeriodic (F : PeriodicMix s D) (x : Fin D → ℝ) :
    F.eval x = ⟪psi s x, ofPeriodic s F⟫_ℝ := by
  rw [inner_psi, PeriodicMix.eval]
  have hterm : ∀ k, (ofPeriodic s F : L2 D) k * conj (phiFun s x k) = F.coeff k * ex k x := by
    intro k
    rw [ofPeriodic_apply, phiFun, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    have hw := (Real.sqrt_pos.mpr (mixWeight_pos s k)).ne'
    have : ((Real.sqrt (mixWeight s k) : ℝ) : ℂ) * (((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hw, Complex.ofReal_one]
    calc ((Real.sqrt (mixWeight s k) : ℝ) : ℂ) * F.coeff k *
          ((((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ) * ex k x)
        = (((Real.sqrt (mixWeight s k) : ℝ) : ℂ) * (((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ)) *
            (F.coeff k * ex k x) := by ring
      _ = F.coeff k * ex k x := by rw [this, one_mul]
  simp_rw [hterm]
  change (∑' k, F.coeff k * ex k x).re = _
  have hsum : Summable fun k => F.coeff k * ex k x := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      (((summable_winv s hs.out).add F.finite).div_const 2)
    rw [norm_mul, norm_ex, mul_one]
    exact norm_le_amgm _ (mixWeight_pos s k)
  rw [Complex.re_tsum hsum]

theorem summable_toPeriodic (a : realSub D) :
    Summable fun k => mixWeight s k * ‖(((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ) *
      (a : L2 D) k‖ ^ 2 := by
  refine (summable_norm_sq_L2 (a : L2 D)).congr fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (mixWeight_pos s k).le, ← mul_assoc,
    mul_inv_cancel₀ (mixWeight_pos s k).ne', one_mul]

/-- `a ↦ (w_k^{-1/2} a_k)_k`, the inverse isometry `ℓ² → H^s_mix(𝕋^D)`. -/
def toPeriodic (a : realSub D) : PeriodicMix s D where
  coeff k := (((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ) * (a : L2 D) k
  finite := summable_toPeriodic s a
  real k := by
    have ha : (a : L2 D) (-k) = conj ((a : L2 D) k) := a.2 k
    rw [mixWeight_neg, ha, map_mul, Complex.conj_ofReal]

theorem ofPeriodic_toPeriodic (a : realSub D) : ofPeriodic s (toPeriodic s a) = a := by
  apply Subtype.ext; apply lp.ext; funext k
  show ((Real.sqrt (mixWeight s k) : ℝ) : ℂ) *
    ((((Real.sqrt (mixWeight s k))⁻¹ : ℝ) : ℂ) * (a : L2 D) k) = (a : L2 D) k
  rw [← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (mixWeight_pos s k)).ne', Complex.ofReal_one, one_mul]

-- ---- \ref{lem:mixed-sobolev-properties} (quotient norm; bridge to `mixNorm`) ----
--> and quotient norm $\|f\|_{H_{\mathrm{mix}}^s([0,1]^D)} := \inf\{\|F\|_{H_{\mathrm{mix}}^s(\mathbb{T}^D)} : F|_{[0,1]^D} = f\}$.
/-- Deliverable 2: the norm of `H^s_mix([0,1]^D)` is `mixNorm` from `DynStatementsVisits`.
If `f` agrees with `g` on the cube, then `mixNorm s D f = ‖g‖`. -/
theorem mixNorm_eq_norm (g : Hmix s D) (f : (Fin D → ℝ) → ℝ)
    (hf : ∀ x ∈ cube D, f x = evalH s g x) : mixNorm s D f = ENNReal.ofReal ‖g‖ := by
  apply le_antisymm
  · set a : realSub D := (toPerp s g : realSub D)
    have hagree : ∀ x ∈ cube D, (toPeriodic s a).eval x = f x := by
      intro x hx
      rw [eval_ofPeriodic, ofPeriodic_toPeriodic, hf x hx]; rfl
    refine (iInf₂_le (toPeriodic s a) hagree).trans (le_of_eq ?_)
    congr 1
    rw [← norm_ofPeriodic_sq, ofPeriodic_toPeriodic, Real.sqrt_sq (norm_nonneg _)]
    exact norm_toPerp s g
  · refine le_iInf₂ fun F hF => ENNReal.ofReal_le_ofReal ?_
    have hmk : mkH s (ofPeriodic s F) = g := by
      conv_rhs => rw [← mkH_toPerp s g]
      rw [mkH_eq_iff s]
      intro x hx
      rw [inner_sub_right, ← eval_ofPeriodic, hF x hx, hf x hx]
      simp [evalH]
    rw [← hmk, ← norm_ofPeriodic_sq, Real.sqrt_sq (norm_nonneg _)]
    exact norm_mkH_le s _

/-- `mixNorm s D f < ∞` exactly when `f` agrees on the cube with an element of
`H^s_mix([0,1]^D)`. -/
theorem mixNorm_lt_top_iff (f : (Fin D → ℝ) → ℝ) :
    mixNorm s D f < ⊤ ↔ ∃ g : Hmix s D, ∀ x ∈ cube D, f x = evalH s g x := by
  constructor
  · intro h
    simp only [mixNorm, iInf_lt_iff] at h
    obtain ⟨F, hF, -⟩ := h
    refine ⟨mkH s (ofPeriodic s F), fun x hx => ?_⟩
    rw [evalH_mk s _ hx, ← eval_ofPeriodic, hF x hx]
  · rintro ⟨g, hg⟩
    rw [mixNorm_eq_norm s g f hg]
    exact ENNReal.ofReal_lt_top

/-! ## Part 1 -/

/-- The one-dimensional periodic kernel `K_1(u, u') = ∑_{k ∈ ℤ} (1 + |k|)^{-2s} e^{π i k(u - u')}`. -/
def K1 (u u' : ℝ) : ℂ :=
  ∑' k : ℤ, ((winv1 s k : ℝ) : ℂ) * Complex.exp (↑Real.pi * Complex.I * ↑((k : ℝ) * (u - u')))

theorem summable_K1_terms (u u' : ℝ) :
    Summable fun k : ℤ => ‖((winv1 s k : ℝ) : ℂ) *
      Complex.exp (↑Real.pi * Complex.I * ↑((k : ℝ) * (u - u')))‖ := by
  refine (summable_winv1 s hs.out).congr fun k => ?_
  rw [norm_mul, Complex.norm_real]
  have : ‖Complex.exp (↑Real.pi * Complex.I * ↑((k : ℝ) * (u - u')))‖ = 1 := by
    rw [show (↑Real.pi * Complex.I * ↑((k : ℝ) * (u - u')) : ℂ)
        = ↑(Real.pi * ((k : ℝ) * (u - u'))) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this, mul_one]

/-- `K_1` is real: `conj K_1 = K_1` (reindex `k ↦ -k`). -/
theorem conj_K1 (u u' : ℝ) : conj (K1 s u u') = K1 s u u' := by
  rw [K1, Complex.conj_tsum]
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1; ext k
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [Equiv.neg_apply, winv1, Int.cast_neg, abs_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  push_cast; ring

theorem K1_im (u u' : ℝ) : (K1 s u u').im = 0 := Complex.conj_eq_iff_im.mp (conj_K1 s u u')

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> \item \emph{(Continuous kernel and equicontinuity.)}
--> $H_{\mathrm{mix}}^s([0,1]^D)$ is a separable RKHS with continuous bounded product kernel $k_{s,D}(x, x') = \prod_{\ell=1}^D k_{s,1}(x_\ell, x'_\ell)$, and its bounded balls are uniformly bounded and equicontinuous on $[0,1]^D$.

/-- Part 1, product kernel: for `x, x' ∈ [0,1]^D`,
`k_{s,D}(x, x') = ⟪k_x, k_{x'}⟫ = ∏_ℓ k_{s,1}(x_ℓ, x'_ℓ)`, where `k_{s,1} = K_1|_{[0,1]^2}`. -/
theorem kernel_eq_prod {x y : Fin D → ℝ} (hx : x ∈ cube D) (hy : y ∈ cube D) :
    ((⟪kH s x, kH s y⟫_ℝ : ℝ) : ℂ) = ∏ l, K1 s (x l) (y l) := by
  set g : Fin D → ℤ → ℂ := fun l n => ((winv1 s n : ℝ) : ℂ) *
    Complex.exp (↑Real.pi * Complex.I * ↑((n : ℝ) * (x l - y l))) with hg
  have hterm : ∀ k : Fin D → ℤ, (((mixWeight s k)⁻¹ : ℝ) : ℂ) * ex k (x - y) = ∏ l, g l (k l) := by
    intro k
    rw [mixWeight_inv_eq_prod, ex_eq_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    rfl
  obtain ⟨-, htsum⟩ := pi_prod_summable_tsum D g fun l => summable_K1_terms s (x l) (y l)
  have hprod : ∏ l, K1 s (x l) (y l) = ∑' k : Fin D → ℤ,
      (((mixWeight s k)⁻¹ : ℝ) : ℂ) * ex k (x - y) := by
    simp_rw [hterm, htsum]; rfl
  have hsum : Summable fun k : Fin D → ℤ => (((mixWeight s k)⁻¹ : ℝ) : ℂ) * ex k (x - y) := by
    refine Summable.of_norm ((summable_winv s hs.out).congr fun k => ?_)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le)]
  have hreal : (∏ l, K1 s (x l) (y l)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => conj_K1 s _ _
  rw [kernel_eq_inner_psi s hx hy, inner_psi_psi, ← Complex.re_tsum hsum, ← hprod]
  exact Complex.ext (by simp) (by simp [hreal])

/-- Part 1, continuity: the kernel `(x, x') ↦ ⟪k_x, k_{x'}⟫` is continuous on `[0,1]^D × [0,1]^D`. -/
theorem continuous_kernel :
    Continuous fun p : cube D × cube D => ⟪kH s (p.1 : Fin D → ℝ), kH s (p.2 : Fin D → ℝ)⟫_ℝ := by
  have hc : Continuous fun p : cube D × cube D => ((p.1 : Fin D → ℝ), (p.2 : Fin D → ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_inner_psi s).comp hc).congr fun p =>
    (kernel_eq_inner_psi s p.1.2 p.2.2).symm

/-- Part 1, boundedness: `k_{s,D}(x, x) = ∑_k w_k^{-1} =: κ²` for every `x ∈ [0,1]^D`. -/
theorem kernel_diag {x : Fin D → ℝ} (hx : x ∈ cube D) :
    ⟪kH s x, kH s x⟫_ℝ = ∑' k : Fin D → ℤ, (mixWeight s k)⁻¹ := by
  rw [kernel_eq_inner_psi s hx hx, real_inner_self_eq_norm_sq, norm_psi_sq]

/-- `κ = (∑_k w_k^{-1})^{1/2}`. -/
def kappa (s : ℝ) (D : ℕ) : ℝ := Real.sqrt (∑' k : Fin D → ℤ, (mixWeight s k)⁻¹)

theorem kappa_pos : 0 < kappa s D := Real.sqrt_pos.mpr (tsum_winv_pos s hs.out)

/-- Part 1, separability. -/
theorem separableSpace : TopologicalSpace.SeparableSpace (Hmix s D) := by
  have hrange : TopologicalSpace.IsSeparable
      (Set.range fun x : cube D => kH s (x : Fin D → ℝ)) :=
    TopologicalSpace.isSeparable_range ((continuous_kH s).comp continuous_subtype_val)
  set W : Submodule ℝ (Hmix s D) := Submodule.span ℝ (Set.range fun x : cube D => kH s (x : Fin D → ℝ))
  have hW : TopologicalSpace.IsSeparable (W : Set (Hmix s D)) := hrange.span
  have hperp : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    apply eq_zero_of_evalH s
    intro x hx
    rw [← inner_kH s hx, real_inner_comm]
    exact (Submodule.mem_orthogonal W g).mp hg _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  have htop : W.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hperp
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have : (Set.univ : Set (Hmix s D)) = closure (W : Set (Hmix s D)) := by
    rw [← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]
  rw [this]
  exact TopologicalSpace.isSeparable_closure.mpr hW

/-- Part 1, the printed Lipschitz-type bound:
`|f(x) - f(y)| ≤ ‖f‖ {k(x,x) + k(y,y) - 2k(x,y)}^{1/2}` on `[0,1]^D`. -/
theorem abs_evalH_sub_le (g : Hmix s D) {x y : Fin D → ℝ} (hx : x ∈ cube D) (hy : y ∈ cube D) :
    |evalH s g x - evalH s g y| ≤
      ‖g‖ * Real.sqrt (⟪kH s x, kH s x⟫_ℝ + ⟪kH s y, kH s y⟫_ℝ - 2 * ⟪kH s x, kH s y⟫_ℝ) := by
  have hn : ‖kH s x - kH s y‖ =
      Real.sqrt (⟪kH s x, kH s x⟫_ℝ + ⟪kH s y, kH s y⟫_ℝ - 2 * ⟪kH s x, kH s y⟫_ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    congr 1; ring
  rw [← hn, ← inner_kH s hx, ← inner_kH s hy, ← inner_sub_right]
  exact abs_real_inner_le_norm _ _

/-- Part 1, uniform boundedness: `|f(x)| ≤ κ ‖f‖` on `[0,1]^D`. -/
theorem abs_evalH_le (g : Hmix s D) {x : Fin D → ℝ} (hx : x ∈ cube D) :
    |evalH s g x| ≤ kappa s D * ‖g‖ := by
  rw [← inner_kH s hx]
  calc |⟪g, kH s x⟫_ℝ| ≤ ‖g‖ * ‖kH s x‖ := abs_real_inner_le_norm _ _
    _ = kappa s D * ‖g‖ := by rw [norm_kH s hx, kappa, mul_comm]

/-- Part 1, equicontinuity: each ball `{‖f‖ ≤ R}` is uniformly equicontinuous on `[0,1]^D`
(hence equicontinuous). -/
theorem uniformEquicontinuous_ball (R : ℝ) :
    UniformEquicontinuous fun (g : {g : Hmix s D // ‖g‖ ≤ R}) (x : cube D) =>
      evalH s (g : Hmix s D) (x : Fin D → ℝ) := by
  have hcpt : CompactSpace (cube D) :=
    isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_Icc)
  have huc : UniformContinuous fun x : cube D => kH s (x : Fin D → ℝ) :=
    CompactSpace.uniformContinuous_of_continuous ((continuous_kH s).comp continuous_subtype_val)
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hR1 : 0 < |R| + 1 := by positivity
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.mp huc (ε / (|R| + 1)) (div_pos hε hR1)
  refine ⟨δ, hδ, fun x y hxy g => ?_⟩
  have hk : dist (kH s (x : Fin D → ℝ)) (kH s (y : Fin D → ℝ)) < ε / (|R| + 1) := hδε hxy
  rw [dist_eq_norm] at hk
  have heq : dist (evalH s (g : Hmix s D) (x : Fin D → ℝ)) (evalH s (g : Hmix s D) (y : Fin D → ℝ)) =
      |⟪(g : Hmix s D), kH s (x : Fin D → ℝ) - kH s (y : Fin D → ℝ)⟫_ℝ| := by
    rw [Real.dist_eq, inner_sub_right, inner_kH s x.2, inner_kH s y.2]
  show dist (evalH s (g : Hmix s D) (x : Fin D → ℝ)) (evalH s (g : Hmix s D) (y : Fin D → ℝ)) < ε
  rw [heq]
  have hg : ‖(g : Hmix s D)‖ ≤ |R| + 1 := g.2.trans (by linarith [le_abs_self R])
  calc |⟪(g : Hmix s D), kH s (x : Fin D → ℝ) - kH s (y : Fin D → ℝ)⟫_ℝ|
      ≤ ‖(g : Hmix s D)‖ * ‖kH s (x : Fin D → ℝ) - kH s (y : Fin D → ℝ)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (|R| + 1) * ‖kH s (x : Fin D → ℝ) - kH s (y : Fin D → ℝ)‖ :=
        mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ < (|R| + 1) * (ε / (|R| + 1)) := mul_lt_mul_of_pos_left hk hR1
    _ = ε := mul_div_cancel₀ ε hR1.ne'

theorem equicontinuous_ball (R : ℝ) :
    Equicontinuous fun (g : {g : Hmix s D // ‖g‖ ≤ R}) (x : cube D) =>
      evalH s (g : Hmix s D) (x : Fin D → ℝ) :=
  (uniformEquicontinuous_ball s R).equicontinuous

end MixSob
end SurvivalDynamics

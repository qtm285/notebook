import MixSobParseval
import MixSobCount

/-!
# Part 3 (first half) of `\ref{lem:mixed-sobolev-properties}`: eigenvalues and effective dimension

**Objects.**
* `Sig`: the Lebesgue covariance operator `Σ_{0,D}` of `H^s_mix([0,1]^D)` on `[0,1]^D`,
  defined by `⟪Σ f, g⟫ = ∫_{[0,1]^D} f g`.
* `Aop η = Σ (Σ + η I)^{-1}`. The inverse of `Σ + η I` comes from Lax–Milgram (coercivity).
* `effDim η = tr{Σ(Σ + η I)^{-1}}`. It is the trace of the positive operator `Aop η`, taken as the
  supremum of `∑_i ⟪A v_i, v_i⟫` over finite orthonormal families. For positive operators this
  is the trace.
* `eigLam j`: the `j`-th eigenvalue (`j ≥ 1`) of `Σ_{0,D}`, given by the Courant–Fischer min–max
  value `inf_{v_1,…,v_{j-1}} sup{⟪Σ x, x⟫ : ‖x‖ ≤ 1, x ⊥ v_i}`. For a compact positive
  self-adjoint operator this is the `j`-th eigenvalue counted with multiplicity. Mathlib has no
  spectral theorem for compact operators, so the min–max value is the definition used here.

**The torus-to-cube transfer, which the print leaves implicit.** The print cites Kühn–Sickel–Ullrich
Thm 4.3, a statement on the torus, for the cube operator `Σ_{0,D}`. Here the transfer goes through
the minimal-norm extension `toPerp`. By `integral_cube_sq_le`,
`⟪Σ f, f⟫ ≤ 2^D ∑_k w_k^{-1} |a_k(f)|²`. Then every `f` orthogonal to the coordinate functionals
`a_k` with `w_k^{-1} > t` has `⟪Σ f, f⟫ ≤ 2^D t ‖f‖²` (`covForm_le_of_perp`). The torus count is the
hyperbolic-cross bound `Hsum_bound`, which is proved, so the KSU premise is not needed.
-/

open MeasureTheory Filter Topology Set InnerProductSpace Classical
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)] (D : ℕ)

/-! ## Linearity of evaluation -/

theorem evalH_add (f g : Hmix s D) (x : Fin D → ℝ) :
    evalH s (f + g) x = evalH s f x + evalH s g x := by
  simp only [evalH, map_add, Submodule.coe_add, inner_add_right]

theorem evalH_smul (c : ℝ) (f : Hmix s D) (x : Fin D → ℝ) :
    evalH s (c • f) x = c * evalH s f x := by
  simp only [evalH, map_smul, Submodule.coe_smul, real_inner_smul_right]

theorem integrableOn_cube (f g : Hmix s D) :
    IntegrableOn (fun x => evalH s f x * evalH s g x) (cube D) :=
  ((continuous_evalH s f).mul (continuous_evalH s g)).continuousOn.integrableOn_compact isCompact_cube

/-! ## The covariance form and operator -/

/-- `(f, g) ↦ ∫_{[0,1]^D} f g`. -/
def covForm (f g : Hmix s D) : ℝ := ∫ x in cube D, evalH s f x * evalH s g x

theorem covForm_symm (f g : Hmix s D) : covForm s D f g = covForm s D g f := by
  simp only [covForm, mul_comm]

theorem covForm_self_nonneg (f : Hmix s D) : 0 ≤ covForm s D f f :=
  setIntegral_nonneg measurableSet_cube fun _ _ => mul_self_nonneg _

theorem covForm_add_left (f₁ f₂ g : Hmix s D) :
    covForm s D (f₁ + f₂) g = covForm s D f₁ g + covForm s D f₂ g := by
  simp only [covForm, evalH_add, add_mul]
  exact integral_add (integrableOn_cube s D f₁ g) (integrableOn_cube s D f₂ g)

theorem covForm_smul_left (c : ℝ) (f g : Hmix s D) :
    covForm s D (c • f) g = c * covForm s D f g := by
  simp only [covForm, evalH_smul, mul_assoc]
  exact integral_const_mul c _

theorem volume_cube_lt_top : (volume : Measure (Fin D → ℝ)) (cube D) < ⊤ :=
  isCompact_cube.measure_lt_top

theorem abs_covForm_le (f g : Hmix s D) :
    ‖covForm s D f g‖ ≤ kappa s D ^ 2 * (volume : Measure (Fin D → ℝ)).real (cube D) * ‖f‖ * ‖g‖ := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => evalH s f x * evalH s g x)
    (C := kappa s D * ‖f‖ * (kappa s D * ‖g‖)) (volume_cube_lt_top D) (fun x hx => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_evalH_le s f hx) (abs_evalH_le s g hx) (abs_nonneg _)
        (by have := kappa_pos s (D := D); positivity))
  refine hb.trans (le_of_eq ?_)
  ring

/-- The covariance form as a continuous bilinear map. -/
def covB : Hmix s D →L[ℝ] Hmix s D →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (covForm s D) (covForm_add_left s D) (fun c f g => by
      rw [covForm_smul_left, smul_eq_mul])
    (fun f g₁ g₂ => by rw [covForm_symm, covForm_add_left, covForm_symm s D g₁, covForm_symm s D g₂])
    (fun c f g => by rw [covForm_symm, covForm_smul_left, covForm_symm, smul_eq_mul])).mkContinuous₂
    (kappa s D ^ 2 * (volume : Measure (Fin D → ℝ)).real (cube D)) (abs_covForm_le s D)

theorem covB_apply (f g : Hmix s D) : covB s D f g = covForm s D f g := rfl

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> The Lebesgue covariance operator $\Sigma_{0,D}$ of $H_{\mathrm{mix}}^s([0,1]^D)$ on $[0,1]^D$
/-- The Lebesgue covariance operator `Σ_{0,D}`: `⟪Σ f, g⟫ = ∫_{[0,1]^D} f g`. -/
def Sig : Hmix s D →L[ℝ] Hmix s D := continuousLinearMapOfBilin (covB s D)

theorem inner_Sig (f g : Hmix s D) : ⟪Sig s D f, g⟫_ℝ = covForm s D f g :=
  continuousLinearMapOfBilin_apply (covB s D) f g

theorem Sig_symm (f g : Hmix s D) : ⟪Sig s D f, g⟫_ℝ = ⟪f, Sig s D g⟫_ℝ := by
  rw [inner_Sig, real_inner_comm, inner_Sig, covForm_symm]

theorem inner_Sig_self_nonneg (f : Hmix s D) : 0 ≤ ⟪Sig s D f, f⟫_ℝ := by
  rw [inner_Sig]; exact covForm_self_nonneg s D f

/-! ## The resolvent and `A = Σ(Σ + η)^{-1}` -/

variable {η : ℝ} (hη : 0 < η)

/-- `(f, g) ↦ ⟪(Σ + η) f, g⟫`. -/
def shiftB (η : ℝ) : Hmix s D →L[ℝ] Hmix s D →L[ℝ] ℝ :=
  covB s D + η • ((LinearMap.mk₂ ℝ (fun f g : Hmix s D => ⟪f, g⟫_ℝ)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun _ _ _ => inner_add_right _ _ _) (fun _ _ _ => real_inner_smul_right _ _ _)).mkContinuous₂ 1
    (fun f g => by rw [Real.norm_eq_abs, one_mul]; exact abs_real_inner_le_norm f g))

theorem shiftB_apply (f g : Hmix s D) :
    shiftB s D η f g = covForm s D f g + η * ⟪f, g⟫_ℝ := rfl

include hη in
theorem isCoercive_shiftB : IsCoercive (shiftB s D η) :=
  ⟨η, hη, fun u => by
    rw [shiftB_apply, real_inner_self_eq_norm_mul_norm]
    have := covForm_self_nonneg s D u
    nlinarith⟩

/-- `(Σ + η)` as a continuous linear equivalence (Lax–Milgram). -/
def shiftEquiv : Hmix s D ≃L[ℝ] Hmix s D := (isCoercive_shiftB s D hη).continuousLinearEquivOfBilin

theorem shiftEquiv_apply (y : Hmix s D) : shiftEquiv s D hη y = Sig s D y + η • y := by
  apply ext_inner_right ℝ
  intro w
  rw [shiftEquiv, IsCoercive.continuousLinearEquivOfBilin_apply, shiftB_apply, inner_add_left,
    real_inner_smul_left, inner_Sig]

/-- `A = Σ (Σ + η I)^{-1}`. -/
def Aop : Hmix s D →L[ℝ] Hmix s D :=
  Sig s D ∘L ((shiftEquiv s D hη).symm : Hmix s D →L[ℝ] Hmix s D)

/-- Every `x` is `Σ y + η y` with `A x = Σ y`. -/
theorem exists_rep (x : Hmix s D) :
    ∃ y, x = Sig s D y + η • y ∧ Aop s D hη x = Sig s D y := by
  refine ⟨(shiftEquiv s D hη).symm x, ?_, rfl⟩
  rw [← shiftEquiv_apply s D hη, ContinuousLinearEquiv.apply_symm_apply]

theorem inner_Aop_rep (y : Hmix s D) :
    ⟪Aop s D hη (Sig s D y + η • y), Sig s D y + η • y⟫_ℝ =
      ‖Sig s D y‖ ^ 2 + η * ⟪Sig s D y, y⟫_ℝ := by
  have : Aop s D hη (Sig s D y + η • y) = Sig s D y := by
    rw [Aop, ContinuousLinearMap.comp_apply, ← shiftEquiv_apply s D hη]
    simp
  rw [this, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem inner_Aop_nonneg (x : Hmix s D) : 0 ≤ ⟪Aop s D hη x, x⟫_ℝ := by
  obtain ⟨y, rfl, -⟩ := exists_rep s D hη x
  rw [inner_Aop_rep]
  have := inner_Sig_self_nonneg s D y
  positivity

theorem inner_Aop_le_norm_sq (x : Hmix s D) : ⟪Aop s D hη x, x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  obtain ⟨y, rfl, -⟩ := exists_rep s D hη x
  rw [inner_Aop_rep, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have h1 := inner_Sig_self_nonneg s D y
  have hexp : ⟪Sig s D y + η • y, Sig s D y + η • y⟫_ℝ =
      ⟪Sig s D y, Sig s D y⟫_ℝ + 2 * η * ⟪Sig s D y, y⟫_ℝ + η ^ 2 * ⟪y, y⟫_ℝ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y (Sig s D y)]
    ring
  rw [hexp]
  have h2 : 0 ≤ ⟪y, y⟫_ℝ := real_inner_self_nonneg
  nlinarith

theorem eta_inner_Aop_le (x : Hmix s D) : η * ⟪Aop s D hη x, x⟫_ℝ ≤ ⟪Sig s D x, x⟫_ℝ := by
  obtain ⟨y, rfl, -⟩ := exists_rep s D hη x
  rw [inner_Aop_rep]
  have hexp : ⟪Sig s D (Sig s D y + η • y), Sig s D y + η • y⟫_ℝ =
      ⟪Sig s D (Sig s D y), Sig s D y⟫_ℝ + 2 * η * ‖Sig s D y‖ ^ 2 +
        η ^ 2 * ⟪Sig s D y, y⟫_ℝ := by
    have hsym : ⟪Sig s D (Sig s D y), y⟫_ℝ = ⟪Sig s D y, Sig s D y⟫_ℝ := Sig_symm s D _ _
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym, ← real_inner_self_eq_norm_sq]
    ring
  rw [hexp]
  have h1 := inner_Sig_self_nonneg s D (Sig s D y)
  have h2 : 0 ≤ ‖Sig s D y‖ ^ 2 := by positivity
  nlinarith

theorem Aop_symm (u w : Hmix s D) : ⟪Aop s D hη u, w⟫_ℝ = ⟪u, Aop s D hη w⟫_ℝ := by
  obtain ⟨a, rfl, ha⟩ := exists_rep s D hη u
  obtain ⟨b, rfl, hb⟩ := exists_rep s D hη w
  rw [ha, hb]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    Sig_symm s D a b]

/-- `⟪A(u + w), u + w⟫ ≤ 2⟪A u, u⟫ + 2⟪A w, w⟫`. -/
theorem inner_Aop_add_le (u w : Hmix s D) :
    ⟪Aop s D hη (u + w), u + w⟫_ℝ ≤ 2 * ⟪Aop s D hη u, u⟫_ℝ + 2 * ⟪Aop s D hη w, w⟫_ℝ := by
  have h := inner_Aop_nonneg s D hη (u - w)
  have hs := Aop_symm s D hη w u
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at h ⊢
  rw [real_inner_comm u (Aop s D hη w)] at hs
  nlinarith

/-! ## The trace and the min–max eigenvalues -/

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> effective dimension $\operatorname{tr}\{\Sigma_{0,D}(\Sigma_{0,D} + \eta I)^{-1}\}$
/-- `tr{Σ(Σ + η I)^{-1}}`: the trace of the positive operator `A`, which is the supremum of
`∑_i ⟪A v_i, v_i⟫` over finite orthonormal families. -/
def effDim : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → Hmix s D) (_ : Orthonormal ℝ v),
    ENNReal.ofReal (∑ i, ⟪Aop s D hη (v i), v i⟫_ℝ)

/-- `λ_j(Σ_{0,D})` for `j ≥ 1`, by Courant–Fischer: the infimum over `j - 1` constraint vectors of
the supremum of `⟪Σ x, x⟫` over unit-ball vectors orthogonal to them. -/
def eigLam (j : ℕ) : ℝ≥0∞ :=
  ⨅ (v : Fin (j - 1) → Hmix s D),
    ⨆ (x : Hmix s D) (_ : ‖x‖ ≤ 1) (_ : ∀ i, ⟪v i, x⟫_ℝ = 0), ENNReal.ofReal ⟪Sig s D x, x⟫_ℝ

/-! ## Coordinate functionals -/

/-- `toPerp` as a continuous linear map. -/
def toPerpL : Hmix s D →L[ℝ] (Vsub s D)ᗮ :=
  (toPerp s).mkContinuous 1 fun g => by rw [norm_toPerp, one_mul]

/-- The `k`-th Fourier coefficient `a_k(f)` of the minimal-norm extension. -/
def coord (k : Fin D → ℤ) : Hmix s D →L[ℝ] ℂ :=
  (lp.evalCLM ℝ (fun _ : Fin D → ℤ => ℂ) 2 k) ∘L (realSub D).subtypeL ∘L
    ((Vsub s D)ᗮ).subtypeL ∘L toPerpL s D

theorem coord_apply (k : Fin D → ℤ) (g : Hmix s D) :
    coord s D k g = ((toPerp s g : realSub D) : L2 D) k := rfl

theorem norm_coord_le (k : Fin D → ℤ) (g : Hmix s D) : ‖coord s D k g‖ ≤ ‖g‖ := by
  rw [coord_apply, ← norm_toPerp]
  exact lp.norm_apply_le_norm (by norm_num) _ k

/-- Riesz representers of `Re a_k` and `Im a_k`. -/
def reRep (k : Fin D → ℤ) : Hmix s D := (toDual ℝ (Hmix s D)).symm (Complex.reCLM ∘L coord s D k)

def imRep (k : Fin D → ℤ) : Hmix s D := (toDual ℝ (Hmix s D)).symm (Complex.imCLM ∘L coord s D k)

theorem inner_reRep (k : Fin D → ℤ) (g : Hmix s D) : ⟪reRep s D k, g⟫_ℝ = (coord s D k g).re :=
  toDual_symm_apply

theorem inner_imRep (k : Fin D → ℤ) (g : Hmix s D) : ⟪imRep s D k, g⟫_ℝ = (coord s D k g).im :=
  toDual_symm_apply

theorem norm_reRep_le (k : Fin D → ℤ) : ‖reRep s D k‖ ≤ 1 := by
  rw [reRep, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
  rw [one_mul, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_coord_le s D k g)

theorem norm_imRep_le (k : Fin D → ℤ) : ‖imRep s D k‖ ≤ 1 := by
  rw [imRep, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
  rw [one_mul, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (norm_coord_le s D k g)

theorem norm_coord_sq (k : Fin D → ℤ) (g : Hmix s D) :
    ‖coord s D k g‖ ^ 2 = ⟪reRep s D k, g⟫_ℝ ^ 2 + ⟪imRep s D k, g⟫_ℝ ^ 2 := by
  rw [inner_reRep, inner_imRep, Complex.sq_norm, Complex.normSq_apply]; ring

/-! ## The comparison with the torus (the transfer) -/

theorem summable_coord_sq (g : Hmix s D) :
    Summable fun k => (mixWeight s k)⁻¹ * ‖coord s D k g‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun k => by have := mixWeight_pos s k; positivity)
    (fun k => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_coord_le s D k g) 2)
      (inv_nonneg.mpr (mixWeight_pos s k).le))
    ((summable_winv s hs.out).mul_right _)

/-- `⟪Σ f, f⟫ ≤ 2^D ∑_{k ∉ S} w_k^{-1} |a_k(f)|²` whenever `a_k(f) = 0` for `k ∈ S`. -/
theorem covForm_le_of_perp (S : Finset (Fin D → ℤ)) (g : Hmix s D)
    (hg : ∀ k ∈ S, coord s D k g = 0) :
    ⟪Sig s D g, g⟫_ℝ ≤ 2 ^ D * ∑' k, (if k ∈ S then 0 else (mixWeight s k)⁻¹ * ‖coord s D k g‖ ^ 2) := by
  rw [inner_Sig, covForm]
  refine (integral_cube_sq_le s g |>.trans_eq' ?_).trans (le_of_eq ?_)
  · congr 1; ext x; ring
  · congr 1; congr 1; ext k
    split_ifs with hk
    · rw [← coord_apply, hg k hk, norm_zero]; ring
    · rfl

/-- The threshold set `S_t = {k : w_k^{-1} > t}` is finite for `t > 0`. -/
theorem finite_thresh {t : ℝ} (ht : 0 < t) : {k : Fin D → ℤ | t < (mixWeight s k)⁻¹}.Finite := by
  have h := (summable_winv s hs.out (D := D)).tendsto_cofinite_zero.eventually (gt_mem_nhds ht)
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun k hk => ?_
  simp only [Set.mem_ofPred_eq] at hk ⊢
  exact not_lt.mpr hk.le

/-- `S_t` as a finset. -/
def threshSet {t : ℝ} (ht : 0 < t) : Finset (Fin D → ℤ) := (finite_thresh s D ht).toFinset

theorem mem_threshSet {t : ℝ} (ht : 0 < t) (k : Fin D → ℤ) :
    k ∈ threshSet s D ht ↔ t < (mixWeight s k)⁻¹ := by
  rw [threshSet, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The generators `{Re a_k, Im a_k : k ∈ S}`. -/
def gens (S : Finset (Fin D → ℤ)) : Finset (Hmix s D) := S.image (reRep s D) ∪ S.image (imRep s D)

theorem card_gens_le (S : Finset (Fin D → ℤ)) : (gens s D S).card ≤ 2 * S.card := by
  unfold gens
  have h1 := Finset.card_image_le (s := S) (f := reRep s D)
  have h2 := Finset.card_image_le (s := S) (f := imRep s D)
  have h3 := Finset.card_union_le (S.image (reRep s D)) (S.image (imRep s D))
  omega

theorem coord_eq_zero_of_perp {S : Finset (Fin D → ℤ)} {g : Hmix s D}
    (hg : ∀ v ∈ gens s D S, ⟪v, g⟫_ℝ = 0) : ∀ k ∈ S, coord s D k g = 0 := by
  intro k hk
  have h1 := hg (reRep s D k) (by unfold gens; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
  have h2 := hg (imRep s D k) (by unfold gens; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
  rw [inner_reRep] at h1; rw [inner_imRep] at h2
  exact Complex.ext h1 h2

/-! ## Eigenvalues -/

/-- `λ_j ≤ 2^D t` once `2 |S_t| ≤ j - 1`. -/
theorem eigLam_le_of_card {t : ℝ} (ht : 0 < t) {j : ℕ}
    (hj : 2 * (threshSet s D ht).card ≤ j - 1) :
    eigLam s D j ≤ ENNReal.ofReal (2 ^ D * t) := by
  set S := threshSet s D ht
  set G := gens s D S
  have hG : G.card ≤ j - 1 := (card_gens_le s D S).trans hj
  -- enumerate the generators and pad with zeros
  let e := G.equivFin
  let v : Fin (j - 1) → Hmix s D := fun i =>
    if h : (i : ℕ) < G.card then (e.symm ⟨i, h⟩ : Hmix s D) else 0
  refine (iInf_le _ v).trans (iSup₂_le fun x hx => iSup_le fun hperp => ?_)
  have hperpG : ∀ w ∈ G, ⟪w, x⟫_ℝ = 0 := by
    intro w hw
    have hi := (e ⟨w, hw⟩).2
    have := hperp ⟨(e ⟨w, hw⟩ : ℕ), lt_of_lt_of_le hi hG⟩
    simp only [v, dite_eq_left hi] at this
    simpa using this
  have hc := coord_eq_zero_of_perp s D hperpG
  refine ENNReal.ofReal_le_ofReal ((covForm_le_of_perp s D S x hc).trans ?_)
  have hbound : ∀ k, (if k ∈ S then 0 else (mixWeight s k)⁻¹ * ‖coord s D k x‖ ^ 2) ≤
      t * ‖coord s D k x‖ ^ 2 := by
    intro k
    split_ifs with hk
    · exact mul_nonneg ht.le (sq_nonneg _)
    · have : (mixWeight s k)⁻¹ ≤ t := by
        rw [mem_threshSet] at hk; exact not_lt.mp hk
      exact mul_le_mul_of_nonneg_right this (by positivity)
  have hsum : Summable fun k => (if k ∈ S then 0 else (mixWeight s k)⁻¹ * ‖coord s D k x‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le) (sq_nonneg _)])
      (fun k => by split_ifs <;> [exact mul_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le) (sq_nonneg _); exact le_rfl]) (summable_coord_sq s D x)
  have hnorm : ∑' k, ‖coord s D k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← norm_toPerp]; exact (norm_sq_L2 _).symm
  have hsq : Summable fun k => ‖coord s D k x‖ ^ 2 := summable_norm_sq_L2 _
  calc 2 ^ D * ∑' k, (if k ∈ S then 0 else (mixWeight s k)⁻¹ * ‖coord s D k x‖ ^ 2)
      ≤ 2 ^ D * ∑' k, t * ‖coord s D k x‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum hbound (hsq.mul_left t)) (by positivity)
    _ = 2 ^ D * (t * ‖x‖ ^ 2) := by rw [tsum_mul_left, hnorm]
    _ ≤ 2 ^ D * t := by
        have : ‖x‖ ^ 2 ≤ 1 := by
          have := norm_nonneg x; nlinarith
        gcongr; nlinarith

/-- `|S_t| ≤ H_D(t^{-1/(2s)})`. -/
theorem card_threshSet_le {t : ℝ} (ht : 0 < t) :
    ((threshSet s D ht).card : ℝ) ≤ Hsum s D (t ^ (-(1 / (2 * s)))) := by
  have h2s : 0 < 2 * s := by linarith [hs.out]
  have hs0 : s ≠ 0 := by linarith [hs.out]
  set R := t ^ (-(1 / (2 * s)))
  have hR0 : 0 ≤ R := Real.rpow_nonneg ht.le _
  have hR2 : R ^ (2 * s) = t⁻¹ := by
    rw [← Real.rpow_mul ht.le, show -(1 / (2 * s)) * (2 * s) = -1 by field_simp, Real.rpow_neg_one]
  have hone : ∀ k ∈ threshSet s D ht, hcm s R k = 1 := by
    intro k hk
    rw [mem_threshSet] at hk
    rw [hcm, Real.div_rpow hR0 (rho_pos k).le, hR2, ← mixWeight_eq_rho]
    refine min_eq_left ?_
    rw [le_div_iff₀ (mixWeight_pos s k)]
    have hw := mixWeight_pos s k
    have : t * mixWeight s k < 1 := by
      have := mul_lt_mul_of_pos_right hk hw
      rwa [inv_mul_cancel₀ hw.ne'] at this
    rw [one_mul]
    calc mixWeight s k = t * mixWeight s k * t⁻¹ := by field_simp
      _ ≤ 1 * t⁻¹ := by gcongr
      _ = t⁻¹ := one_mul _
  calc ((threshSet s D ht).card : ℝ) = ∑ k ∈ threshSet s D ht, hcm s R k := by
        rw [Finset.sum_congr rfl hone]; simp
    _ ≤ Hsum s D R := (summable_hcm s hR0).sum_le_tsum _ fun k _ => hcm_nonneg s hR0 k

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> \item \emph{(Covariance eigenvalues and $L_\infty$ covering numbers.)}
--> The Lebesgue covariance operator $\Sigma_{0,D}$ of $H_{\mathrm{mix}}^s([0,1]^D)$ on $[0,1]^D$ has eigenvalues $\lambda_j(\Sigma_{0,D}) \lesssim_{D,s} j^{-2s}(1 + \log j)^{2s(D-1)}$
/-- Part 3, eigenvalues: `λ_j(Σ_{0,D}) ≤ C j^{-2s}(1 + log j)^{2s(D-1)}` for `j ≥ 1`. -/
theorem eigLam_bound (hD : 1 ≤ D) : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
    eigLam s D j ≤
      ENNReal.ofReal (C * (j : ℝ) ^ (-(2 * s)) * (1 + Real.log j) ^ (2 * s * ((D : ℝ) - 1))) := by
  have h2s : 0 < 2 * s := by linarith [hs.out]
  have hs0 : s ≠ 0 := by linarith [hs.out]
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  obtain ⟨CH, hCH, hHb⟩ := Hsum_bound s D'
  set K : ℝ := max 1 ((4 * CH) ^ (2 * s)) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  refine ⟨2 ^ (D' + 1) * K, by positivity, fun j hj => ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set L : ℝ := 1 + Real.log j with hL
  have hL1 : 1 ≤ L := by have := Real.log_nonneg hj1; linarith
  have hDD : ((D' + 1 : ℕ) : ℝ) - 1 = D' := by push_cast; ring
  rw [hDD]
  set t : ℝ := K * (j : ℝ) ^ (-(2 * s)) * L ^ (2 * s * (D' : ℝ)) with htdef
  have ht : 0 < t := by positivity
  -- `R = t^{-1/(2s)} = K^{-1/(2s)} j L^{-D'}`
  set R : ℝ := t ^ (-(1 / (2 * s))) with hRdef
  have hRexp : R = K ^ (-(1 / (2 * s))) * j * L ^ (-(D' : ℝ)) := by
    rw [hRdef, htdef, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hj0.le,
      ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ L)]
    congr 1
    · congr 1
      rw [show -(2 * s) * -(1 / (2 * s)) = 1 by field_simp, Real.rpow_one]
    · congr 1; field_simp
  have hKle : K ^ (-(1 / (2 * s))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hK1 (by
      have : 0 < 1 / (2 * s) := by positivity
      linarith)
  have hLle : L ^ (-(D' : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by have := (D'.cast_nonneg : (0 : ℝ) ≤ D'); linarith)
  have hRj : R ≤ j := by
    rw [hRexp]
    calc K ^ (-(1 / (2 * s))) * j * L ^ (-(D' : ℝ)) ≤ 1 * j * 1 := by
          gcongr
    _ = j := by ring
  -- the count: `2|S_t| ≤ j - 1`
  have hcount : 2 * (threshSet s (D' + 1) ht).card ≤ j - 1 := by
    have hcard := card_threshSet_le s (D' + 1) ht
    rcases lt_or_ge R 1 with hR1 | hR1
    · -- `R < 1`: no `k` has `w_k^{-1} > t ≥ 1`
      have hempty : threshSet s (D' + 1) ht = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        rw [mem_threshSet] at hk
        have ht1 : 1 < t := by
          have hR0 : 0 < R := Real.rpow_pos_of_pos ht _
          have : t = R ^ (-(2 * s)) := by
            rw [hRdef, ← Real.rpow_mul ht.le, show -(1 / (2 * s)) * -(2 * s) = 1 by field_simp,
              Real.rpow_one]
          rw [this]
          exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hR0 hR1 (by linarith)
        have hw1 : (mixWeight s k)⁻¹ ≤ 1 := by
          rw [mixWeight_eq_rho]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (one_le_rho k) h2s.le)
        linarith
      rw [hempty]; simp
    · have hH := hHb R hR1
      have hlog : 1 + Real.log R ≤ L := by
        have := Real.log_le_log (by linarith) hRj; linarith
      have hH' : Hsum s (D' + 1) R ≤ CH * R * L ^ D' := by
        refine hH.trans ?_
        gcongr
        · have := Real.log_nonneg hR1; linarith
      have hRL : R * L ^ D' ≤ K ^ (-(1 / (2 * s))) * j := by
        refine le_of_eq ?_
        rw [hRexp, mul_assoc, ← Real.rpow_natCast L D', ← Real.rpow_add (by linarith),
          neg_add_cancel, Real.rpow_zero, mul_one]
      have hK4 : CH * K ^ (-(1 / (2 * s))) ≤ 1 / 4 := by
        have h4 : (4 * CH) ^ (2 * s) ≤ K := le_max_right _ _
        have : K ^ (-(1 / (2 * s))) ≤ ((4 * CH) ^ (2 * s)) ^ (-(1 / (2 * s))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by
            have : 0 < 1 / (2 * s) := by positivity
            linarith)
        rw [← Real.rpow_mul (by positivity), show 2 * s * -(1 / (2 * s)) = -1 by field_simp,
          Real.rpow_neg_one] at this
        calc CH * K ^ (-(1 / (2 * s))) ≤ CH * (4 * CH)⁻¹ := by gcongr
          _ = 1 / 4 := by field_simp
      have : ((threshSet s (D' + 1) ht).card : ℝ) ≤ j / 4 := by
        calc ((threshSet s (D' + 1) ht).card : ℝ) ≤ CH * R * L ^ D' := hcard.trans hH'
          _ ≤ CH * (K ^ (-(1 / (2 * s))) * j) := by rw [mul_assoc]; gcongr
          _ = (CH * K ^ (-(1 / (2 * s)))) * j := by ring
          _ ≤ 1 / 4 * j := by gcongr
          _ = j / 4 := by ring
      have h2 : (2 * (threshSet s (D' + 1) ht).card : ℝ) < j := by linarith
      have : 2 * (threshSet s (D' + 1) ht).card < j := by exact_mod_cast h2
      omega
  refine (eigLam_le_of_card s (D' + 1) ht hcount).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [htdef]; ring

/-! ## Effective dimension -/

theorem sum_norm_sq_starProjection_le (U : Submodule ℝ (Hmix s D)) [FiniteDimensional ℝ U]
    {n : ℕ} {v : Fin n → Hmix s D} (hv : Orthonormal ℝ v) :
    ∑ i, ‖U.starProjection (v i)‖ ^ 2 ≤ Module.finrank ℝ U := by
  set b := stdOrthonormalBasis ℝ U
  have hP : ∀ x : Hmix s D, ‖U.starProjection x‖ ^ 2 = ∑ j, ⟪(b j : Hmix s D), x⟫_ℝ ^ 2 := by
    intro x
    rw [Submodule.starProjection_apply, Submodule.norm_coe, ← b.sum_sq_norm_inner_right]
    congr 1; ext j
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Real.norm_eq_abs, sq_abs]
  simp_rw [hP]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, ⟪(b j : Hmix s D), v i⟫_ℝ ^ 2 ≤ ∑ _j : Fin (Module.finrank ℝ U), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hb := hv.sum_inner_products_le (s := Finset.univ) (x := (b j : Hmix s D))
        have h1 : ‖(b j : Hmix s D)‖ = 1 := by rw [Submodule.norm_coe]; exact b.orthonormal.1 j
        rw [h1, one_pow] at hb
        refine le_trans (le_of_eq ?_) hb
        congr 1; ext i
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    _ = Module.finrank ℝ U := by simp

theorem sum_coord_sq_le (U : Submodule ℝ (Hmix s D)) [U.HasOrthogonalProjection] (k : Fin D → ℤ)
    {n : ℕ} {v : Fin n → Hmix s D} (hv : Orthonormal ℝ v) :
    ∑ i, ‖coord s D k (Uᗮ.starProjection (v i))‖ ^ 2 ≤ 2 := by
  simp_rw [norm_coord_sq, Finset.sum_add_distrib]
  have key : ∀ r : Hmix s D, ‖r‖ ≤ 1 →
      ∑ i, ⟪r, Uᗮ.starProjection (v i)⟫_ℝ ^ 2 ≤ 1 := by
    intro r hr
    have hb := hv.sum_inner_products_le (s := Finset.univ) (x := Uᗮ.starProjection r)
    have hQ : ‖Uᗮ.starProjection r‖ ≤ 1 := (Uᗮ.norm_starProjection_apply_le r).trans hr
    refine le_trans (le_of_eq ?_) (hb.trans (by nlinarith [norm_nonneg (Uᗮ.starProjection r)]))
    congr 1; ext i
    rw [Real.norm_eq_abs, sq_abs, ← Submodule.inner_starProjection_left_eq_right, real_inner_comm]
  have h1 := key _ (norm_reRep_le s D k)
  have h2 := key _ (norm_imRep_le s D k)
  linarith

/-- `|S_η| + η^{-1} ∑_{k ∉ S_η} w_k^{-1} = H_D(η^{-1/(2s)})`. -/
theorem card_add_tail_eq (hη : 0 < η) :
    ((threshSet s D hη).card : ℝ) +
      η⁻¹ * ∑' k, (if k ∈ threshSet s D hη then 0 else (mixWeight s k)⁻¹) =
        Hsum s D (η ^ (-(1 / (2 * s)))) := by
  have h2s : 0 < 2 * s := by linarith [hs.out]
  have hs0 : s ≠ 0 := by linarith [hs.out]
  set S := threshSet s D hη
  set R := η ^ (-(1 / (2 * s)))
  have hR0 : 0 ≤ R := Real.rpow_nonneg hη.le _
  have hR2 : R ^ (2 * s) = η⁻¹ := by
    rw [← Real.rpow_mul hη.le, show -(1 / (2 * s)) * (2 * s) = -1 by field_simp, Real.rpow_neg_one]
  have hcm_eq : ∀ k, hcm s R k = (if k ∈ S then 1 else 0) +
      η⁻¹ * (if k ∈ S then 0 else (mixWeight s k)⁻¹) := by
    intro k
    rw [hcm, Real.div_rpow hR0 (rho_pos k).le, hR2, ← mixWeight_eq_rho]
    have hw := mixWeight_pos s k
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk, ite_eq_left hk, mul_zero, add_zero]
      rw [mem_threshSet] at hk
      refine min_eq_left ?_
      rw [div_eq_mul_inv, ← mul_inv]
      exact one_le_inv₀ (by positivity) |>.mpr (by
        have := mul_lt_mul_of_pos_right hk hw
        rw [inv_mul_cancel₀ hw.ne'] at this
        linarith)
    · rw [ite_eq_right hk, ite_eq_right hk, zero_add]
      rw [mem_threshSet, not_lt] at hk
      refine (min_eq_right ?_).trans (by rw [div_eq_mul_inv])
      rw [div_le_one hw]
      have := mul_le_mul_of_nonneg_right hk hw.le
      rw [inv_mul_cancel₀ hw.ne'] at this
      calc η⁻¹ = η⁻¹ * 1 := (mul_one _).symm
        _ ≤ η⁻¹ * (η * mixWeight s k) := by gcongr
        _ = mixWeight s k := by field_simp
  have hs1 : Summable fun k : Fin D → ℤ => (if k ∈ S then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := S) fun k hk => ite_eq_right hk
  have hs2 : Summable fun k : Fin D → ℤ => (if k ∈ S then 0 else (mixWeight s k)⁻¹) :=
    Summable.of_nonneg_of_le (fun k => by
        split_ifs <;> [exact le_rfl; exact (inv_pos.mpr (mixWeight_pos s k)).le])
      (fun k => by split_ifs <;> [exact (inv_pos.mpr (mixWeight_pos s k)).le; exact le_rfl])
      (summable_winv s hs.out)
  rw [Hsum]
  simp_rw [hcm_eq]
  rw [hs1.tsum_add (hs2.mul_left _), tsum_mul_left, tsum_eq_sum (s := S) fun k hk => ite_eq_right hk]
  simp

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> and effective dimension $\operatorname{tr}\{\Sigma_{0,D}(\Sigma_{0,D} + \eta I)^{-1}\} \lesssim_{D,s} \eta^{-1/(2s)}(1 + \log(1/\eta))^{D-1}$ for $\eta \in (0, 1/2]$.
/-- The trace bound `tr{Σ(Σ+η)^{-1}} ≤ 2^{D+2} H_D(η^{-1/(2s)})`. -/
theorem effDim_le_Hsum (hη : 0 < η) :
    effDim s D hη ≤ ENNReal.ofReal (2 ^ (D + 2) * Hsum s D (η ^ (-(1 / (2 * s))))) := by
  set S := threshSet s D hη
  set U : Submodule ℝ (Hmix s D) := Submodule.span ℝ (gens s D S : Set (Hmix s D))
  have : FiniteDimensional ℝ U := FiniteDimensional.span_finset ℝ _
  have hdim : (Module.finrank ℝ U : ℝ) ≤ 2 * S.card := by
    have := finrank_span_finset_le_card (R := ℝ) (gens s D S)
    have h2 := card_gens_le s D S
    exact_mod_cast this.trans h2
  refine iSup_le fun n => iSup_le fun v => iSup_le fun hv => ENNReal.ofReal_le_ofReal ?_
  set P := U.starProjection
  set Q := Uᗮ.starProjection
  have hsplit : ∀ i, ⟪Aop s D hη (v i), v i⟫_ℝ ≤
      2 * ‖P (v i)‖ ^ 2 + 2 * η⁻¹ * ⟪Sig s D (Q (v i)), Q (v i)⟫_ℝ := by
    intro i
    have hvi : v i = P (v i) + Q (v i) := (Submodule.starProjection_add_starProjection_orthogonal _).symm
    have h1 := inner_Aop_add_le s D hη (P (v i)) (Q (v i))
    rw [← hvi] at h1
    have h2 := inner_Aop_le_norm_sq s D hη (P (v i))
    have h3 := eta_inner_Aop_le s D hη (Q (v i))
    have h3' : ⟪Aop s D hη (Q (v i)), Q (v i)⟫_ℝ ≤ η⁻¹ * ⟪Sig s D (Q (v i)), Q (v i)⟫_ℝ := by
      rw [le_inv_mul_iff₀ hη]; exact h3
    nlinarith
  have hQperp : ∀ i, ∀ k ∈ S, coord s D k (Q (v i)) = 0 := by
    intro i
    refine coord_eq_zero_of_perp s D fun w hw => ?_
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hw)
      (Uᗮ.starProjection_apply_mem _)
  have hQsum : ∑ i, ⟪Sig s D (Q (v i)), Q (v i)⟫_ℝ ≤
      2 ^ D * (2 * ∑' k, (if k ∈ S then 0 else (mixWeight s k)⁻¹)) := by
    calc ∑ i, ⟪Sig s D (Q (v i)), Q (v i)⟫_ℝ
        ≤ ∑ i, 2 ^ D * ∑' k, (if k ∈ S then 0 else
            (mixWeight s k)⁻¹ * ‖coord s D k (Q (v i))‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => covForm_le_of_perp s D S _ (hQperp i)
      _ = 2 ^ D * ∑' k, ∑ i, (if k ∈ S then 0 else
            (mixWeight s k)⁻¹ * ‖coord s D k (Q (v i))‖ ^ 2) := by
          rw [← Finset.mul_sum, Summable.tsum_finsetSum]
          intro i _
          exact Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le) (sq_nonneg _)])
            (fun k => by split_ifs <;> [exact mul_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le) (sq_nonneg _); exact le_rfl]) (summable_coord_sq s D _)
      _ ≤ 2 ^ D * ∑' k, (if k ∈ S then 0 else (mixWeight s k)⁻¹ * 2) := by
          refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k => ?_) ?_ ?_) (by positivity)
          · by_cases hk : k ∈ S
            · simp [hk]
            · rw [Finset.sum_congr rfl (fun i _ => ite_eq_right hk), ite_eq_right hk,
                ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (sum_coord_sq_le s D U k hv)
                (inv_nonneg.mpr (mixWeight_pos s k).le)
          · exact summable_sum fun i _ =>
              Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le) (sq_nonneg _)])
                (fun k => by split_ifs <;> [exact mul_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le) (sq_nonneg _); exact le_rfl]) (summable_coord_sq s D _)
          · exact Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le) zero_le_two])
              (fun k => by split_ifs <;> [exact mul_nonneg (inv_nonneg.mpr (mixWeight_pos s k).le) zero_le_two; exact le_rfl])
              ((summable_winv s hs.out).mul_right 2)
      _ = 2 ^ D * (2 * ∑' k, (if k ∈ S then 0 else (mixWeight s k)⁻¹)) := by
          congr 1
          rw [← tsum_mul_left]; congr 1; ext k; split_ifs <;> ring
  have hPsum : ∑ i, ‖P (v i)‖ ^ 2 ≤ 2 * S.card :=
    (sum_norm_sq_starProjection_le s D U hv).trans hdim
  have htot := card_add_tail_eq s D hη
  have htail0 : 0 ≤ ∑' k, (if k ∈ S then 0 else (mixWeight s k)⁻¹) :=
    tsum_nonneg fun k => by split_ifs <;> [exact le_rfl; exact (inv_pos.mpr (mixWeight_pos s k)).le]
  have hηinv : 0 < η⁻¹ := inv_pos.mpr hη
  calc ∑ i, ⟪Aop s D hη (v i), v i⟫_ℝ
      ≤ ∑ i, (2 * ‖P (v i)‖ ^ 2 + 2 * η⁻¹ * ⟪Sig s D (Q (v i)), Q (v i)⟫_ℝ) :=
        Finset.sum_le_sum fun i _ => hsplit i
    _ = 2 * ∑ i, ‖P (v i)‖ ^ 2 + 2 * η⁻¹ * ∑ i, ⟪Sig s D (Q (v i)), Q (v i)⟫_ℝ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (2 * S.card) + 2 * η⁻¹ * (2 ^ D * (2 * ∑' k, (if k ∈ S then 0 else (mixWeight s k)⁻¹))) := by
        gcongr
    _ ≤ 2 ^ (D + 2) * Hsum s D (η ^ (-(1 / (2 * s)))) := by
        rw [← htot]
        have h1 : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
        have hc : (0 : ℝ) ≤ S.card := by positivity
        rw [pow_add]
        nlinarith [mul_nonneg hηinv.le htail0]

/-- Part 3, effective dimension:
`tr{Σ_{0,D}(Σ_{0,D} + η I)^{-1}} ≤ C η^{-1/(2s)} (1 + log(1/η))^{D-1}` for `η ∈ (0, 1/2]`. -/
theorem effDim_bound (hD : 1 ≤ D) : ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ 1 / 2 →
    effDim s D hη ≤
      ENNReal.ofReal (C * η ^ (-(1 / (2 * s))) * (1 + Real.log (1 / η)) ^ (D - 1)) := by
  have h2s : 0 < 2 * s := by linarith [hs.out]
  have hs0 : s ≠ 0 := by linarith [hs.out]
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  obtain ⟨CH, hCH, hHb⟩ := Hsum_bound s D'
  refine ⟨2 ^ (D' + 1 + 2) * CH, by positivity, fun η hη hη2 => ?_⟩
  refine (effDim_le_Hsum s (D' + 1) hη).trans (ENNReal.ofReal_le_ofReal ?_)
  set R := η ^ (-(1 / (2 * s)))
  have hη1 : η ≤ 1 := by linarith
  have hexp : -(1 / (2 * s)) ≤ 0 := by
    have : 0 < 1 / (2 * s) := by positivity
    linarith
  have hR1 : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη hη1 hexp
  have hlog0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have hlogR : Real.log R ≤ Real.log (1 / η) := by
    have e1 : Real.log R = -(1 / (2 * s)) * Real.log η := Real.log_rpow hη _
    have e2 : Real.log (1 / η) = -Real.log η := by rw [one_div, Real.log_inv]
    have hlη : Real.log η ≤ 0 := Real.log_nonpos hη.le hη1
    have hs1 : 1 / (2 * s) ≤ 1 := by rw [div_le_one h2s]; linarith [hs.out]
    have hpos : 0 < 1 / (2 * s) := by positivity
    rw [e1, e2]; nlinarith
  have hH := hHb R hR1
  have hL : (1 + Real.log R) ^ D' ≤ (1 + Real.log (1 / η)) ^ D' := by
    gcongr
    · have := Real.log_nonneg hR1; linarith
  simp only [Nat.add_sub_cancel]
  calc 2 ^ (D' + 1 + 2) * Hsum s (D' + 1) R ≤ 2 ^ (D' + 1 + 2) * (CH * R * (1 + Real.log R) ^ D') := by
        gcongr
    _ ≤ 2 ^ (D' + 1 + 2) * (CH * R * (1 + Real.log (1 / η)) ^ D') := by
        gcongr
    _ = 2 ^ (D' + 1 + 2) * CH * R * (1 + Real.log (1 / η)) ^ D' := by ring

end MixSob
end SurvivalDynamics

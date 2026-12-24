import SurvivalFeatureMap
import ChevetBasics

/-!
# The curvature-weighted norm `‖·‖_{P,w}` and its dual, in the RKHS instance

`‖δ‖²_{P,w} = ∫ w₀ δ² dm + cη‖δ‖²` (print L4566, `c = c_Γη_Γ`) is `B(δ,δ)` for the bounded coercive
symmetric form `B(x,y) = ∫ w₀ x y dm + c⟪x,y⟫`. Lax–Milgram gives `C_w` with `⟪C_w x, y⟫ = B(x,y)`
(`Cw_inner`). `C_w⁻¹` is symmetric (`Cinv_symm`) and bounded above and below (`Cinv_pos`), so
`⟪C_w⁻¹u, u⟫` is the square of the dual norm `‖u‖_{P,w,*}` (`dualNorm_sq`).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  {Z : Type*} [MeasurableSpace Z]

/-- The data of the curvature weight: `w₀` measurable with `0 ≤ w₀ ≤ W`, and `c > 0`. -/
structure CurvWeight (Z : Type*) [MeasurableSpace Z] where
  w : Z → ℝ
  W : ℝ
  c : ℝ
  meas : Measurable w
  nonneg : ∀ z, 0 ≤ w z
  le : ∀ z, w z ≤ W
  c_pos : 0 < c

namespace CurvWeight

variable (K : FeatureMap 𝒜 Z) (μ : Measure Z) [IsFiniteMeasure μ] (cw : CurvWeight Z)

theorem integrable_term (x y : 𝒜) : Integrable (fun z => cw.w z * K.ev x z * K.ev y z) μ := by
  refine Integrable.of_bound ((cw.meas.mul (K.meas x)).mul (K.meas y)).aestronglyMeasurable
    (cw.W * (K.κ * ‖x‖) * (K.κ * ‖y‖)) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (cw.nonneg z)]
  have hW : 0 ≤ cw.W := (cw.nonneg z).trans (cw.le z)
  exact mul_le_mul (mul_le_mul (cw.le z) (K.abs_ev_le x z) (abs_nonneg _) hW) (K.abs_ev_le y z)
    (abs_nonneg _) (mul_nonneg hW (mul_nonneg K.kappa_pos.le (norm_nonneg _)))

/-- `B(x,y) = ∫ w₀ x y dm + c⟪x,y⟫`. -/
def form (x y : 𝒜) : ℝ := ∫ z, cw.w z * K.ev x z * K.ev y z ∂μ + cw.c * ⟪x, y⟫_ℝ

theorem form_symm (x y : 𝒜) : cw.form K μ x y = cw.form K μ y x := by
  simp only [form, real_inner_comm x y]
  congr 1; congr 1; funext z; ring

theorem form_add_left (x x' y : 𝒜) :
    cw.form K μ (x + x') y = cw.form K μ x y + cw.form K μ x' y := by
  simp only [form, K.ev_add, inner_add_left]
  rw [show (fun z => cw.w z * (K.ev x z + K.ev x' z) * K.ev y z) =
      fun z => cw.w z * K.ev x z * K.ev y z + cw.w z * K.ev x' z * K.ev y z by funext z; ring,
    integral_add (integrable_term K μ cw x y) (integrable_term K μ cw x' y)]
  ring

theorem form_smul_left (a : ℝ) (x y : 𝒜) : cw.form K μ (a • x) y = a * cw.form K μ x y := by
  simp only [form, K.ev_smul, real_inner_smul_left]
  rw [show (fun z => cw.w z * (a * K.ev x z) * K.ev y z) =
      fun z => a * (cw.w z * K.ev x z * K.ev y z) by funext z; ring, integral_const_mul]
  ring

theorem abs_form_le (x y : 𝒜) :
    |cw.form K μ x y| ≤ (cw.W * K.κ ^ 2 * (μ univ).toReal + cw.c) * ‖x‖ * ‖y‖ := by
  have h1 : |∫ z, cw.w z * K.ev x z * K.ev y z ∂μ| ≤
      cw.W * (K.κ * ‖x‖) * (K.κ * ‖y‖) * (μ univ).toReal := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := cw.W * (K.κ * ‖x‖) * (K.κ * ‖y‖))
      (f := fun z => cw.w z * K.ev x z * K.ev y z) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (cw.nonneg z)]
        have hW : 0 ≤ cw.W := (cw.nonneg z).trans (cw.le z)
        exact mul_le_mul (mul_le_mul (cw.le z) (K.abs_ev_le x z) (abs_nonneg _) hW)
          (K.abs_ev_le y z) (abs_nonneg _) (mul_nonneg hW (mul_nonneg K.kappa_pos.le (norm_nonneg _))))
    rwa [Real.norm_eq_abs] at this
  have h2 : |cw.c * ⟪x, y⟫_ℝ| ≤ cw.c * (‖x‖ * ‖y‖) := by
    rw [abs_mul, abs_of_pos cw.c_pos]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) cw.c_pos.le
  calc |cw.form K μ x y| ≤ |∫ z, cw.w z * K.ev x z * K.ev y z ∂μ| + |cw.c * ⟪x, y⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ _ := by
        have := cw.c_pos
        nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- `B` as a continuous bilinear form. -/
def formCLM : 𝒜 →L[ℝ] 𝒜 →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (cw.form K μ) (form_add_left K μ cw)
    (fun a x y => by rw [form_smul_left, smul_eq_mul])
    (fun x y y' => by rw [form_symm, form_add_left, form_symm, form_symm K μ cw y' x])
    (fun a x y => by rw [form_symm, form_smul_left, form_symm, smul_eq_mul])).mkContinuous₂
    (cw.W * K.κ ^ 2 * (μ univ).toReal + cw.c)
    (fun x y => by rw [Real.norm_eq_abs]; exact abs_form_le K μ cw x y)

theorem formCLM_apply (x y : 𝒜) : cw.formCLM K μ x y = cw.form K μ x y := rfl

theorem form_self_ge (x : 𝒜) : cw.c * ‖x‖ ^ 2 ≤ cw.form K μ x x := by
  simp only [form, real_inner_self_eq_norm_sq]
  have : 0 ≤ ∫ z, cw.w z * K.ev x z * K.ev x z ∂μ :=
    integral_nonneg fun z => by
      rw [mul_assoc]; exact mul_nonneg (cw.nonneg z) (mul_self_nonneg _)
  linarith

theorem coercive : IsCoercive (cw.formCLM K μ) :=
  ⟨cw.c, cw.c_pos, fun u => by
    rw [formCLM_apply, mul_assoc, ← sq]; exact form_self_ge K μ cw u⟩

/-- **`C_w`** (Lax–Milgram). -/
def Cw : 𝒜 ≃L[ℝ] 𝒜 := (coercive K μ cw).continuousLinearEquivOfBilin

theorem Cw_inner (x y : 𝒜) : ⟪cw.Cw K μ x, y⟫_ℝ = cw.form K μ x y :=
  (coercive K μ cw).continuousLinearEquivOfBilin_apply x y

/-- `C_w⁻¹` is symmetric. -/
theorem Cinv_symm (x y : 𝒜) :
    ⟪(cw.Cw K μ).symm x, y⟫_ℝ = ⟪x, (cw.Cw K μ).symm y⟫_ℝ := by
  set a := (cw.Cw K μ).symm x
  set b := (cw.Cw K μ).symm y
  have hx : x = cw.Cw K μ a := by simp [a]
  have hy : y = cw.Cw K μ b := by simp [b]
  rw [hy, real_inner_comm, Cw_inner, hx, Cw_inner, form_symm]

/-- `⟪C_w⁻¹u, u⟫ = B(a,a)` with `a = C_w⁻¹u`. -/
theorem Cinv_inner_self (u : 𝒜) :
    ⟪(cw.Cw K μ).symm u, u⟫_ℝ = cw.form K μ ((cw.Cw K μ).symm u) ((cw.Cw K μ).symm u) := by
  conv_lhs => rw [show u = cw.Cw K μ ((cw.Cw K μ).symm u) by simp]
  rw [real_inner_comm, Cw_inner]
  simp

end CurvWeight

/-! ## The whitened Hilbert space `(Γ, ⟪A·,·⟫)` for a positive symmetric `A` -/

/-- A bounded symmetric operator bounded below by `c₀ > 0`. -/
structure PosOp (𝒜 : Type*) [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] where
  op : 𝒜 →L[ℝ] 𝒜
  symm : ∀ x y, ⟪op x, y⟫_ℝ = ⟪x, op y⟫_ℝ
  c₀ : ℝ
  c₀_pos : 0 < c₀
  lower : ∀ x, c₀ * ‖x‖ ^ 2 ≤ ⟪op x, x⟫_ℝ

/-- `Γ` with the inner product `⟪A x, y⟫`. -/
def WSp {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] (_P : PosOp 𝒜) : Type _ := 𝒜

namespace WSp

variable (P : PosOp 𝒜)

instance : AddCommGroup (WSp P) := inferInstanceAs (AddCommGroup 𝒜)
instance : Module ℝ (WSp P) := inferInstanceAs (Module ℝ 𝒜)

/-- The identity, `Γ → WSp`. -/
def toW : 𝒜 ≃ₗ[ℝ] WSp P := LinearEquiv.refl ℝ 𝒜

instance core : InnerProductSpace.Core ℝ (WSp P) where
  inner x y := ⟪P.op ((toW P).symm x), (toW P).symm y⟫_ℝ
  conj_inner_symm x y := by
    simp only [conj_trivial]
    rw [P.symm, real_inner_comm]
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    exact (mul_nonneg P.c₀_pos.le (sq_nonneg _)).trans (P.lower _)
  add_left x y z := by simp only [map_add, inner_add_left]
  smul_left x y r := by simp only [map_smul, inner_smul_left, conj_trivial]
  definite x hx := by
    have h := P.lower ((toW P).symm x)
    have : ‖(toW P).symm x‖ ^ 2 ≤ 0 := by
      have hc := P.c₀_pos
      have : ⟪P.op ((toW P).symm x), (toW P).symm x⟫_ℝ = 0 := hx
      nlinarith [sq_nonneg ‖(toW P).symm x‖]
    have h0 : (toW P).symm x = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
      exact norm_eq_zero.mp this
    simpa using congrArg (toW P) h0

instance : NormedAddCommGroup (WSp P) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WSp P) _ _ _ (core P)
instance : InnerProductSpace ℝ (WSp P) := InnerProductSpace.ofCore (core P).toCore

theorem inner_def (x y : WSp P) : ⟪x, y⟫_ℝ = ⟪P.op ((toW P).symm x), (toW P).symm y⟫_ℝ := rfl

theorem norm_sq (x : 𝒜) : ‖toW P x‖ ^ 2 = ⟪P.op x, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_def]; rfl

theorem norm_toW_le (x : 𝒜) : ‖toW P x‖ ≤ Real.sqrt ‖P.op‖ * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (toW P x)), norm_sq,
    ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ⟪P.op x, x⟫_ℝ ≤ ‖P.op x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ ‖P.op‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (P.op.le_opNorm x) (norm_nonneg _)
    _ = ‖P.op‖ * ‖x‖ ^ 2 := by ring

theorem norm_le_toW (x : 𝒜) : ‖x‖ ≤ (Real.sqrt P.c₀)⁻¹ * ‖toW P x‖ := by
  have hc := P.c₀_pos
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc), ← Real.sqrt_sq (norm_nonneg (toW P x)), norm_sq,
    ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hc.le]
  exact Real.sqrt_le_sqrt (P.lower x)

/-- The identity as a continuous linear equivalence. -/
def toWL : 𝒜 ≃L[ℝ] WSp P :=
  (toW P).toContinuousLinearEquivOfBounds (Real.sqrt ‖P.op‖) (Real.sqrt P.c₀)⁻¹
    (norm_toW_le P) (fun x => norm_le_toW P ((toW P).symm x))

instance : CompleteSpace (WSp P) := by
  have ue : 𝒜 ≃ᵤ WSp P :=
    { toEquiv := (toWL P).toEquiv
      uniformContinuous_toFun := (toWL P : 𝒜 →L[ℝ] WSp P).uniformContinuous
      uniformContinuous_invFun := ((toWL P).symm : WSp P →L[ℝ] 𝒜).uniformContinuous }
  exact (UniformEquiv.completeSpace_iff ue).mp inferInstance

end WSp

namespace CurvWeight

variable (K : FeatureMap 𝒜 Z) (μ : Measure Z) [IsFiniteMeasure μ] (cw : CurvWeight Z)

/-- `‖C_w‖ + 1`, a bound for `C_w`. -/
def cwB : ℝ := ‖(cw.Cw K μ : 𝒜 →L[ℝ] 𝒜)‖ + 1

/-- **`C_w⁻¹` is positive symmetric**, bounded below by `c/(‖C_w‖+1)²`. -/
def CinvPos : PosOp 𝒜 where
  op := ((cw.Cw K μ).symm : 𝒜 →L[ℝ] 𝒜)
  symm := Cinv_symm K μ cw
  c₀ := cw.c / cw.cwB K μ ^ 2
  c₀_pos := by have := cw.c_pos; unfold cwB; positivity
  lower x := by
    set a := (cw.Cw K μ).symm x
    have hB : 0 < cw.cwB K μ := by unfold cwB; positivity
    have hx : ‖x‖ ≤ cw.cwB K μ * ‖a‖ := by
      calc ‖x‖ = ‖(cw.Cw K μ : 𝒜 →L[ℝ] 𝒜) a‖ := by simp [a]
        _ ≤ ‖(cw.Cw K μ : 𝒜 →L[ℝ] 𝒜)‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ cw.cwB K μ * ‖a‖ := by unfold cwB; nlinarith [norm_nonneg a]
    show cw.c / cw.cwB K μ ^ 2 * ‖x‖ ^ 2 ≤ ⟪(cw.Cw K μ).symm x, x⟫_ℝ
    rw [Cinv_inner_self]
    have hge := form_self_ge K μ cw a
    have : ‖x‖ ^ 2 ≤ cw.cwB K μ ^ 2 * ‖a‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg x) hx 2; nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [cw.c_pos]

/-- The whitened space for `‖·‖_{P,w,*}`. -/
abbrev DualW := WSp (cw.CinvPos K μ)

/-- **The printed dual norm is the whitened norm**:
`‖u‖_{P,w,*} = \sup_{‖δ‖_{P,w} ≤ 1} ⟪δ, u⟫ = ‖u‖_{C_w⁻¹}`. -/
theorem dualNorm_eq (u : 𝒜) :
    sSup ((fun δ : 𝒜 => ⟪δ, u⟫_ℝ) '' {δ | cw.form K μ δ δ ≤ 1}) =
      ‖WSp.toW (cw.CinvPos K μ) u‖ := by
  set P := cw.CinvPos K μ
  rw [← sup_inner_ball (WSp.toW P u)]
  congr 1
  ext r
  simp only [mem_image, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨WSp.toW P (cw.Cw K μ δ), ?_, ?_⟩
    · have : ‖WSp.toW P (cw.Cw K μ δ)‖ ^ 2 ≤ 1 := by
        rw [WSp.norm_sq]
        show ⟪(cw.Cw K μ).symm (cw.Cw K μ δ), cw.Cw K μ δ⟫_ℝ ≤ 1
        rw [ContinuousLinearEquiv.symm_apply_apply, real_inner_comm, Cw_inner]; exact hδ
      nlinarith [norm_nonneg (WSp.toW P (cw.Cw K μ δ))]
    · rw [WSp.inner_def]
      show ⟪(cw.Cw K μ).symm (cw.Cw K μ δ), u⟫_ℝ = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨δ', hδ', rfl⟩
    set δ := (cw.Cw K μ).symm ((WSp.toW P).symm δ')
    refine ⟨δ, ?_, ?_⟩
    · have h1 : ‖δ'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg δ']
      have h2 : ‖δ'‖ ^ 2 = cw.form K μ δ δ := by
        have e : δ' = WSp.toW P ((WSp.toW P).symm δ') := by simp
        rw [e, WSp.norm_sq]
        show ⟪(cw.Cw K μ).symm ((WSp.toW P).symm δ'), (WSp.toW P).symm δ'⟫_ℝ = _
        conv_lhs => rw [show (WSp.toW P).symm δ' = cw.Cw K μ δ by simp [δ]]
        rw [real_inner_comm, Cw_inner, ContinuousLinearEquiv.symm_apply_apply]
      linarith
    · rw [WSp.inner_def]
      show ⟪(cw.Cw K μ).symm ((WSp.toW P).symm δ'), u⟫_ℝ = _
      rfl

/-- **`d_η = \E‖k_Z‖²_{C_w⁻¹} = ∫⟪C_w⁻¹k_z, k_z⟫dm`** (the whitened second moment of the
feature; `= tr(C_w⁻¹Σ_w)` for `Σ_w = ∫ k_z ⊗ k_z dm`). -/
def dEff : ℝ := ∫ z, ⟪(cw.Cw K μ).symm (K.k z), K.k z⟫_ℝ ∂μ

theorem norm_sq_feature (z : Z) :
    ‖WSp.toW (cw.CinvPos K μ) (K.k z)‖ ^ 2 = ⟪(cw.Cw K μ).symm (K.k z), K.k z⟫_ℝ :=
  WSp.norm_sq _ _

end CurvWeight

namespace CurvWeight

variable (K : FeatureMap 𝒜 Z) (μ : Measure Z) [IsFiniteMeasure μ]

/-- `C_w` itself as a positive symmetric operator (inner product `B`). -/
def CwPos (cw : CurvWeight Z) : PosOp 𝒜 where
  op := (cw.Cw K μ : 𝒜 →L[ℝ] 𝒜)
  symm x y := by
    show ⟪cw.Cw K μ x, y⟫_ℝ = ⟪x, cw.Cw K μ y⟫_ℝ
    rw [Cw_inner, real_inner_comm, Cw_inner, form_symm]
  c₀ := cw.c
  c₀_pos := cw.c_pos
  lower x := by
    show cw.c * ‖x‖ ^ 2 ≤ ⟪cw.Cw K μ x, x⟫_ℝ
    rw [Cw_inner]; exact form_self_ge K μ cw x

/-- Cauchy–Schwarz for `B`. -/
theorem form_cs (cw : CurvWeight Z) (x y : 𝒜) :
    cw.form K μ x y ≤ Real.sqrt (cw.form K μ x x) * Real.sqrt (cw.form K μ y y) := by
  set P := cw.CwPos K μ
  have h := real_inner_le_norm (WSp.toW P x) (WSp.toW P y)
  have hx : ‖WSp.toW P x‖ = Real.sqrt (cw.form K μ x x) := by
    rw [← Real.sqrt_sq (norm_nonneg _), WSp.norm_sq]; show Real.sqrt ⟪cw.Cw K μ x, x⟫_ℝ = _
    rw [Cw_inner]
  have hy : ‖WSp.toW P y‖ = Real.sqrt (cw.form K μ y y) := by
    rw [← Real.sqrt_sq (norm_nonneg _), WSp.norm_sq]; show Real.sqrt ⟪cw.Cw K μ y, y⟫_ℝ = _
    rw [Cw_inner]
  rw [hx, hy] at h
  calc cw.form K μ x y = ⟪cw.Cw K μ x, y⟫_ℝ := (Cw_inner K μ cw x y).symm
    _ = ⟪WSp.toW P x, WSp.toW P y⟫_ℝ := rfl
    _ ≤ _ := h

theorem form_nonneg (cw : CurvWeight Z) (x : 𝒜) : 0 ≤ cw.form K μ x x :=
  (mul_nonneg cw.c_pos.le (sq_nonneg _)).trans (form_self_ge K μ cw x)

/-- **Monotonicity of `⟪C⁻¹u,u⟫` in the form**: if `B' ≤ λB` then
`⟪C_B⁻¹u,u⟫ ≤ λ⟪C_{B'}⁻¹u,u⟫`. -/
theorem Cinv_inner_le (cw cw' : CurvWeight Z) {lam : ℝ} (hlam : 0 ≤ lam)
    (hB : ∀ δ, cw'.form K μ δ δ ≤ lam * cw.form K μ δ δ) (u : 𝒜) :
    ⟪(cw.Cw K μ).symm u, u⟫_ℝ ≤ lam * ⟪(cw'.Cw K μ).symm u, u⟫_ℝ := by
  set a := (cw.Cw K μ).symm u
  set a' := (cw'.Cw K μ).symm u
  have hX : ⟪a, u⟫_ℝ = cw.form K μ a a := Cinv_inner_self K μ cw u
  have hX' : ⟪a', u⟫_ℝ = cw'.form K μ a' a' := Cinv_inner_self K μ cw' u
  -- `B(a,a) = ⟪a,u⟫ = ⟪a, C'a'⟫ = B'(a',a)`
  have hmix : cw.form K μ a a = cw'.form K μ a' a := by
    rw [← hX, show u = cw'.Cw K μ a' by simp [a'], real_inner_comm, Cw_inner]
  have hcs := form_cs K μ cw' a' a
  have h1 : Real.sqrt (cw'.form K μ a a) ≤ Real.sqrt lam * Real.sqrt (cw.form K μ a a) := by
    rw [← Real.sqrt_mul hlam]; exact Real.sqrt_le_sqrt (hB a)
  set X := cw.form K μ a a
  set X' := cw'.form K μ a' a'
  have hX0 : 0 ≤ X := form_nonneg K μ cw a
  have hX'0 : 0 ≤ X' := form_nonneg K μ cw' a'
  -- `X ≤ √X' · √λ · √X`, so `√X ≤ √λ √X'`
  have h2 : X ≤ Real.sqrt X' * (Real.sqrt lam * Real.sqrt X) :=
    calc X = cw'.form K μ a' a := hmix
      _ ≤ _ := hcs.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
  have h3 : Real.sqrt X ≤ Real.sqrt lam * Real.sqrt X' := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg X) with h0 | hpos
    · rw [← h0]; positivity
    · have : Real.sqrt X * Real.sqrt X ≤ (Real.sqrt lam * Real.sqrt X') * Real.sqrt X := by
        rw [Real.mul_self_sqrt hX0]; nlinarith
      exact le_of_mul_le_mul_right this hpos
  have h4 : X ≤ lam * X' := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg X) h3
    rwa [Real.mul_self_sqrt hX0, mul_mul_mul_comm, Real.mul_self_sqrt hlam,
      Real.mul_self_sqrt hX'0] at this
  rw [hX, hX']; exact h4

/-- **`d_η` comparison**: if `B' ≤ λB` then `d_η(B) ≤ λ d_η(B')`. -/
theorem dEff_le (hk : AEStronglyMeasurable K.k μ) (cw cw' : CurvWeight Z) {lam : ℝ} (hlam : 0 ≤ lam)
    (hB : ∀ δ, cw'.form K μ δ δ ≤ lam * cw.form K μ δ δ) :
    cw.dEff K μ ≤ lam * cw'.dEff K μ := by
  have hint : ∀ c : CurvWeight Z,
      Integrable (fun z => ⟪(c.Cw K μ).symm (K.k z), K.k z⟫_ℝ) μ := fun c =>
    Integrable.of_bound
      ((((c.Cw K μ).symm : 𝒜 →L[ℝ] 𝒜).continuous.inner continuous_id).comp_aestronglyMeasurable hk)
      (‖((c.Cw K μ).symm : 𝒜 →L[ℝ] 𝒜)‖ * K.κ ^ 2) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        calc |⟪(c.Cw K μ).symm (K.k z), K.k z⟫_ℝ| ≤ ‖(c.Cw K μ).symm (K.k z)‖ * ‖K.k z‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖((c.Cw K μ).symm : 𝒜 →L[ℝ] 𝒜)‖ * ‖K.k z‖ * ‖K.k z‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖((c.Cw K μ).symm : 𝒜 →L[ℝ] 𝒜)‖ * K.κ * K.κ := by
              have := K.bound z
              have h0 := norm_nonneg ((c.Cw K μ).symm : 𝒜 →L[ℝ] 𝒜)
              exact mul_le_mul (mul_le_mul_of_nonneg_left this h0) this (norm_nonneg _)
                (mul_nonneg h0 K.kappa_pos.le)
          _ = _ := by ring)
  simp only [dEff]
  rw [← integral_const_mul]
  exact integral_mono (hint cw) ((hint cw').const_mul lam) fun z => Cinv_inner_le K μ cw cw' hlam hB _

/-- `B_{cw} ≤ λB_{cw'}` when `w ≤ λw'` and `c ≤ λc'`. -/
theorem form_le_of (cw cw' : CurvWeight Z) {lam : ℝ}
    (hw : ∀ z, cw.w z ≤ lam * cw'.w z) (hc : cw.c ≤ lam * cw'.c) (δ : 𝒜) :
    cw.form K μ δ δ ≤ lam * cw'.form K μ δ δ := by
  simp only [form, real_inner_self_eq_norm_sq]
  have h1 : ∫ z, cw.w z * K.ev δ z * K.ev δ z ∂μ ≤ lam * ∫ z, cw'.w z * K.ev δ z * K.ev δ z ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_term K μ cw δ δ) ((integrable_term K μ cw' δ δ).const_mul _)
      fun z => ?_
    have := mul_self_nonneg (K.ev δ z)
    show cw.w z * K.ev δ z * K.ev δ z ≤ lam * (cw'.w z * K.ev δ z * K.ev δ z)
    nlinarith [hw z]
  have h2 : cw.c * ‖δ‖ ^ 2 ≤ lam * cw'.c * ‖δ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  nlinarith

-- ---- \ref{lem:bellman-chevet} (`d_{\eta_\Gamma} := \operatorname{tr}(\Sigma C^{-1})` in (M2)) ----
/-- **The two-sided `d_η` comparison.** The printed `d_η = tr(ΣC⁻¹) = ∫⟪C⁻¹k_z,k_z⟫dm` is `c1.dEff`
for the unweighted form (`w ≡ 1`, `c1.c = η_Γ`). The curvature-weighted `cw.dEff` that `Z_n` uses
(`w₀ ∈ [a, W]`) satisfies `d_η ≤ max(W, c/c₁)·d_η^w` and `d_η^w ≤ max(a⁻¹, c₁/c)·d_η`. -/
theorem dEff_two_sided (hk : AEStronglyMeasurable K.k μ) (cw c1 : CurvWeight Z) {a : ℝ}
    (ha : 0 < a) (hwa : ∀ z, a ≤ cw.w z) (h1 : ∀ z, c1.w z = 1) :
    c1.dEff K μ ≤ max cw.W (cw.c / c1.c) * cw.dEff K μ ∧
      cw.dEff K μ ≤ max a⁻¹ (c1.c / cw.c) * c1.dEff K μ := by
  have hc1 := c1.c_pos
  have hcw := cw.c_pos
  constructor
  · refine dEff_le K μ hk c1 cw (le_max_of_le_right (by positivity)) fun δ =>
      form_le_of K μ cw c1 (fun z => ?_) ?_ δ
    · rw [h1, mul_one]; exact (cw.le z).trans (le_max_left _ _)
    · calc cw.c = cw.c / c1.c * c1.c := by field_simp
        _ ≤ max cw.W (cw.c / c1.c) * c1.c :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hc1.le
  · refine dEff_le K μ hk cw c1 (le_max_of_le_left (by positivity)) fun δ =>
      form_le_of K μ c1 cw (fun z => ?_) ?_ δ
    · rw [h1]
      calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
        _ ≤ max a⁻¹ (c1.c / cw.c) * cw.w z :=
            mul_le_mul (le_max_left _ _) (hwa z) ha.le (le_max_of_le_left (by positivity))
    · calc c1.c = c1.c / cw.c * cw.c := by field_simp
        _ ≤ max a⁻¹ (c1.c / cw.c) * cw.c :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hcw.le

/-- **`‖C_w⁻¹‖ ≤ 1/c`.** -/
theorem norm_Cinv_le (cw : CurvWeight Z) :
    ‖((cw.Cw K μ).symm : 𝒜 →L[ℝ] 𝒜)‖ ≤ cw.c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr cw.c_pos.le) fun u => ?_
  set a := (cw.Cw K μ).symm u
  have h1 : cw.c * ‖a‖ ^ 2 ≤ ⟪a, u⟫_ℝ := by
    rw [Cinv_inner_self]; exact form_self_ge K μ cw a
  have h2 : ⟪a, u⟫_ℝ ≤ ‖a‖ * ‖u‖ := real_inner_le_norm _ _
  have hc := cw.c_pos
  show ‖a‖ ≤ cw.c⁻¹ * ‖u‖
  rw [le_inv_mul_iff₀ hc]
  rcases eq_or_lt_of_le (norm_nonneg a) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have : cw.c * ‖a‖ * ‖a‖ ≤ ‖u‖ * ‖a‖ := by nlinarith
    exact le_of_mul_le_mul_right this hpos

end CurvWeight

end SurvivalDynamics

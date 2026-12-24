import MixSobConv

/-!
# `\ref{lem:mixed-sobolev-properties}`, Part 2, step 2: the quotient Banach algebra

**The print says Banach algebra; it holds only under an equivalent norm.** The product bound of
step 1 carries the constant `C_s^D = Cmul s D`, so the quotient norm is submultiplicative only up
to `C_s^D`. Renorming by the left-regular operator norm gives a genuine Banach algebra.

* `IC s D ⊆ L2 D`: the closed complex subspace of elements vanishing on `[0,1]^D`.
* `EC s D = L2 D ⧸ IC s D`: the complex quotient, a complex Banach space.
* `HAlg s D`: the functions on the cube that `EC s D` represents, a subalgebra of `cube D → ℂ`.
  It is closed under products by `evC_conv`. `eqv s D : EC s D ≃ₗ[ℂ] HAlg s D` identifies the
  two.
* The norm of `HAlg s D` is `‖f‖ = ‖g ↦ f g‖`, the operator norm of multiplication on
  `EC s D`. Under it `HAlg s D` is a `NormedCommRing`, a `NormedAlgebra ℂ`, complete, and
  `‖1‖ = 1`. The norm is equivalent to the quotient norm: `‖eqv.symm f‖ ≤ ‖f‖ ≤ C_s^D ‖eqv.symm f‖`
  (`norm_symm_le`, `norm_le_Cmul`).
* `iota s D : Hmix s D → HAlg s D` complexifies the real space `H^s_mix([0,1]^D)` of
  `MixSobSpace`. `mulH s D` is the pointwise product on `Hmix s D`, and `oneH s D` is the
  constant `1`. `banach_algebra` collects the Banach-algebra facts for `Hmix s D`. Its product is
  bounded by `C_s^D` in the printed quotient norm. Under the equivalent norm `f ↦ ‖iota f‖` it is
  submultiplicative with unit of norm `1`.
-/

open Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)] (D : ℕ)

theorem zero_mem_cube : (0 : Fin D → ℝ) ∈ cube D :=
  Set.mem_univ_pi.mpr fun _ => ⟨le_rfl, zero_le_one⟩

/-! ## The complex vanishing subspace and the complex quotient -/

/-- `I_ℂ`: the complex elements vanishing on `[0,1]^D`. -/
def IC : Submodule ℂ (L2 D) where
  carrier := {a | ∀ x ∈ cube D, evC s a x = 0}
  add_mem' {a b} ha hb x hx := by rw [evC_add, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := evC_zero s x
  smul_mem' c a ha x hx := by rw [evC_smul, ha x hx, mul_zero]

instance isClosed_IC : IsClosed (IC s D : Set (L2 D)) := by
  have : (IC s D : Set (L2 D)) = ⋂ x ∈ cube D, {a | evC s a x = 0} := by
    ext a; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_eq (continuous_evC s x) continuous_const

/-- The complex quotient `H^s_mix(𝕋^D; ℂ) / I_ℂ`. -/
abbrev EC : Type := L2 D ⧸ IC s D

/-- Restriction to the cube, `a ↦ (x ↦ F_a(x))`. -/
def evCube : L2 D →ₗ[ℂ] (cube D → ℂ) where
  toFun a x := evC s a (x : Fin D → ℝ)
  map_add' a b := funext fun x => evC_add s a b x
  map_smul' c a := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    exact evC_smul s c a x

theorem evCube_apply (a : L2 D) (x : cube D) : evCube s D a x = evC s a (x : Fin D → ℝ) := rfl

theorem mem_IC_iff (a : L2 D) : a ∈ IC s D ↔ evCube s D a = 0 := by
  constructor
  · intro h; funext x; exact h x x.2
  · intro h x hx; exact congrFun h ⟨x, hx⟩

/-- An element of the complex quotient, as a function on the cube. -/
def evE : EC s D →ₗ[ℂ] (cube D → ℂ) :=
  (IC s D).liftQ (evCube s D) (by
    intro a ha; rw [LinearMap.mem_ker]; exact (mem_IC_iff s D a).mp ha)

theorem evE_mk (a : L2 D) : evE s D (Submodule.Quotient.mk a) = evCube s D a := rfl

theorem evE_injective : Function.Injective (evE s D) := by
  intro e e' h
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ e'
  rw [evE_mk, evE_mk] at h
  rw [Submodule.Quotient.eq, mem_IC_iff, map_sub, h, sub_self]

/-! ## The algebra of functions on the cube -/

/-- The functions on `[0,1]^D` that the complex quotient represents. They form a subalgebra of
`cube D → ℂ`, closed under products by `evC_conv`. -/
def Sset : Subalgebra ℂ (cube D → ℂ) where
  carrier := Set.range (evCube s D)
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨conv s a b, funext fun x => ?_⟩
    rw [Pi.mul_apply, evCube_apply, evCube_apply, evCube_apply]
    exact evC_conv s a b x
  one_mem' := by
    refine ⟨(oneL : L2 D), funext fun x => ?_⟩
    rw [evCube_apply, Pi.one_apply]
    exact evC_oneL s (x : Fin D → ℝ)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  algebraMap_mem' c := by
    refine ⟨c • (oneL : L2 D), funext fun x => ?_⟩
    rw [evCube_apply, evC_smul, evC_oneL, mul_one, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]

/-- The complex algebra `H^s_mix([0,1]^D; ℂ)`, as functions on the cube. -/
def HAlg : Type := Sset s D

instance : CommRing (HAlg s D) := inferInstanceAs (CommRing (Sset s D))

instance : Algebra ℂ (HAlg s D) := inferInstanceAs (Algebra ℂ (Sset s D))

variable {s D}

/-- The underlying function on the cube. -/
def HAlg.fn (f : HAlg s D) : cube D → ℂ := (f : Sset s D).1

@[simp] theorem HAlg.fn_mul (f g : HAlg s D) : (f * g).fn = f.fn * g.fn := rfl
@[simp] theorem HAlg.fn_one : (1 : HAlg s D).fn = 1 := rfl
@[simp] theorem HAlg.fn_zero : (0 : HAlg s D).fn = 0 := rfl
@[simp] theorem HAlg.fn_add (f g : HAlg s D) : (f + g).fn = f.fn + g.fn := rfl
@[simp] theorem HAlg.fn_sub (f g : HAlg s D) : (f - g).fn = f.fn - g.fn := rfl
@[simp] theorem HAlg.fn_smul (c : ℂ) (f : HAlg s D) : (c • f).fn = c • f.fn := rfl

theorem HAlg.fn_injective : Function.Injective (HAlg.fn : HAlg s D → cube D → ℂ) :=
  fun _ _ h => Subtype.ext h

theorem HAlg.ext {f g : HAlg s D} (h : f.fn = g.fn) : f = g := HAlg.fn_injective h

theorem HAlg.fn_mem (f : HAlg s D) : f.fn ∈ Sset s D := (f : Sset s D).2

variable (s D)

theorem evE_mem (e : EC s D) : evE s D e ∈ Sset s D := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  exact ⟨a, rfl⟩

/-- `EC s D → HAlg s D`. -/
def toAlg : EC s D →ₗ[ℂ] HAlg s D where
  toFun e := (⟨evE s D e, evE_mem s D e⟩ : Sset s D)
  map_add' e e' := Subtype.ext (map_add (evE s D) e e')
  map_smul' c e := Subtype.ext (map_smul (evE s D) c e)

theorem toAlg_bijective : Function.Bijective (toAlg s D) := by
  refine ⟨fun e e' h => evE_injective s D (congrArg HAlg.fn h), fun f => ?_⟩
  obtain ⟨a, ha⟩ := f.fn_mem
  exact ⟨Submodule.Quotient.mk a, HAlg.ext ha⟩

/-- The identification of the complex quotient with the algebra of functions. -/
def eqv : EC s D ≃ₗ[ℂ] HAlg s D := LinearEquiv.ofBijective (toAlg s D) (toAlg_bijective s D)

theorem eqv_fn (e : EC s D) : (eqv s D e).fn = evE s D e := rfl

/-- `a ↦ [F_a]`, from the periodic space to the algebra. -/
def qA : L2 D →ₗ[ℂ] HAlg s D := (eqv s D).toLinearMap ∘ₗ (IC s D).mkQ

theorem qA_fn (a : L2 D) (x : cube D) : (qA s D a).fn x = evC s a (x : Fin D → ℝ) := rfl

theorem qA_eq (a : L2 D) : qA s D a = eqv s D (Submodule.Quotient.mk a) := rfl

theorem qA_surjective : Function.Surjective (qA s D) := by
  intro f
  obtain ⟨e, rfl⟩ := (eqv s D).surjective f
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  exact ⟨a, rfl⟩

theorem qA_conv (a b : L2 D) : qA s D (conv s a b) = qA s D a * qA s D b :=
  HAlg.ext (funext fun x => evC_conv s a b x)

theorem qA_oneL : qA s D oneL = 1 :=
  HAlg.ext (funext fun x => by rw [qA_fn]; exact evC_oneL s (x : Fin D → ℝ))

/-! ## The product bound in the quotient norm -/

/-- `‖[F][G]‖ ≤ C_s^D ‖[F]‖ ‖[G]‖` in the complex quotient norm. -/
theorem norm_mul_le_quot (e e' : EC s D) :
    ‖(eqv s D).symm (eqv s D e * eqv s D e')‖ ≤ Cmul s D * ‖e‖ * ‖e'‖ := by
  have key : ∀ ε > 0, ‖(eqv s D).symm (eqv s D e * eqv s D e')‖ ≤
      Cmul s D * (‖e‖ + ε) * (‖e'‖ + ε) := by
    intro ε hε
    obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt e hε
    obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt e' hε
    rw [← qA_eq, ← qA_eq, ← qA_conv, qA_eq, LinearEquiv.symm_apply_apply]
    calc ‖(Submodule.Quotient.mk (conv s a b) : EC s D)‖ ≤ ‖conv s a b‖ :=
          Submodule.Quotient.norm_mk_le _ _
      _ ≤ Cmul s D * ‖a‖ * ‖b‖ := norm_conv_le s a b
      _ ≤ _ := by
          have hC := Cmul_nonneg s (D := D)
          exact mul_le_mul (mul_le_mul_of_nonneg_left ha.le hC) hb.le (norm_nonneg _)
            (mul_nonneg hC (add_nonneg (norm_nonneg _) hε.le))
  have hlim : Tendsto (fun ε : ℝ => Cmul s D * (‖e‖ + ε) * (‖e'‖ + ε)) (𝓝[>] 0)
      (𝓝 (Cmul s D * (‖e‖ + 0) * (‖e'‖ + 0))) :=
    ((continuous_const.mul (continuous_const.add continuous_id)).mul
      (continuous_const.add continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  simpa only [add_zero] using h

/-! ## The left-regular renorming -/

/-- Multiplication by `f`, as a bounded operator on the complex quotient. -/
def Lmul (f : HAlg s D) : EC s D →L[ℂ] EC s D :=
  LinearMap.mkContinuous
    { toFun := fun e => (eqv s D).symm (f * eqv s D e)
      map_add' := fun e e' => by simp only [map_add, mul_add]
      map_smul' := fun c e => by simp only [map_smul, mul_smul_comm, RingHom.id_apply] }
    (Cmul s D * ‖(eqv s D).symm f‖)
    (fun e => by
      have := norm_mul_le_quot s D ((eqv s D).symm f) e
      rwa [LinearEquiv.apply_symm_apply] at this)

theorem Lmul_apply (f : HAlg s D) (e : EC s D) :
    Lmul s D f e = (eqv s D).symm (f * eqv s D e) := rfl

theorem norm_Lmul_le (f : HAlg s D) : ‖Lmul s D f‖ ≤ Cmul s D * ‖(eqv s D).symm f‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (Cmul_nonneg s) (norm_nonneg _)) _

/-- The left-regular representation `HAlg s D →ₐ[ℂ] (EC s D →L[ℂ] EC s D)`. -/
def LmulHom : HAlg s D →ₐ[ℂ] (EC s D →L[ℂ] EC s D) where
  toFun := Lmul s D
  map_one' := by ext e; simp [Lmul_apply]
  map_mul' f g := by ext e; simp [Lmul_apply, mul_assoc]
  map_zero' := by ext e; simp [Lmul_apply]
  map_add' f g := by ext e; simp [Lmul_apply, add_mul]
  commutes' c := by ext e; simp [Lmul_apply, Algebra.algebraMap_eq_smul_one]

theorem LmulHom_apply (f : HAlg s D) : LmulHom s D f = Lmul s D f := rfl

theorem LmulHom_injective : Function.Injective (LmulHom s D) := by
  intro f g h
  have := congrArg (fun T : EC s D →L[ℂ] EC s D => eqv s D (T ((eqv s D).symm 1))) h
  simp only [LmulHom_apply, Lmul_apply, LinearEquiv.apply_symm_apply, mul_one] at this
  exact this

/-- `HAlg s D` with the left-regular norm `‖f‖ = ‖Lmul f‖`: a normed commutative ring. -/
instance : NormedCommRing (HAlg s D) :=
  { NormedRing.induced (HAlg s D) (EC s D →L[ℂ] EC s D) (LmulHom s D) (LmulHom_injective s D) with
    mul_comm := mul_comm }

instance : NormedAlgebra ℂ (HAlg s D) :=
  NormedAlgebra.induced ℂ (HAlg s D) (EC s D →L[ℂ] EC s D) (LmulHom s D)

theorem norm_def (f : HAlg s D) : ‖f‖ = ‖Lmul s D f‖ := rfl

instance : Nontrivial (HAlg s D) := ⟨⟨0, 1, fun h => by
  have := congrArg (fun f : HAlg s D => f.fn ⟨0, zero_mem_cube D⟩) h
  simp at this⟩⟩

instance : Nontrivial (EC s D) := (eqv s D).symm.injective.nontrivial

instance : NormOneClass (HAlg s D) := ⟨by
  rw [norm_def, ← LmulHom_apply, map_one]; exact norm_one⟩

theorem isometry_LmulHom : Isometry (LmulHom s D) :=
  AddMonoidHomClass.isometry_of_norm (LmulHom s D) fun _ => rfl

theorem range_LmulHom : Set.range (LmulHom s D) =
    {T | ∀ e, T e = Lmul s D (eqv s D e) (T ((eqv s D).symm 1))} := by
  ext T; constructor
  · rintro ⟨f, rfl⟩ e
    show (LmulHom s D f) e = Lmul s D (eqv s D e) ((LmulHom s D f) ((eqv s D).symm 1))
    rw [LmulHom_apply, Lmul_apply, Lmul_apply, Lmul_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, mul_one, mul_comm]
  · intro hT
    refine ⟨eqv s D (T ((eqv s D).symm 1)), ?_⟩
    ext e
    rw [LmulHom_apply, Lmul_apply, hT e, Lmul_apply, mul_comm]

theorem isClosed_range_LmulHom : IsClosed (Set.range (LmulHom s D)) := by
  rw [range_LmulHom]
  have : {T : EC s D →L[ℂ] EC s D | ∀ e, T e = Lmul s D (eqv s D e) (T ((eqv s D).symm 1))} =
      ⋂ e, {T | T e = Lmul s D (eqv s D e) (T ((eqv s D).symm 1))} := by
    ext T; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun e => isClosed_eq
    ((ContinuousLinearMap.apply ℂ (EC s D) e).continuous.congr fun _ => rfl)
    ((Lmul s D (eqv s D e)).continuous.comp
      ((ContinuousLinearMap.apply ℂ (EC s D) ((eqv s D).symm 1)).continuous.congr fun _ => rfl))

instance : CompleteSpace (HAlg s D) := by
  rw [completeSpace_iff_isComplete_range (isometry_LmulHom s D).isUniformInducing]
  exact (isClosed_range_LmulHom s D).isComplete

/-! ## Equivalence with the quotient norm -/

theorem eqv_symm_one : (eqv s D).symm 1 = Submodule.Quotient.mk oneL := by
  rw [LinearEquiv.symm_apply_eq, ← qA_eq, qA_oneL]

theorem norm_eqv_symm_one_le : ‖(eqv s D).symm (1 : HAlg s D)‖ ≤ 1 := by
  rw [eqv_symm_one]
  exact (Submodule.Quotient.norm_mk_le _ _).trans (le_of_eq norm_oneL)

/-- The quotient norm is at most the algebra norm. -/
theorem norm_symm_le (f : HAlg s D) : ‖(eqv s D).symm f‖ ≤ ‖f‖ := by
  have h : (eqv s D).symm f = Lmul s D f ((eqv s D).symm 1) := by
    rw [Lmul_apply, LinearEquiv.apply_symm_apply, mul_one]
  rw [h, norm_def]
  calc ‖Lmul s D f ((eqv s D).symm 1)‖ ≤ ‖Lmul s D f‖ * 1 :=
        (Lmul s D f).le_opNorm_of_le (norm_eqv_symm_one_le s D)
    _ = _ := mul_one _

/-- The algebra norm is at most `C_s^D` times the quotient norm. -/
theorem norm_le_Cmul (f : HAlg s D) : ‖f‖ ≤ Cmul s D * ‖(eqv s D).symm f‖ := norm_Lmul_le s D f

theorem norm_qA_le (a : L2 D) : ‖qA s D a‖ ≤ Cmul s D * ‖a‖ := by
  refine (norm_le_Cmul s D _).trans ?_
  rw [qA_eq, LinearEquiv.symm_apply_apply]
  exact mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le _ _) (Cmul_nonneg s)

/-! ## The real space `H^s_mix([0,1]^D)` inside the algebra -/

/-- The complexification `H^s_mix([0,1]^D) → HAlg s D`: `f ↦ (x ↦ f(x))`. -/
def iota (g : Hmix s D) : HAlg s D := qA s D ((toPerp s g : realSub D) : L2 D)

theorem iota_fn (g : Hmix s D) (x : cube D) :
    (iota s D g).fn x = (evalH s g (x : Fin D → ℝ) : ℂ) := by
  rw [iota, qA_fn, evC_real s (toPerp s g : realSub D).2, re_evC_psi]
  rfl

/-- An element of the algebra with real values on the cube comes from `H^s_mix([0,1]^D)`:
the real part of any representative is a real representative. -/
theorem exists_real_of_fn (f : HAlg s D) :
    ∃ g : Hmix s D, ∀ (x : Fin D → ℝ) (hx : x ∈ cube D), evalH s g x = (f.fn ⟨x, hx⟩).re := by
  obtain ⟨b, rfl⟩ := qA_surjective s D f
  refine ⟨mkH s (realPart b), fun x hx => ?_⟩
  rw [evalH_mk s _ hx, inner_psi_realPart, qA_fn]

theorem norm_refl (a : L2 D) : ‖refl a‖ = ‖a‖ := by
  have h : ‖refl a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [norm_sq_L2, norm_sq_L2]
    simp_rw [refl_apply, Complex.norm_conj]
    exact (Equiv.neg (Fin D → ℤ)).tsum_eq (fun k => ‖(a : L2 D) k‖ ^ 2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem norm_realPart_le (b : L2 D) : ‖realPart b‖ ≤ ‖b‖ := by
  show ‖(1 / 2 : ℂ) • (b + refl b)‖ ≤ ‖b‖
  rw [norm_smul]
  calc ‖(1 / 2 : ℂ)‖ * ‖b + refl b‖ ≤ ‖(1 / 2 : ℂ)‖ * (‖b‖ + ‖refl b‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = ‖b‖ := by
        have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [norm_refl, h2]; ring

/-- The real quotient norm is at most the complex quotient norm. -/
theorem norm_le_norm_mk (g : Hmix s D) :
    ‖g‖ ≤ ‖(Submodule.Quotient.mk ((toPerp s g : realSub D) : L2 D) : EC s D)‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨b, hb, hbn⟩ := Submodule.Quotient.norm_mk_lt
    (Submodule.Quotient.mk ((toPerp s g : realSub D) : L2 D) : EC s D) hε
  have hg : mkH s (realPart b) = g := by
    conv_rhs => rw [← mkH_toPerp s g]
    rw [mkH_eq_iff, mem_Vsub]
    intro x hx
    rw [inner_sub_right, inner_psi_realPart, ← re_evC_psi]
    have h0 := (Submodule.Quotient.eq (IC s D)).mp hb x hx
    rw [evC_sub, sub_eq_zero] at h0
    rw [h0, sub_self]
  calc ‖g‖ = ‖mkH s (realPart b)‖ := by rw [hg]
    _ ≤ ‖realPart b‖ := norm_mkH_le s _
    _ ≤ ‖b‖ := norm_realPart_le D b
    _ < _ := hbn

/-- The pointwise product on `H^s_mix([0,1]^D)`. -/
def mulH (f g : Hmix s D) : Hmix s D :=
  mkH s (realPart (conv s ((toPerp s f : realSub D) : L2 D) ((toPerp s g : realSub D) : L2 D)))

theorem oneL_mem : (oneL : L2 D) ∈ realSub D := by
  show ∀ k, (oneL : L2 D) (-k) = conj ((oneL : L2 D) k)
  intro k
  simp only [oneL, lp.coeFn_single]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [Pi.single_eq_of_ne (neg_ne_zero.mpr hk), Pi.single_eq_of_ne hk, map_zero]

/-- The constant `1` in `H^s_mix([0,1]^D)`. -/
def oneH : Hmix s D := mkH s ⟨oneL, oneL_mem D⟩

theorem evalH_oneH {x : Fin D → ℝ} (hx : x ∈ cube D) : evalH s (oneH s D) x = 1 := by
  rw [oneH, evalH_mk s _ hx, ← re_evC_psi]
  show (evC s oneL x).re = 1
  rw [evC_oneL, Complex.one_re]

theorem evalH_mulH (f g : Hmix s D) {x : Fin D → ℝ} (hx : x ∈ cube D) :
    evalH s (mulH s D f g) x = evalH s f x * evalH s g x := by
  rw [mulH, evalH_mk s _ hx, inner_psi_realPart, evC_conv,
    evC_real s (toPerp s f : realSub D).2, evC_real s (toPerp s g : realSub D).2, re_evC_psi,
    re_evC_psi, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem norm_mulH_le (f g : Hmix s D) : ‖mulH s D f g‖ ≤ Cmul s D * ‖f‖ * ‖g‖ := by
  refine (norm_mkH_le s _).trans ((norm_realPart_le D _).trans ((norm_conv_le s _ _).trans ?_))
  have hf : ‖((toPerp s f : realSub D) : L2 D)‖ = ‖f‖ := norm_toPerp s f
  have hg : ‖((toPerp s g : realSub D) : L2 D)‖ = ‖g‖ := norm_toPerp s g
  exact le_of_eq (by rw [hf, hg])

theorem iota_ext {f : Hmix s D} {F : HAlg s D}
    (h : ∀ x : cube D, F.fn x = (evalH s f (x : Fin D → ℝ) : ℂ)) : iota s D f = F :=
  HAlg.ext (funext fun x => by rw [iota_fn, h x])

theorem iota_mulH (f g : Hmix s D) : iota s D (mulH s D f g) = iota s D f * iota s D g :=
  iota_ext s D fun x => by
    rw [HAlg.fn_mul, Pi.mul_apply, iota_fn, iota_fn, evalH_mulH s D f g x.2, Complex.ofReal_mul]

theorem iota_oneH : iota s D (oneH s D) = 1 :=
  iota_ext s D fun x => by rw [HAlg.fn_one, Pi.one_apply, evalH_oneH s D x.2, Complex.ofReal_one]

theorem norm_iota_le (g : Hmix s D) : ‖iota s D g‖ ≤ Cmul s D * ‖g‖ := by
  refine (norm_qA_le s D _).trans (le_of_eq ?_)
  have : ‖((toPerp s g : realSub D) : L2 D)‖ = ‖g‖ := norm_toPerp s g
  rw [this]

theorem norm_le_norm_iota (g : Hmix s D) : ‖g‖ ≤ ‖iota s D g‖ := by
  refine (norm_le_norm_mk s D g).trans ?_
  have h := norm_symm_le s D (iota s D g)
  rwa [iota, qA_eq, LinearEquiv.symm_apply_apply] at h

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> \item \emph{(Banach algebra and holomorphic functional calculus.)}
--> $H_{\mathrm{mix}}^s([0,1]^D)$ is a unital commutative Banach algebra
--> Its closed ideal $I_{[0,1]^D} := \{F \in H_{\mathrm{mix}}^s(\mathbb{T}^D) : F|_{[0,1]^D} \equiv 0\}$ gives the quotient Banach algebra $H_{\mathrm{mix}}^s([0,1]^D) = H_{\mathrm{mix}}^s(\mathbb{T}^D) / I_{[0,1]^D}$.
/-- Part 2, Banach algebra. **The print says Banach algebra; it holds only under an equivalent
norm.** Pointwise products stay in `H^s_mix([0,1]^D)`, with
`‖fg‖ ≤ C_s^D ‖f‖ ‖g‖` in the printed quotient norm, and the constant `1` lies in the space.
Under the equivalent norm `N f := ‖iota f‖` (`‖f‖ ≤ N f ≤ C_s^D ‖f‖`) the product is
submultiplicative and `N 1 = 1`; `H^s_mix([0,1]^D)` is complete under `N`, since `N` is
equivalent to the complete quotient norm. Its complexification `HAlg s D` is a complete
`NormedCommRing` and `NormedAlgebra ℂ` with `‖1‖ = 1` (the instances above). -/
theorem banach_algebra :
    (∀ f g : Hmix s D, ∀ x ∈ cube D, evalH s (mulH s D f g) x = evalH s f x * evalH s g x) ∧
    (∀ f g : Hmix s D, ‖mulH s D f g‖ ≤ Cmul s D * ‖f‖ * ‖g‖) ∧
    (∀ x ∈ cube D, evalH s (oneH s D) x = 1) ∧
    (∀ f g : Hmix s D, ‖iota s D (mulH s D f g)‖ ≤ ‖iota s D f‖ * ‖iota s D g‖) ∧
    ‖iota s D (oneH s D)‖ = 1 ∧
    (∀ f : Hmix s D, ‖f‖ ≤ ‖iota s D f‖ ∧ ‖iota s D f‖ ≤ Cmul s D * ‖f‖) :=
  ⟨fun f g _ hx => evalH_mulH s D f g hx, norm_mulH_le s D, fun _ hx => evalH_oneH s D hx,
    fun f g => by rw [iota_mulH]; exact norm_mul_le _ _, by rw [iota_oneH, norm_one],
    fun f => ⟨norm_le_norm_iota s D f, norm_iota_le s D f⟩⟩

/-- The complexified algebra is a genuine unital Banach algebra under the left-regular norm. -/
theorem halg_banach :
    CompleteSpace (HAlg s D) ∧ NormOneClass (HAlg s D) ∧
      ∀ f g : HAlg s D, ‖f * g‖ ≤ ‖f‖ * ‖g‖ :=
  ⟨inferInstance, inferInstance, norm_mul_le⟩

end MixSob
end SurvivalDynamics

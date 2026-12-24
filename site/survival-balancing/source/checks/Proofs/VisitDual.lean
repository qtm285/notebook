import VisitRho

/-!
# `DualData` for the visits weight problem (M1e bridge, part 3)

For a finite law `Q` of one record whose states lie in the cube `Q`-a.e. (the population law, or
the empirical measure of a sample), `DualV Q` has
* `ℓ0(h) = Q[h_0(X_0)]`;
* `L h` the Riesz representer of `g ↦ Q[∑_t g_t(X_t) I_t\{h_t(X_t) − h_{t+1}(X_{t+1})\}]`;
* `ρ = rhoV`.

Then `ell (popAvg Q) (ι g) (ι h) = (DualV Q).ell g h` (`ell_iota`), the printed imbalance.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

variable (s : ℝ) [Fact (1 / 2 < s)]

theorem evalH_add {D : ℕ} (g g' : Hmix s D) (x : Fin D → ℝ) :
    evalH s (g + g') x = evalH s g x + evalH s g' x := by
  simp only [evalH, map_add, Submodule.coe_add, inner_add_right]

theorem evalH_smul {D : ℕ} (c : ℝ) (g : Hmix s D) (x : Fin D → ℝ) :
    evalH s (c • g) x = c * evalH s g x := by
  simp only [evalH, map_smul, Submodule.coe_smul, inner_smul_right]

variable {k : ℕ} {d : Fin (k + 1) → ℕ}

theorem iota_add (g g' : GammaV s d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) :
    iota s (g + g') t x = iota s g t x + iota s g' t x := evalH_add s _ _ x

theorem iota_smul (c : ℝ) (g : GammaV s d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) :
    iota s (c • g) t x = c * iota s g t x := evalH_smul s c _ x

theorem nextVal_iota_add (g g' : GammaV s d) (o : Obs k d) (t : Fin (k + 1)) :
    nextVal (iota s (g + g')) o t = nextVal (iota s g) o t + nextVal (iota s g') o t := by
  unfold nextVal; split_ifs
  · exact iota_add s g g' _ _
  · ring

theorem nextVal_iota_smul (c : ℝ) (g : GammaV s d) (o : Obs k d) (t : Fin (k + 1)) :
    nextVal (iota s (c • g)) o t = c * nextVal (iota s g) o t := by
  unfold nextVal; split_ifs
  · exact iota_smul s c g _ _
  · ring

theorem abs_iota_le (g : GammaV s d) (t : Fin (k + 1)) {y : Fin (d t) → ℝ} (hy : y ∈ cube (d t)) :
    |iota s g t y| ≤ (KV (d := d) s).κ * ‖g‖ := by
  rw [show iota s g t y = (KV (d := d) s).ev g (padState t y, (t : ℕ)) from (ev_KV_pad s g t hy).symm]
  exact (KV (d := d) s).abs_ev_le g _

/-- The record lies in the cube at every visit. -/
def InCube (o : Obs k d) : Prop := ∀ t, o.1 t ∈ cube (d t)

theorem abs_nextVal_le (g : GammaV s d) {o : Obs k d} (ho : InCube o) (t : Fin (k + 1)) :
    |nextVal (iota s g) o t| ≤ (KV (d := d) s).κ * ‖g‖ := by
  unfold nextVal; split_ifs
  · exact abs_iota_le s g _ (ho _)
  · rw [abs_zero]; exact mul_nonneg (KV (d := d) s).kappa_pos.le (norm_nonneg _)

theorem measurable_iota_state (g : GammaV s d) (t : Fin (k + 1)) :
    Measurable fun o : Obs k d => iota s g t (o.1 t) :=
  (continuous_evalH s _).measurable.comp ((measurable_pi_apply t).comp measurable_fst)

theorem measurable_nextVal_iota (g : GammaV s d) (t : Fin (k + 1)) :
    Measurable fun o : Obs k d => nextVal (iota s g) o t := by
  by_cases ht : t.val + 1 < k + 1
  · simp only [nextVal, ht, ↓reduceDIte]; exact measurable_iota_state s g _
  · simp only [nextVal, ht, ↓reduceDIte]; exact measurable_const

theorem measurable_ind_regB (t : Fin (k + 1)) : Measurable fun o : Obs k d => ind (regB o t) := by
  simp only [ind]
  exact Measurable.ite (measurableSet_regB t) measurable_const measurable_const

/-- `w_t(h)(o) = I_t\{h_t(X_t) − h_{t+1}(X_{t+1})\}`. -/
def wV (h : GammaV s d) (o : Obs k d) (t : Fin (k + 1)) : ℝ :=
  ind (regB o t) * (iota s h t (o.1 t) - nextVal (iota s h) o t)

theorem measurable_wV (h : GammaV s d) (t : Fin (k + 1)) :
    Measurable fun o : Obs k d => wV s h o t :=
  (measurable_ind_regB t).mul ((measurable_iota_state s h t).sub (measurable_nextVal_iota s h t))

theorem abs_wV_le (h : GammaV s d) {o : Obs k d} (ho : InCube o) (t : Fin (k + 1)) :
    |wV s h o t| ≤ 2 * ((KV (d := d) s).κ * ‖h‖) := by
  have hi : |ind (regB o t)| ≤ 1 := by unfold ind; split_ifs <;> simp
  have h1 := abs_iota_le s h t (ho t)
  have h2 := abs_nextVal_le s h ho t
  calc |wV s h o t| = |ind (regB o t)| * |iota s h t (o.1 t) - nextVal (iota s h) o t| := abs_mul _ _
    _ ≤ 1 * (|iota s h t (o.1 t)| + |nextVal (iota s h) o t|) :=
        mul_le_mul hi (abs_sub _ _) (abs_nonneg _) zero_le_one
    _ ≤ 2 * ((KV (d := d) s).κ * ‖h‖) := by linarith

theorem wV_add (h h' : GammaV s d) (o : Obs k d) (t : Fin (k + 1)) :
    wV s (h + h') o t = wV s h o t + wV s h' o t := by
  simp only [wV, iota_add, nextVal_iota_add]; ring

theorem wV_smul (c : ℝ) (h : GammaV s d) (o : Obs k d) (t : Fin (k + 1)) :
    wV s (c • h) o t = c * wV s h o t := by
  simp only [wV, iota_smul, nextVal_iota_smul]; ring

variable (Q : Measure (Obs k d)) [IsFiniteMeasure Q]

/-- The `γ`-integrand `∑_t g_t(X_t) w_t(h)`. -/
def Fint (h g : GammaV s d) (o : Obs k d) : ℝ := ∑ t, iota s g t (o.1 t) * wV s h o t

theorem integrable_Fint (hQ : ∀ᵐ o ∂Q, InCube o) (h g : GammaV s d) :
    Integrable (Fint s h g) Q := by
  refine Integrable.of_bound (Finset.measurable_sum _ fun t _ =>
      (measurable_iota_state s g t).mul (measurable_wV s h t)).aestronglyMeasurable
    ((k + 1) * (((KV (d := d) s).κ * ‖g‖) * (2 * ((KV (d := d) s).κ * ‖h‖)))) (hQ.mono fun o ho => ?_)
  rw [Real.norm_eq_abs]
  calc |Fint s h g o| ≤ ∑ t, |iota s g t (o.1 t) * wV s h o t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin (k + 1), ((KV (d := d) s).κ * ‖g‖) * (2 * ((KV (d := d) s).κ * ‖h‖)) :=
        Finset.sum_le_sum fun t _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_iota_le s g t (ho t)) (abs_wV_le s h ho t) (abs_nonneg _)
            (mul_nonneg (KV (d := d) s).kappa_pos.le (norm_nonneg _))
    _ = _ := by simp

theorem integrable_h0 (hQ : ∀ᵐ o ∂Q, InCube o) (h : GammaV s d) :
    Integrable (fun o : Obs k d => iota s h 0 (o.1 0)) Q :=
  Integrable.of_bound (measurable_iota_state s h 0).aestronglyMeasurable ((KV (d := d) s).κ * ‖h‖)
    (hQ.mono fun o ho => by rw [Real.norm_eq_abs]; exact abs_iota_le s h 0 (ho 0))

variable (hQ : ∀ᵐ o ∂Q, InCube o)
include hQ

/-- `g ↦ Q[∑_t g_t(X_t) w_t(h)]`, linear. -/
def fLin (h : GammaV s d) : GammaV s d →ₗ[ℝ] ℝ where
  toFun g := ∫ o, Fint s h g o ∂Q
  map_add' g g' := by
    rw [← integral_add (integrable_Fint s Q hQ h g) (integrable_Fint s Q hQ h g')]
    congr 1; funext o
    simp only [Fint, iota_add, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; funext o
    simp only [Fint, iota_smul, Finset.mul_sum]; congr 1; funext t; ring

/-- The bound `|fLin h g| ≤ C_h‖g‖`. -/
def fBound (h : GammaV s d) : ℝ :=
  (k + 1) * ((KV (d := d) s).κ * (2 * ((KV (d := d) s).κ * ‖h‖))) * (Q univ).toReal

theorem fLin_bound (h g : GammaV s d) : ‖fLin s Q hQ h g‖ ≤ fBound s Q h * ‖g‖ := by
  show ‖∫ o, Fint s h g o ∂Q‖ ≤ _
  have hb : ∀ᵐ o ∂Q, ‖Fint s h g o‖ ≤ (k + 1) * (((KV (d := d) s).κ * ‖g‖) * (2 * ((KV (d := d) s).κ * ‖h‖))) :=
    hQ.mono fun o ho => by
      rw [Real.norm_eq_abs]
      calc |Fint s h g o| ≤ ∑ t, |iota s g t (o.1 t) * wV s h o t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin (k + 1), ((KV (d := d) s).κ * ‖g‖) * (2 * ((KV (d := d) s).κ * ‖h‖)) :=
            Finset.sum_le_sum fun t _ => by
              rw [abs_mul]
              exact mul_le_mul (abs_iota_le s g t (ho t)) (abs_wV_le s h ho t) (abs_nonneg _)
                (mul_nonneg (KV (d := d) s).kappa_pos.le (norm_nonneg _))
        _ = _ := by simp
  calc ‖∫ o, Fint s h g o ∂Q‖ ≤ (k + 1) * (((KV (d := d) s).κ * ‖g‖) * (2 * ((KV (d := d) s).κ * ‖h‖))) *
        (Q univ).toReal := norm_integral_le_of_norm_le_const hb
    _ = fBound s Q h * ‖g‖ := by simp only [fBound]; ring

/-- `fLin h` as a continuous linear functional. -/
def fCLM (h : GammaV s d) : GammaV s d →L[ℝ] ℝ :=
  (fLin s Q hQ h).mkContinuous (fBound s Q h) (fLin_bound s Q hQ h)

theorem fCLM_apply (h g : GammaV s d) : fCLM s Q hQ h g = ∫ o, Fint s h g o ∂Q := rfl

theorem fCLM_add (h h' : GammaV s d) : fCLM s Q hQ (h + h') = fCLM s Q hQ h + fCLM s Q hQ h' := by
  ext g
  rw [add_apply, fCLM_apply, fCLM_apply, fCLM_apply,
    ← integral_add (integrable_Fint s Q hQ h g) (integrable_Fint s Q hQ h' g)]
  congr 1; funext o
  simp only [Fint, wV_add, mul_add, Finset.sum_add_distrib]

theorem fCLM_smul (c : ℝ) (h : GammaV s d) : fCLM s Q hQ (c • h) = c • fCLM s Q hQ h := by
  ext g
  rw [smul_apply, fCLM_apply, fCLM_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; funext o
  simp only [Fint, wV_smul, Finset.mul_sum]; congr 1; funext t; ring

/-- `L h`, the Riesz representer of `fCLM h`. -/
def LV : GammaV s d →ₗ[ℝ] GammaV s d where
  toFun h := (InnerProductSpace.toDual ℝ (GammaV s d)).symm (fCLM s Q hQ h)
  map_add' h h' := by rw [fCLM_add, map_add]
  map_smul' c h := by rw [fCLM_smul, map_smul, RingHom.id_apply]

theorem inner_LV (g h : GammaV s d) : ⟪g, LV s Q hQ h⟫_ℝ = ∫ o, Fint s h g o ∂Q := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- `ℓ_0(h) = Q[h_0(X_0)]`. -/
def ℓ0V : GammaV s d →ₗ[ℝ] ℝ where
  toFun h := ∫ o, iota s h 0 (o.1 0) ∂Q
  map_add' h h' := by
    rw [← integral_add (integrable_h0 s Q hQ h) (integrable_h0 s Q hQ h')]
    congr 1; funext o; exact iota_add s h h' 0 _
  map_smul' c h := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; funext o; exact iota_smul s c h 0 _

/-- **`DualData` for the visits weight problem under the law `Q`.** -/
def DualV : DualData (GammaV s d) (GammaV s d) := ⟨LV s Q hQ, ℓ0V s Q hQ, rhoV s⟩

-- ---- \ref{eq:bellman-imbalance-main} ----
--> \ell_{\gamma,\hP}(h)
-->   &= \hP\, h_0(X_0)
-->   - \sum_{t=0}^{K-1}
-->     \hP\bigl[\gamma_t(X_t)\, I_t\,
-->       \{h_t(X_t) - h_{t+1}(X_{t+1})\}\bigr]
/-- **The printed imbalance at `ι(g), ι(h)` is the core `ℓ_g(h)`.** -/
theorem ell_iota (g h : GammaV s d) :
    ell (popAvg Q) (iota s g) (iota s h) = (DualV s Q hQ).ell g h := by
  simp only [ell, popAvg, DualData.ell, DualV]
  rw [inner_LV]
  show ∫ o, imbalanceTerm (iota s g) (iota s h) o ∂Q =
    ∫ o, iota s h 0 (o.1 0) ∂Q - ∫ o, Fint s h g o ∂Q
  rw [← integral_sub (integrable_h0 s Q hQ h) (integrable_Fint s Q hQ h g)]
  congr 1; funext o
  simp only [imbalanceTerm, Fint, wV]
  congr 1; refine Finset.sum_congr rfl fun t _ => ?_; ring

end VisitHilbert
end SurvivalDynamics

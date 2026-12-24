import VisitZn
import CoreHilbVar

/-!
# `lem:bellman-chevet` at visits, step 9: `Δ_n(q)`

`Δ_n(q) = (L_{\hP} − L_{\P})q − (∇\hat F(\tildeγ) − ∇F(\tildeγ)) = (\hP − \P)ξ` for the single-record
slot sum `ξ(O) = ∑_t I_t a_t(O) k_{(X_t,t)}` (`a_t` collects the coefficients of `Λ_O(q)` and of
`∇F_O(\tildeγ)`, both on-risk). With `|a_t| ≤ M'` (printed: "the single-slot components … are bounded"),
`\E‖Δ_n(q)‖_{P,w,*} ≤ K M' √(d_η/n)` (`Delta_visits`), by the Hilbert-space variance identity.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

variable (s : ℝ) [Fact (1 / 2 < s)] {k : ℕ} {d : Fin (k + 1) → ℕ}
variable (P : Measure (Obs k d)) [IsProbabilityMeasure P] (cw : CurvWeight (ZV d))

/-- The whitened slot sum `\widetilde{ξ}(O) = ∑_t I_t a_t(O) \widetilde{k}_{(X_t,t)}`. -/
def xiV (a : Fin (k + 1) → Obs k d → ℝ) (o : Obs k d) : WSp (PwV s P cw) :=
  ∑ t, (ind (regB o t) * a t o) • WSp.toW (PwV s P cw) (featV s (stateZ t o))

theorem stronglyMeasurable_xiV (a : Fin (k + 1) → Obs k d → ℝ) (ham : ∀ t, Measurable (a t)) :
    StronglyMeasurable (xiV s P cw a) := by
  have := Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin (k + 1))) fun t _ =>
    ((measurable_ind_regB t).mul (ham t)).stronglyMeasurable.smul
      ((continuous_wfeat s P cw t).comp_stronglyMeasurable
        ((measurable_pi_apply t).comp measurable_fst).stronglyMeasurable)
  convert this using 1
  funext o; rw [Finset.sum_apply]; rfl

theorem abs_ind_le (b : Bool) : |ind b| ≤ 1 := by unfold ind; split_ifs <;> simp

theorem ind_sq (b : Bool) : ind b ^ 2 = ind b := by unfold ind; split_ifs <;> simp

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by unfold ind; split_ifs <;> simp

theorem norm_xiV_le (a : Fin (k + 1) → Obs k d → ℝ) {M' : ℝ} (hM' : 0 ≤ M')
    (hab : ∀ t o, |a t o| ≤ M') (o : Obs k d) :
    ‖xiV s P cw a o‖ ≤ (k + 1) * M' * Vbd s P cw := by
  calc ‖xiV s P cw a o‖ ≤ ∑ t, ‖(ind (regB o t) * a t o) •
        WSp.toW (PwV s P cw) (featV s (stateZ t o))‖ := norm_sum_le _ _
    _ ≤ ∑ _t : Fin (k + 1), M' * Vbd s P cw := Finset.sum_le_sum fun t _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ (norm_wfeat_le s P cw _) (norm_nonneg _) hM'
        calc |ind (regB o t)| * |a t o| ≤ 1 * M' :=
              mul_le_mul (abs_ind_le _) (hab t o) (abs_nonneg _) zero_le_one
          _ = M' := one_mul _
    _ = (k + 1) * M' * Vbd s P cw := by simp; ring

theorem sq_norm_xiV_le (a : Fin (k + 1) → Obs k d → ℝ) {M' : ℝ} (hab : ∀ t o, |a t o| ≤ M')
    (o : Obs k d) :
    ‖xiV s P cw a o‖ ^ 2 ≤ (k + 1) * M' ^ 2 * ∑ t, ind (regB o t) * phiW s P cw (stateZ t o) := by
  set x : Fin (k + 1) → ℝ := fun t =>
    |ind (regB o t) * a t o| * ‖WSp.toW (PwV s P cw) (featV s (stateZ t o))‖
  have h1 : ‖xiV s P cw a o‖ ≤ ∑ t, x t := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : (∑ t, x t) ^ 2 ≤ (k + 1) * ∑ t, x t ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    simpa using this
  have h3 : ∀ t, x t ^ 2 ≤ M' ^ 2 * (ind (regB o t) * phiW s P cw (stateZ t o)) := fun t => by
    simp only [x, phiW, mul_pow, sq_abs]
    rw [ind_sq]
    have ha : a t o ^ 2 ≤ M' ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hab t o) 2
    have hi := ind_nonneg (regB o t)
    have hn := sq_nonneg ‖WSp.toW (PwV s P cw) (featV s (stateZ t o))‖
    nlinarith [mul_nonneg hi hn]
  have hx0 : 0 ≤ ∑ t, x t := Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  calc ‖xiV s P cw a o‖ ^ 2 ≤ (∑ t, x t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (k + 1) * ∑ t, x t ^ 2 := h2
    _ ≤ (k + 1) * ∑ t, M' ^ 2 * (ind (regB o t) * phiW s P cw (stateZ t o)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h3 t) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

-- ---- \ref{lem:bellman-chevet} (`Δ_n(q)`) ----
--> and whenever the single-slot components of $\Lambda_O(q) - \nabla F_O(\tilde\gamma)$ are bounded with conditional second moment controlled by $m$, $\E\|\Delta_n(q)\|_{P,w,*}/\sqrt{\eta_\Gamma} \lesssim \sqrt{d_{\eta_\Gamma}/(n\eta_\Gamma)}$.
/-- **`\E‖Δ_n(q)‖_{P,w,*} ≤ K M' √(d_η/n)`** (here `n·Δ_n`, so `√(n d_η)`): for bounded measurable slot
coefficients `|a_t| ≤ M'`. -/
theorem Delta_visits (a : Fin (k + 1) → Obs k d → ℝ) (ham : ∀ t, Measurable (a t)) {M' : ℝ}
    (hM' : 0 ≤ M') (hab : ∀ t o, |a t o| ≤ M') (n : ℕ) :
    ∫ o, ‖∑ i, (xiV s P cw a (o i) - ∫ x, xiV s P cw a x ∂P)‖ ∂(Measure.pi fun _ : Fin n => P) ≤
      (k + 1) * M' * Real.sqrt (n * cw.dEff (KV s) (mV P)) := by
  have hV : 0 ≤ Vbd s P cw := by
    unfold Vbd; have := (KV (d := d) s).kappa_pos; positivity
  refine (hilb_mean_le P (stronglyMeasurable_xiV s P cw a ham) (by positivity)
    (norm_xiV_le s P cw a hM' hab) n).trans ?_
  have hterm : ∀ t : Fin (k + 1), Integrable
      (fun o : Obs k d => ind (regB o t) * phiW s P cw (stateZ t o)) P := fun t =>
    Integrable.of_bound ((measurable_ind_regB t).mul
      ((measurable_phiW s P cw).comp (measurable_stateZ t))).aestronglyMeasurable
      (Vbd s P cw ^ 2) (Eventually.of_forall fun o => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |ind (regB o t)| * |phiW s P cw (stateZ t o)| ≤ 1 * Vbd s P cw ^ 2 :=
              mul_le_mul (abs_ind_le _) (phiW_le s P cw _) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _)
  have hsum : Integrable (fun o : Obs k d =>
      (k + 1) * M' ^ 2 * ∑ t, ind (regB o t) * phiW s P cw (stateZ t o)) P :=
    (integrable_finsetSum _ fun t _ => hterm t).const_mul _
  have hsq : Integrable (fun o => ‖xiV s P cw a o‖ ^ 2) P :=
    Integrable.of_bound ((continuous_pow 2).comp_stronglyMeasurable
      (stronglyMeasurable_xiV s P cw a ham).norm).aestronglyMeasurable
      (((k + 1) * M' * Vbd s P cw) ^ 2) (Eventually.of_forall fun o => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_xiV_le s P cw a hM' hab o) 2)
  have hE : ∫ o, ‖xiV s P cw a o‖ ^ 2 ∂P ≤ ((k + 1) * M') ^ 2 * cw.dEff (KV s) (mV P) := by
    calc ∫ o, ‖xiV s P cw a o‖ ^ 2 ∂P
        ≤ ∫ o, (k + 1) * M' ^ 2 * ∑ t, ind (regB o t) * phiW s P cw (stateZ t o) ∂P :=
          integral_mono hsq hsum fun o => sq_norm_xiV_le s P cw a hab o
      _ = (k + 1) * M' ^ 2 * ∑ t, ∫ o, ind (regB o t) * phiW s P cw (stateZ t o) ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun t _ => hterm t]
      _ = ((k + 1) * M') ^ 2 * cw.dEff (KV s) (mV P) := by
          rw [dEff_eq_slots]
          have : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp
  calc Real.sqrt (n * ∫ x, ‖xiV s P cw a x‖ ^ 2 ∂P)
      ≤ Real.sqrt (((k + 1) * M') ^ 2 * (n * cw.dEff (KV s) (mV P))) :=
        Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    _ = (k + 1) * M' * Real.sqrt (n * cw.dEff (KV s) (mV P)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end VisitHilbert
end SurvivalDynamics

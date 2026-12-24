import VisitStep9
import CoreHS
import VisitObjective

/-!
# (A2) at visits (`lem:bellman-chevet`, step 9)

`|(\hP − \P)[R_s w₀ δ²]| ≤ ‖δ‖²_{P,w}·D_n` with `D_n = n⁻¹‖∑_i(Ξ(O_i) − \E Ξ)‖_{HS}`, where
`Ξ(O) = K⁻¹∑_t I_t w₀ ι(\widetilde{k}_{(X_t,t)})` in the Hilbert–Schmidt space (`A2_det`). On
`\{D_n ≤ 1/4\}`, (A2) holds: `|(\hP − \P)[R_s w₀ δ²]| ≤ ½\P[R_s w₀ δ²] + (c/4)‖δ‖²`. By Markov and the
variance identity, `\P(D_n > 1/4) ≤ 4W·V·√(d_η/n)` (`A2_prob`), with `V² = ‖C_w⁻¹‖κ² ≤ κ²/c`. So (A2)
holds with probability tending to one whenever `d_η/(nη_Γ) → 0`, the condition of the theorem.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

variable (s : ℝ) [Fact (1 / 2 < s)] {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- **Integration against the on-risk measure by slots**:
`∫ f dm(Q) = K⁻¹∑_t ∫ I_t f(X_t, t) dQ`, for bounded measurable `f`. -/
theorem integral_mV (Q : Measure (Obs k d)) [IsFiniteMeasure Q] {f : ZV d → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂(mV Q) = ((k : ℝ) + 1)⁻¹ * ∑ t, ∫ o, ind (regB o t) * f (stateZ t o) ∂Q := by
  have hfin : ∀ t : Fin (k + 1),
      Integrable f ((Q.restrict {o | regB o t = true}).map (stateZ t)) := fun t =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z)
  rw [mV, integral_smul_measure, integral_finsetSum_measure fun t _ => hfin t, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_map (measurable_stateZ t).aemeasurable hf.aestronglyMeasurable,
    ← integral_indicator (measurableSet_regB t)]
  refine integral_congr_ae (Eventually.of_forall fun o => ?_)
  by_cases hr : regB o t = true
  · simp [indicator, hr, ind]
  · simp [indicator, hr, ind]

variable (P : Measure (Obs k d)) [IsProbabilityMeasure P] (cw : CurvWeight (ZV d))

/-- `Ξ(O) = K⁻¹∑_t I_t w₀(X_t,t) ι(\widetilde{k}_{(X_t,t)})`. -/
def XiV (o : Obs k d) : HS (WSp (PwV s P cw)) :=
  ((k : ℝ) + 1)⁻¹ • ∑ t, (ind (regB o t) * cw.w (stateZ t o)) •
    rk1 (WSp.toW (PwV s P cw) (featV s (stateZ t o)))

theorem stronglyMeasurable_XiV : StronglyMeasurable (XiV s P cw) := by
  have := Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin (k + 1))) fun t _ =>
    ((measurable_ind_regB t).mul (cw.meas.comp (measurable_stateZ t))).stronglyMeasurable.smul
      ((continuous_rk1.comp (continuous_wfeat s P cw t)).comp_stronglyMeasurable
        ((measurable_pi_apply t).comp measurable_fst).stronglyMeasurable)
  have h2 := this.const_smul ((k : ℝ) + 1)⁻¹
  convert h2 using 1
  funext o; simp only [XiV, Pi.smul_apply, Finset.sum_apply]; rfl

/-- `δ' = \widetilde{C_wδ}`: `⟪δ', \widetilde{x}⟫ = ⟪δ, x⟫`. -/
theorem inner_whiten (δ x : GammaV s d) :
    ⟪WSp.toW (PwV s P cw) (cw.Cw (KV s) (mV P) δ), WSp.toW (PwV s P cw) x⟫_ℝ = ⟪δ, x⟫_ℝ := by
  rw [WSp.inner_def]
  show ⟪(cw.Cw (KV s) (mV P)).symm (cw.Cw (KV s) (mV P) δ), x⟫_ℝ = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- `‖δ'‖² = ‖δ‖²_{P,w}`. -/
theorem norm_whiten_sq (δ : GammaV s d) :
    ‖WSp.toW (PwV s P cw) (cw.Cw (KV s) (mV P) δ)‖ ^ 2 = cw.form (KV s) (mV P) δ δ := by
  rw [WSp.norm_sq]
  show ⟪(cw.Cw (KV s) (mV P)).symm (cw.Cw (KV s) (mV P) δ), cw.Cw (KV s) (mV P) δ⟫_ℝ = _
  rw [ContinuousLinearEquiv.symm_apply_apply, real_inner_comm, CurvWeight.Cw_inner]

/-- The quadratic part `Q_μ(δ) = ∫ w₀ δ² dm(μ)`. -/
def Qf (Q : Measure (Obs k d)) (δ : GammaV s d) : ℝ :=
  ∫ z, cw.w z * (KV s).ev δ z * (KV s).ev δ z ∂(mV Q)

theorem inner_rk1_XiV (δ : GammaV s d) (o : Obs k d) :
    ⟪rk1 (WSp.toW (PwV s P cw) (cw.Cw (KV s) (mV P) δ)), XiV s P cw o⟫_ℝ =
      ((k : ℝ) + 1)⁻¹ * ∑ t, ind (regB o t) *
        (cw.w (stateZ t o) * (KV s).ev δ (stateZ t o) * (KV s).ev δ (stateZ t o)) := by
  simp only [XiV, inner_smul_right, inner_sum, inner_rk1, inner_whiten]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  show ind (regB o t) * cw.w (stateZ t o) * ⟪δ, featV s (stateZ t o)⟫_ℝ ^ 2 = _
  have : (KV s).ev δ (stateZ t o) = ⟪δ, featV s (stateZ t o)⟫_ℝ := rfl
  rw [this]; ring

theorem norm_XiV_le (o : Obs k d) : ‖XiV s P cw o‖ ≤ cw.W * Vbd s P cw ^ 2 := by
  have hW0 : 0 ≤ cw.W := (cw.nonneg (0, 0)).trans (cw.le _)
  have hK : ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
  calc ‖XiV s P cw o‖ ≤ ((k : ℝ) + 1)⁻¹ * ∑ t, ‖(ind (regB o t) * cw.w (stateZ t o)) •
        rk1 (WSp.toW (PwV s P cw) (featV s (stateZ t o)))‖ := by
        rw [XiV, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((k : ℝ) + 1)⁻¹ * ∑ _t : Fin (k + 1), cw.W * Vbd s P cw ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, norm_rk1, abs_of_nonneg (cw.nonneg _)]
        refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (norm_wfeat_le s P cw _) 2)
          (sq_nonneg _) hW0
        calc |ind (regB o t)| * cw.w (stateZ t o) ≤ 1 * cw.W :=
              mul_le_mul (abs_ind_le _) (cw.le _) (cw.nonneg _) zero_le_one
          _ = cw.W := one_mul _
    _ = cw.W * Vbd s P cw ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [← mul_assoc, hK, one_mul]

theorem integrable_XiV (Q : Measure (Obs k d)) [IsFiniteMeasure Q] : Integrable (XiV s P cw) Q :=
  Integrable.of_bound (stronglyMeasurable_XiV s P cw).aestronglyMeasurable _
    (Eventually.of_forall (norm_XiV_le s P cw))

theorem measurable_wevev (δ : GammaV s d) :
    Measurable fun z => cw.w z * (KV s).ev δ z * (KV s).ev δ z :=
  (cw.meas.mul ((KV s).meas δ)).mul ((KV s).meas δ)

theorem abs_wevev_le (δ : GammaV s d) (z : ZV d) :
    |cw.w z * (KV s).ev δ z * (KV s).ev δ z| ≤ cw.W * ((KV (d := d) s).κ * ‖δ‖) ^ 2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg (cw.nonneg z), mul_assoc, ← sq]
  rw [sq_abs]
  have hW0 : 0 ≤ cw.W := (cw.nonneg z).trans (cw.le z)
  refine mul_le_mul (cw.le z) ?_ (sq_nonneg _) hW0
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((KV s).abs_ev_le δ z) 2

/-- **`Q_μ(δ) = ⟪ιδ', \E_μΞ⟫`.** -/
theorem Qf_eq_inner (Q : Measure (Obs k d)) [IsFiniteMeasure Q] (δ : GammaV s d) :
    Qf s cw Q δ = ⟪rk1 (WSp.toW (PwV s P cw) (cw.Cw (KV s) (mV P) δ)), ∫ o, XiV s P cw o ∂Q⟫_ℝ := by
  rw [← integral_inner (integrable_XiV s P cw Q), Qf,
    integral_mV Q (measurable_wevev s cw δ) (abs_wevev_le s cw δ)]
  simp_rw [inner_rk1_XiV]
  have hterm : ∀ t : Fin (k + 1), Integrable (fun o : Obs k d => ind (regB o t) *
      (cw.w (stateZ t o) * (KV s).ev δ (stateZ t o) * (KV s).ev δ (stateZ t o))) Q := fun t =>
    Integrable.of_bound ((measurable_ind_regB t).mul
      ((measurable_wevev s cw δ).comp (measurable_stateZ t))).aestronglyMeasurable
      (cw.W * ((KV (d := d) s).κ * ‖δ‖) ^ 2) (Eventually.of_forall fun o => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |ind (regB o t)| * |cw.w (stateZ t o) * (KV s).ev δ (stateZ t o) *
              (KV s).ev δ (stateZ t o)| ≤ 1 * (cw.W * ((KV (d := d) s).κ * ‖δ‖) ^ 2) :=
              mul_le_mul (abs_ind_le _) (abs_wevev_le s cw δ _) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _)
  rw [integral_const_mul, integral_finsetSum _ fun t _ => hterm t]

theorem integral_XiV_empQ {n : ℕ} (o : Fin n → Obs k d) :
    ∫ x, XiV s P cw x ∂(empQ o) = (n : ℝ)⁻¹ • ∑ i, XiV s P cw (o i) := by
  rw [empQ, integral_smul_measure, integral_finsetSum_measure fun i _ =>
    integrable_XiV s P cw (Measure.dirac (o i)), ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [integral_dirac]

/-- **The deterministic (A2) inequality**: `|(\hP − \P)[R_s w₀δ²]| ≤ ‖δ‖²_{P,w}·D_n`. -/
theorem A2_det {n : ℕ} (hn : 1 ≤ n) (o : Fin n → Obs k d) (δ : GammaV s d) :
    |Qf s cw (empQ o) δ - Qf s cw P δ| ≤ cw.form (KV s) (mV P) δ δ *
      ((n : ℝ)⁻¹ * ‖∑ i, (XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P)‖) := by
  have := isFiniteMeasure_empQ o
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  set δ' := WSp.toW (PwV s P cw) (cw.Cw (KV s) (mV P) δ)
  rw [Qf_eq_inner s P cw (empQ o), Qf_eq_inner s P cw P, ← inner_sub_right, integral_XiV_empQ]
  have hu : (n : ℝ)⁻¹ • ∑ i, XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P =
      (n : ℝ)⁻¹ • ∑ i, (XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  rw [hu]
  calc |⟪rk1 δ', (n : ℝ)⁻¹ • ∑ i, (XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P)⟫_ℝ|
      ≤ ‖rk1 δ'‖ * ‖(n : ℝ)⁻¹ • ∑ i, (XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P)‖ :=
        abs_real_inner_le_norm _ _
    _ = _ := by
        rw [norm_rk1, norm_whiten_sq, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem Qf_nonneg (Q : Measure (Obs k d)) (δ : GammaV s d) : 0 ≤ Qf s cw Q δ :=
  integral_nonneg fun z => by
    rw [mul_assoc]; exact mul_nonneg (cw.nonneg z) (mul_self_nonneg _)

theorem form_eq_Qf (δ : GammaV s d) :
    cw.form (KV s) (mV P) δ δ = Qf s cw P δ + cw.c * ‖δ‖ ^ 2 := by
  rw [CurvWeight.form, real_inner_self_eq_norm_sq]; rfl

-- ---- \ref{thm:bellman-balancing} (A2), at visits ----
--> \item \emph{(A2) Empirical $L_2$ equivalence on $\Gamma$:}
--> With probability tending to $1$, $|(\hP_{\mathrm{RB}} - \P_{\mathrm{RB}})[R_s w_0\delta^2]| \le \frac{1}{2}\P_{\mathrm{RB}}[R_s w_0\delta^2] + \frac{c_\Gamma\eta_\Gamma}{4}\|\delta\|_\Gamma^2$ for all $\delta \in \Gamma$
/-- **(A2) fails with probability at most `4W·V·√(d_η/n)`.** -/
theorem A2_prob {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n => P) {o | ¬ ∀ δ : GammaV s d,
      |Qf s cw (empQ o) δ - Qf s cw P δ| ≤ 1 / 2 * Qf s cw P δ + cw.c / 4 * ‖δ‖ ^ 2} ≤
      ENNReal.ofReal (4 * (cw.W * Vbd s P cw * Real.sqrt (cw.dEff (KV s) (mV P) / n))) := by
  set D : (Fin n → Obs k d) → ℝ := fun o =>
    (n : ℝ)⁻¹ * ‖∑ i, (XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P)‖ with hD
  have hW0 : 0 ≤ cw.W := (cw.nonneg (0, 0)).trans (cw.le _)
  have hV : 0 ≤ Vbd s P cw := by unfold Vbd; have := (KV (d := d) s).kappa_pos; positivity
  -- the event is inside `\{D ≥ 1/4\}`
  have hsub : {o : Fin n → Obs k d | ¬ ∀ δ : GammaV s d,
      |Qf s cw (empQ o) δ - Qf s cw P δ| ≤ 1 / 2 * Qf s cw P δ + cw.c / 4 * ‖δ‖ ^ 2} ⊆
      {o | 1 / 4 ≤ D o} := by
    intro o ho
    by_contra hlt
    simp only [mem_ofPred_eq, not_le] at hlt
    apply ho
    intro δ
    have h1 := A2_det s P cw hn o δ
    rw [form_eq_Qf] at h1
    have hQ := Qf_nonneg s cw P δ
    have hc := cw.c_pos
    have hD0 : 0 ≤ D o := by positivity
    have : (Qf s cw P δ + cw.c * ‖δ‖ ^ 2) * D o ≤ (Qf s cw P δ + cw.c * ‖δ‖ ^ 2) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    nlinarith [sq_nonneg ‖δ‖]
  -- `\E D ≤ W V √(d_η/n)`
  have hSm : StronglyMeasurable fun o : Fin n → Obs k d =>
      ∑ i, (XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P) := by
    have := Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((stronglyMeasurable_XiV s P cw).sub
        (stronglyMeasurable_const (b := ∫ x, XiV s P cw x ∂P))).comp_measurable
        (measurable_pi_apply i)
    convert this using 1
    funext y; rw [Finset.sum_apply]; rfl
  have hDB : ∀ o, D o ≤ 2 * (cw.W * Vbd s P cw ^ 2) := fun o => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hD]
    rw [inv_mul_le_iff₀ hn']
    calc ‖∑ i, (XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P)‖
        ≤ ∑ i, ‖XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, 2 * (cw.W * Vbd s P cw ^ 2) := Finset.sum_le_sum fun i _ => by
          refine (norm_sub_le _ _).trans ?_
          have h1 := norm_XiV_le s P cw (o i)
          have h2 : ‖∫ x, XiV s P cw x ∂P‖ ≤ cw.W * Vbd s P cw ^ 2 :=
            norm_integral_le_of_norm_le_const (Eventually.of_forall (norm_XiV_le s P cw)) |>.trans
              (by simp)
          linarith
      _ = n * (2 * (cw.W * Vbd s P cw ^ 2)) := by simp
  have hDi : Integrable D (Measure.pi fun _ : Fin n => P) :=
    Integrable.of_bound ((hSm.norm.const_mul _)).aestronglyMeasurable _
      (Eventually.of_forall fun o => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hDB o)
  have hED : ∫ o, D o ∂(Measure.pi fun _ : Fin n => P) ≤
      cw.W * Vbd s P cw * Real.sqrt (cw.dEff (KV s) (mV P) / n) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := hilb_mean_le P (stronglyMeasurable_XiV s P cw) (by positivity)
      (norm_XiV_le s P cw) n
    -- `\E‖Ξ‖² ≤ W²V²d_η`
    have hterm : ∀ t : Fin (k + 1), Integrable
        (fun o : Obs k d => ind (regB o t) * phiW s P cw (stateZ t o)) P := fun t =>
      Integrable.of_bound ((measurable_ind_regB t).mul
        ((measurable_phiW s P cw).comp (measurable_stateZ t))).aestronglyMeasurable
        (Vbd s P cw ^ 2) (Eventually.of_forall fun o => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |ind (regB o t)| * |phiW s P cw (stateZ t o)| ≤ 1 * Vbd s P cw ^ 2 :=
                mul_le_mul (abs_ind_le _) (phiW_le s P cw _) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _)
    have hpt : ∀ o, ‖XiV s P cw o‖ ^ 2 ≤ cw.W * Vbd s P cw ^ 2 *
        (cw.W * (((k : ℝ) + 1)⁻¹ * ∑ t, ind (regB o t) * phiW s P cw (stateZ t o))) := fun o => by
      have hb : ‖XiV s P cw o‖ ≤ cw.W * (((k : ℝ) + 1)⁻¹ *
          ∑ t, ind (regB o t) * phiW s P cw (stateZ t o)) := by
        calc ‖XiV s P cw o‖ ≤ ((k : ℝ) + 1)⁻¹ * ∑ t, ‖(ind (regB o t) * cw.w (stateZ t o)) •
              rk1 (WSp.toW (PwV s P cw) (featV s (stateZ t o)))‖ := by
              rw [XiV, norm_smul, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ ((k : ℝ) + 1)⁻¹ * ∑ t, cw.W * (ind (regB o t) * phiW s P cw (stateZ t o)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
              rw [norm_smul, Real.norm_eq_abs, abs_mul, norm_rk1, abs_of_nonneg (cw.nonneg _),
                abs_of_nonneg (ind_nonneg _)]
              have := cw.le (stateZ t o)
              have := ind_nonneg (regB o t)
              have := sq_nonneg ‖WSp.toW (PwV s P cw) (featV s (stateZ t o))‖
              simp only [phiW]
              nlinarith [mul_nonneg (ind_nonneg (regB o t))
                (sq_nonneg ‖WSp.toW (PwV s P cw) (featV s (stateZ t o))‖)]
          _ = _ := by rw [← Finset.mul_sum]; ring
      calc ‖XiV s P cw o‖ ^ 2 = ‖XiV s P cw o‖ * ‖XiV s P cw o‖ := sq _
        _ ≤ (cw.W * Vbd s P cw ^ 2) * (cw.W * (((k : ℝ) + 1)⁻¹ *
              ∑ t, ind (regB o t) * phiW s P cw (stateZ t o))) :=
            mul_le_mul (norm_XiV_le s P cw o) hb (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hE2 : ∫ o, ‖XiV s P cw o‖ ^ 2 ∂P ≤ (cw.W * Vbd s P cw) ^ 2 * cw.dEff (KV s) (mV P) := by
      have hsq : Integrable (fun o => ‖XiV s P cw o‖ ^ 2) P :=
        Integrable.of_bound ((continuous_pow 2).comp_stronglyMeasurable
          (stronglyMeasurable_XiV s P cw).norm).aestronglyMeasurable
          ((cw.W * Vbd s P cw ^ 2) ^ 2) (Eventually.of_forall fun o => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_XiV_le s P cw o) 2)
      have hR : Integrable (fun o : Obs k d => cw.W * Vbd s P cw ^ 2 *
          (cw.W * (((k : ℝ) + 1)⁻¹ * ∑ t, ind (regB o t) * phiW s P cw (stateZ t o)))) P :=
        (((integrable_finsetSum _ fun t _ => hterm t).const_mul _).const_mul _).const_mul _
      calc ∫ o, ‖XiV s P cw o‖ ^ 2 ∂P ≤ ∫ o, cw.W * Vbd s P cw ^ 2 *
            (cw.W * (((k : ℝ) + 1)⁻¹ * ∑ t, ind (regB o t) * phiW s P cw (stateZ t o))) ∂P :=
            integral_mono hsq hR hpt
        _ = (cw.W * Vbd s P cw) ^ 2 * cw.dEff (KV s) (mV P) := by
            rw [integral_const_mul, integral_const_mul, integral_const_mul,
              integral_finsetSum _ fun t _ => hterm t, dEff_eq_slots]
            ring
    calc ∫ o, D o ∂(Measure.pi fun _ : Fin n => P)
        = (n : ℝ)⁻¹ * ∫ o, ‖∑ i, (XiV s P cw (o i) - ∫ x, XiV s P cw x ∂P)‖
            ∂(Measure.pi fun _ : Fin n => P) := integral_const_mul _ _
      _ ≤ (n : ℝ)⁻¹ * Real.sqrt (n * ∫ x, ‖XiV s P cw x‖ ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (n : ℝ)⁻¹ * Real.sqrt (n * ((cw.W * Vbd s P cw) ^ 2 * cw.dEff (KV s) (mV P))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_left hE2 (Nat.cast_nonneg n))) (by positivity)
      _ = cw.W * Vbd s P cw * Real.sqrt (cw.dEff (KV s) (mV P) / n) := by
          have hnn : (0 : ℝ) ≤ n := hn'.le
          rw [show (n : ℝ) * ((cw.W * Vbd s P cw) ^ 2 * cw.dEff (KV s) (mV P)) =
              (cw.W * Vbd s P cw) ^ 2 * (n ^ 2 * (cw.dEff (KV s) (mV P) / n)) by
                field_simp,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
          field_simp
  -- Markov
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun o =>
    (show 0 ≤ D o by positivity)) hDi (1 / 4)
  calc (Measure.pi fun _ : Fin n => P) {o | ¬ ∀ δ : GammaV s d,
        |Qf s cw (empQ o) δ - Qf s cw P δ| ≤ 1 / 2 * Qf s cw P δ + cw.c / 4 * ‖δ‖ ^ 2}
      ≤ (Measure.pi fun _ : Fin n => P) {o | 1 / 4 ≤ D o} := measure_mono hsub
    _ = ENNReal.ofReal ((Measure.pi fun _ : Fin n => P).real {o | 1 / 4 ≤ D o}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (4 * (cw.W * Vbd s P cw * Real.sqrt (cw.dEff (KV s) (mV P) / n))) :=
        ENNReal.ofReal_le_ofReal (by linarith)

theorem Vbd_le : Vbd s P cw ≤ (KV (d := d) s).κ / Real.sqrt cw.c := by
  have hc := cw.c_pos
  unfold Vbd
  rw [div_eq_mul_inv, ← Real.sqrt_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (CurvWeight.norm_Cinv_le (KV s) (mV P) cw)) (KV (d := d) s).kappa_pos.le

/-- **(A2) fails with probability at most `4Wκ√(d_η/(c n))`**; with `c = c_Γη_Γ` this tends to `0`
whenever `d_η/(nη_Γ) → 0`. -/
theorem A2_prob' {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n => P) {o | ¬ ∀ δ : GammaV s d,
      |Qf s cw (empQ o) δ - Qf s cw P δ| ≤ 1 / 2 * Qf s cw P δ + cw.c / 4 * ‖δ‖ ^ 2} ≤
      ENNReal.ofReal (4 * (cw.W * (KV (d := d) s).κ *
        Real.sqrt (cw.dEff (KV s) (mV P) / (cw.c * n)))) := by
  refine (A2_prob s P cw hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have hc := cw.c_pos
  have hW0 : 0 ≤ cw.W := (cw.nonneg (0, 0)).trans (cw.le _)
  have hs : Real.sqrt (cw.dEff (KV s) (mV P) / (cw.c * n)) =
      Real.sqrt (cw.dEff (KV s) (mV P) / n) / Real.sqrt cw.c := by
    rw [← Real.sqrt_div' _ hc.le]; congr 1; ring
  rw [hs]
  have hV := Vbd_le s P cw
  have hq : 0 ≤ Real.sqrt (cw.dEff (KV s) (mV P) / n) := Real.sqrt_nonneg _
  have : cw.W * Vbd s P cw * Real.sqrt (cw.dEff (KV s) (mV P) / n) ≤
      cw.W * ((KV (d := d) s).κ / Real.sqrt cw.c) * Real.sqrt (cw.dEff (KV s) (mV P) / n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hW0) hq
  calc 4 * (cw.W * Vbd s P cw * Real.sqrt (cw.dEff (KV s) (mV P) / n))
      ≤ 4 * (cw.W * ((KV (d := d) s).κ / Real.sqrt cw.c) *
          Real.sqrt (cw.dEff (KV s) (mV P) / n)) := by linarith
    _ = _ := by ring

end VisitHilbert
end SurvivalDynamics

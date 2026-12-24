import VisitEffMain
import VisitGFormula

/-!
# M1f-g: `BellmanEfficiencyVisits`

The regression hypotheses of `BellmanEfficiencyVisits` give the inputs of `noise_visits`:
* `mu_inU`: `ρ(\hat μ − μ) = O_p(1)` and `\hat μ ∈ U` put `μ ∈ U` (`μ = ι(g_μ)` on the cube);
* `xi_orth`: `ξ_t ⟂` bounded functions of `X_t` (`StackedRegressions`);
* `xi_memLp`: `ξ_t ∈ L_2` (`CondVarBounded` with `B = ℝ^{d_t}`).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace SurvivalDynamics
namespace VisitHilbert

attribute [local instance] Classical.propDecidable

open MixSob

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)
variable (s : ℝ) [Fact (1 / 2 < s)] (hd : Monotone d) {π : VisitFn k d} {χ : Dispersion}

/-- If every fitted regression belongs to `U` and `ρ(\hat μ − μ) = O_p(1)`, then `μ ∈ U`. -/
theorem mu_inU {μ : VisitFn k d} {μhat : (m : ℕ) → (Fin m → Obs k d) → VisitFn k d}
    (hμU : ∀ m o, InU s d (μhat m o))
    (hρ : BoundedInProb M.sampleLaw (fun m o => rho s d (μhat m o - μ))) : InU s d μ := by
  obtain ⟨Mb, hMb⟩ := hρ (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := hMb.exists
  obtain ⟨o, ho⟩ : ∃ o, ¬ ((Mb : ℝ≥0∞) < rho s d (μhat m o - μ)) := by
    by_contra h
    push Not at h
    have hset : {o | (Mb : ℝ≥0∞) < rho s d (μhat m o - μ)} = univ := eq_univ_of_forall h
    rw [hset, measure_univ] at hm
    have : ((1 / 2 : ℝ≥0) : ℝ≥0∞) < 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]; norm_num
    exact absurd hm (not_le.mpr this)
  have hr : rho s d (μhat m o - μ) < ⊤ := lt_of_le_of_lt (not_lt.mp ho) ENNReal.coe_lt_top
  obtain ⟨g1, hg1⟩ := (inU_iff s _).mp (hμU m o)
  obtain ⟨g2, hg2⟩ := (inU_iff s _).mp (inU_of_rho_lt_top s hr)
  refine (inU_iff s μ).mpr ⟨g1 - g2, fun t x hx => ?_⟩
  have h1 := hg1 t x hx
  have h2 := hg2 t x hx
  simp only [Pi.sub_apply] at h2
  show μ t x = evalH s ((g1 - g2).ofLp t) x
  rw [WithLp.ofLp_sub, Pi.sub_apply, evalH_sub']
  unfold iota at h1 h2
  linarith

variable {μ : VisitFn k d} {gμ : GammaV s d}

theorem xi_obs (hA : VisitAssumptions M hd π) (hμ : EqOnCube μ (iota s gμ)) (t : Fin (k + 1)) (ω : Ω) :
    xiI s gμ (M.obs ω) t =
      (if M.I t ω then (1 : ℝ) else 0) * (nextValY μ (M.obs ω) t - μ t (M.X t ω)) := by
  have h1 : nextValY (iota s gμ) (M.obs ω) t = nextValY μ (M.obs ω) t := by
    unfold nextValY
    split_ifs
    · exact (hμ _ _ (hA.states_cube _ ω)).symm
    · rfl
  have h2 : iota s gμ t ((M.obs ω).1 t) = μ t (M.X t ω) := (hμ t _ (hA.states_cube t ω)).symm
  unfold xiI
  rw [M.ind_regB_obs_I ω t, h1, h2]

/-- **`ξ_t` is orthogonal to bounded functions of `(X_t, t)`** (`StackedRegressions`). -/
theorem xi_orth (hA : VisitAssumptions M hd π) (hS : StackedRegressions M μ)
    (hμ : EqOnCube μ (iota s gμ)) (t : Fin (k + 1)) (φ : ZV d → ℝ) (hφ : Measurable φ) (c : ℝ)
    (hc : ∀ z, |φ z| ≤ c) : ∫ o, xiI s gμ o t * φ (stateZ t o) ∂M.obsLaw = 0 := by
  set F : Ω → ℝ := fun ω => (if M.I t ω then (1 : ℝ) else 0) * (nextValY μ (M.obs ω) t - μ t (M.X t ω))
  have hFi : F = {ω | M.I t ω}.indicator fun ω => nextValY μ (M.obs ω) t - μ t (M.X t ω) := by
    funext ω; simp only [F, Set.indicator, mem_ofPred_eq]; split_ifs <;> simp
  have hF : Integrable F M.P := by
    rw [hFi]; exact ((hS.1 t).1.sub (hS.1 t).2).integrable_indicator (M.measurableSet_I t)
  have hpad : Measurable fun y : Fin (d t) → ℝ => ((padState t y, (t : ℕ)) : ZV d) := by
    have := measurable_stateZ (d := d) t
    refine Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_const
    by_cases h : (j : ℕ) < d t
    · have e : (fun y : Fin (d t) → ℝ => padState t y j) = fun y => y ⟨j, h⟩ := by
        funext y; simp [padState, h]
      rw [e]; exact measurable_pi_apply _
    · have e : (fun y : Fin (d t) → ℝ => padState t y j) = fun _ => 0 := by
        funext y; simp [padState, h]
      rw [e]; exact measurable_const
  have h0 : ∀ B : Set (Fin (d t) → ℝ), MeasurableSet B → ∫ ω in M.X t ⁻¹' B, F ω ∂M.P = 0 := by
    intro B hB
    rw [hFi, setIntegral_indicator (M.measurableSet_I t)]
    have e : M.X t ⁻¹' B ∩ {ω | M.I t ω} = {ω | M.I t ω ∧ M.X t ω ∈ B} := by
      ext ω; simp [and_comm]
    have hsub : {ω | M.I t ω ∧ M.X t ω ∈ B} ⊆ {ω | M.I t ω} := fun ω h => h.1
    rw [e, integral_sub ((hS.1 t).1.mono_set hsub) ((hS.1 t).2.mono_set hsub),
      hS.2 t B hB, sub_self]
  have key := integral_mul_eq_zero_of_setIntegral (M.mX t) hF h0 (hφ.comp hpad) (c := c)
    fun y => hc _
  unfold VisitModel.obsLaw
  rw [integral_map (f := fun o => xiI s gμ o t * φ (stateZ t o)) M.measurable_obs.aemeasurable
    ((measurable_xiI s gμ t).mul (hφ.comp (measurable_stateZ t))).aestronglyMeasurable]
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  show xiI s gμ (M.obs ω) t * φ (stateZ t (M.obs ω)) = φ (padState t (M.X t ω), (t : ℕ)) * F ω
  rw [xi_obs M s hd hA hμ t ω, mul_comm]
  rfl

/-- **`ξ_t ∈ L_2`** (`CondVarBounded` at `B = ℝ^{d_t}`). -/
theorem xi_memLp (hA : VisitAssumptions M hd π) (hV : CondVarBounded M μ) (hμ : EqOnCube μ (iota s gμ))
    (t : Fin (k + 1)) : MemLp (fun o => xiI s gμ o t) 2 M.obsLaw := by
  obtain ⟨C, hC⟩ := hV
  unfold VisitModel.obsLaw
  rw [memLp_map_measure_iff (measurable_xiI s gμ t).aestronglyMeasurable M.measurable_obs.aemeasurable]
  have hm : Measurable ((fun o => xiI s gμ o t) ∘ M.obs) := (measurable_xiI s gμ t).comp M.measurable_obs
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
  have e : (fun ω => ENNReal.ofReal (((fun o => xiI s gμ o t) ∘ M.obs) ω ^ 2)) =
      {ω | M.I t ω}.indicator fun ω => ENNReal.ofReal ((nextValY μ (M.obs ω) t - μ t (M.X t ω)) ^ 2) := by
    funext ω
    simp only [Function.comp_apply, xi_obs M s hd hA hμ t ω, Set.indicator, mem_ofPred_eq]
    split_ifs <;> simp
  rw [e, lintegral_indicator (M.measurableSet_I t)]
  have h := hC t Set.univ MeasurableSet.univ
  simp only [Set.mem_univ, and_true] at h
  exact lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

/-- `\hat b(\hatγ) < ∞` on the good event. -/
theorem bhat_ne_top_of_GdV (hA : VisitAssumptions M hd π) {r : ℝ}
    (hball : Metric.ball (M.P.real {ω | M.I (Fin.last k) ω})⁻¹ r ⊆ interior {w | χ.χ w < ⊤})
    {a : ℝ} {γhat : (n : ℕ) → (Fin n → Obs k d) → VisitFn k d} (hsel : WeightSelection s a χ γhat)
    {n : ℕ} (hn : 1 ≤ n) {o : Fin n → Obs k d} (ho : o ∈ GdV M r n) :
    bhat s (sampleAvg o) (γhat n o) ≠ ⊤ := by
  have := isFiniteMeasure_empQ o
  rw [sampleAvg_eq, bhat_eq_bias s (empQ o) (ae_empQ ho.1) (hat_eqOnCube M s hd hA hball hsel hn ho),
    ← DhV_of_cube s hd M hA ho.1, gammaHatV_eq M s hd hA hball a ho]
  exact (HsV M s hd hA hball a ho).γhat_finite.2

theorem inU_sub {h h' : VisitFn k d} (hh : InU s d h) (hh' : InU s d h') : InU s d (h - h') := by
  obtain ⟨g, hg⟩ := (inU_iff s h).mp hh
  obtain ⟨g', hg'⟩ := (inU_iff s h').mp hh'
  exact (inU_iff s _).mpr ⟨g - g', eqOnCube_sub s hg hg'⟩

/-- **The fold bound, pointwise** on the good event. -/
theorem fold_pointwise (hA : VisitAssumptions M hd π) {r : ℝ}
    (hball : Metric.ball (M.P.real {ω | M.I (Fin.last k) ω})⁻¹ r ⊆ interior {w | χ.χ w < ⊤})
    {a : ℝ} {γhat : (n : ℕ) → (Fin n → Obs k d) → VisitFn k d} (hsel : WeightSelection s a χ γhat)
    (tw : VisitFn k d) (hμU' : InU s d μ) (ψ : ℝ) {m : ℕ} (hm : 1 ≤ m) {Fo : Fin m → Obs k d}
    (ho : Fo ∈ GdV M r m) {μh : VisitFn k d} (hμh : InU s d μh) :
    Real.sqrt m * |psiDR Fo μh (γhat m Fo) - ψ - (m : ℝ)⁻¹ * ∑ i, eifG tw μ ψ (Fo i)| ≤
      Real.sqrt m * (bhat s (sampleAvg Fo) (γhat m Fo)).toReal * (rho s d (μh - μ)).toReal +
      |(Real.sqrt m)⁻¹ * ∑ i, ∑ t, (γhat m Fo t ((Fo i).1 t) - tw t ((Fo i).1 t)) *
        ind (regB (Fo i) t) * (nextValY μ (Fo i) t - μ t ((Fo i).1 t))| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set γh := γhat m Fo
  set A := ell (sampleAvg Fo) γh (μh - μ)
  set B := ∑ i, ∑ t, (γh t ((Fo i).1 t) - tw t ((Fo i).1 t)) * ind (regB (Fo i) t) *
    (nextValY μ (Fo i) t - μ t ((Fo i).1 t))
  have hsplit : psiDR Fo μh γh - ψ - (m : ℝ)⁻¹ * ∑ i, eifG tw μ ψ (Fo i) = A + (m : ℝ)⁻¹ * B := by
    have hpsi : psiDR Fo μh γh = (m : ℝ)⁻¹ * ∑ i, psiTerm μh γh (Fo i) := rfl
    have hA' : A = (m : ℝ)⁻¹ * ∑ i, imbalanceTerm γh (μh - μ) (Fo i) := rfl
    have ht : ∑ i, psiTerm μh γh (Fo i) - m * ψ - ∑ i, eifG tw μ ψ (Fo i) =
        ∑ i, imbalanceTerm γh (μh - μ) (Fo i) + B := by
      have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => telescoping μh γh μ tw ψ (Fo i)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    rw [hpsi, hA']
    calc (m : ℝ)⁻¹ * ∑ i, psiTerm μh γh (Fo i) - ψ - (m : ℝ)⁻¹ * ∑ i, eifG tw μ ψ (Fo i)
        = (m : ℝ)⁻¹ * (∑ i, psiTerm μh γh (Fo i) - m * ψ - ∑ i, eifG tw μ ψ (Fo i)) := by
          rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm'.ne', one_mul]
      _ = _ := by rw [ht, mul_add]
  rw [hsplit]
  have hb := abs_ell_le s ho.1 (hat_eqOnCube M s hd hA hball hsel hm ho) (inU_sub s hμh hμU')
    (bhat_ne_top_of_GdV M s hd hA hball hsel hm ho)
  have hsq : Real.sqrt m * (m : ℝ)⁻¹ = (Real.sqrt m)⁻¹ := by
    have hs0 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm').ne'
    calc Real.sqrt m * (m : ℝ)⁻¹ = Real.sqrt m * (Real.sqrt m * Real.sqrt m)⁻¹ := by
          rw [Real.mul_self_sqrt hm'.le]
      _ = (Real.sqrt m)⁻¹ := by field_simp
  have h2 : Real.sqrt m * |(m : ℝ)⁻¹ * B| = |(Real.sqrt m)⁻¹ * B| := by
    rw [← hsq, mul_assoc, abs_mul (Real.sqrt m), abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt m * |A + (m : ℝ)⁻¹ * B|
      ≤ Real.sqrt m * (|A| + |(m : ℝ)⁻¹ * B|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)
    _ = Real.sqrt m * |A| + |(Real.sqrt m)⁻¹ * B| := by rw [mul_add, h2]
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

/-- **One fold of the cross-fit expansion vanishes.** -/
theorem fold_vanish (hA : VisitAssumptions M hd π) (hW : WirthHFC) (hDS : DualSudakov)
    (hC : VisitConditions s M hd π χ) (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ}
    (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ) (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1)
    {πlow : ℝ} (hlow0 : 0 < πlow) (hlow : ∀ t, ∀ x ∈ cube (d t), πlow ≤ π t x)
    {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a < (1 + 1 / (2 * s))⁻¹)
    {γhat : (n : ℕ) → (Fin n → Obs k d) → VisitFn k d} (hsel : WeightSelection s a χ γhat)
    (hξ : ∀ t, MemLp (fun o => xiI s gμ o t) 2 M.obsLaw)
    (h0 : ∀ t (φ : ZV d → ℝ), Measurable φ → ∀ c, (∀ z, |φ z| ≤ c) →
      ∫ o, xiI s gμ o t * φ (stateZ t o) ∂M.obsLaw = 0)
    {tw : VisitFn k d} (hμ : EqOnCube μ (iota s gμ))
    (htw : EqOnCube tw (iota s (gammaPsiV s hd hC.i_smooth hlow0 hlow)))
    {μhat : (m : ℕ) → (Fin m → Obs k d) → VisitFn k d} (hμU : ∀ m o, InU s d (μhat m o))
    (hρ : BoundedInProb M.sampleLaw (fun m o => rho s d (μhat m o - μ))) (ψ : ℝ)
    (F F' : (m : ℕ) → (Fin (2 * m) → Obs k d) → Fin m → Obs k d)
    (hF : ∀ m, MeasurePreserving (F m) (Measure.pi fun _ : Fin (2 * m) => M.obsLaw)
      (Measure.pi fun _ : Fin m => M.obsLaw))
    (hF' : ∀ m, MeasurePreserving (F' m) (Measure.pi fun _ : Fin (2 * m) => M.obsLaw)
      (Measure.pi fun _ : Fin m => M.obsLaw)) :
    VanishesInProb (fun m => Measure.pi fun _ : Fin (2 * m) => M.obsLaw) fun m o =>
      ENNReal.ofReal (Real.sqrt m *
        |psiDR (F m o) (μhat m (F' m o)) (γhat m (F m o)) - ψ -
          (m : ℝ)⁻¹ * ∑ i, eifG tw μ ψ (F m o i)|) := by
  obtain ⟨r, hr, hball⟩ := exists_ball_cstar M s hd hA hC hπm hπb hπ1
  have hμU' : InU s d μ := (inU_iff s μ).mpr ⟨gμ, hμ⟩
  have hXb : VanishesInProb (fun n => Measure.pi fun _ : Fin n => M.obsLaw) fun n o =>
      ENNReal.ofReal (Real.sqrt n * (bhat s (sampleAvg o) (γhat n o)).toReal) := by
    refine vanishes_of_ae_le (fun n => Eventually.of_forall fun o => ?_)
      (visits_regular M s hd hA hW hDS hC hπm hπb hπ1 ha1 ha2 hsel).2.2.1
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  have hYr : BoundedInProb (fun n => Measure.pi fun _ : Fin n => M.obsLaw) fun n o =>
      ENNReal.ofReal (rho s d (μhat n o - μ)).toReal := by
    intro ε hε
    obtain ⟨Mb, hMb⟩ := hρ ε hε
    exact ⟨Mb, hMb.mono fun n h => (measure_mono fun o ho =>
      lt_of_lt_of_le ho ENNReal.ofReal_toReal_le).trans h⟩
  have hN : VanishesInProb (fun n => Measure.pi fun _ : Fin n => M.obsLaw) fun n o =>
      ENNReal.ofReal |(Real.sqrt n)⁻¹ * ∑ i, ∑ t, (γhat n o t ((o i).1 t) - tw t ((o i).1 t)) *
        ind (regB (o i) t) * (nextValY μ (o i) t - μ t ((o i).1 t))| :=
    noise_visits M s hd hA hW hDS hC hπm hπb hπ1 hlow0 hlow ha1 ha2 hsel hξ h0 hμ htw
  have hXb2 := vanishes_fold F hF hXb
  have hYr2 := bounded_fold F' hF' hYr
  have hN2 := vanishes_fold F hF hN
  have hprod := vanishes_mul_bounded
    (X := fun m o => Real.sqrt m * (bhat s (sampleAvg (F m o)) (γhat m (F m o))).toReal)
    (Y := fun m o => (rho s d (μhat m (F' m o) - μ)).toReal)
    (fun _ _ => by positivity) (fun _ _ => ENNReal.toReal_nonneg) hXb2 hYr2
  have hsum := VisitHilbert.vanishes_add
    (X := fun m o => Real.sqrt m * (bhat s (sampleAvg (F m o)) (γhat m (F m o))).toReal *
      (rho s d (μhat m (F' m o) - μ)).toReal)
    (Y := fun m o => |(Real.sqrt m)⁻¹ * ∑ i, ∑ t, (γhat m (F m o) t ((F m o i).1 t) -
      tw t ((F m o i).1 t)) * ind (regB (F m o i) t) * (nextValY μ (F m o i) t - μ t ((F m o i).1 t))|)
    (fun _ _ => by positivity) (fun _ _ => abs_nonneg _) hprod hN2
  have hG : Tendsto (fun m => (Measure.pi fun _ : Fin (2 * m) => M.obsLaw)
      {o | F m o ∈ GdV M r m}ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (GdV_compl_tendsto M hd hA hπm hπb hπ1 hr) (fun _ => bot_le)
      fun m => measure_preimage_le_any (hF m) (GdV M r m)ᶜ
  refine vanishes_of_good hG (fun ε _ => ?_) hsum
  filter_upwards [eventually_ge_atTop 1] with m hm o ho
  exact le_trans (ENNReal.ofReal_le_ofReal (fold_pointwise M s hd hA hball hsel tw hμU' ψ hm ho
    (hμU m _))) le_self_add

theorem stacked_iota (hA : VisitAssumptions M hd π) (hS : StackedRegressions M μ)
    (hμ : EqOnCube μ (iota s gμ)) : StackedRegressions M (iota s gμ) := by
  have e1 : ∀ t, (fun ω => nextValY (iota s gμ) (M.obs ω) t) = fun ω => nextValY μ (M.obs ω) t :=
    fun t => funext fun ω => by
      unfold nextValY
      split_ifs
      · exact (hμ _ _ (hA.states_cube _ ω)).symm
      · rfl
  have e2 : ∀ t, (fun ω => iota s gμ t (M.X t ω)) = fun ω => μ t (M.X t ω) :=
    fun t => funext fun ω => (hμ t _ (hA.states_cube t ω)).symm
  obtain ⟨hI, hE⟩ := hS
  refine ⟨fun t => ?_, fun t B hB => ?_⟩
  · rw [e1 t, e2 t]; exact hI t
  · rw [e1 t, e2 t]; exact hE t B hB

end VisitHilbert

/-- `√x · x⁻¹ = (√x)⁻¹` for `x ≥ 0`. -/
theorem sqrt_mul_inv_self {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x * x⁻¹ = (Real.sqrt x)⁻¹ := by
  rcases hx.lt_or_eq with h | rfl
  · calc Real.sqrt x * x⁻¹ = Real.sqrt x * (Real.sqrt x * Real.sqrt x)⁻¹ := by
          rw [Real.mul_self_sqrt h.le]
      _ = (Real.sqrt x)⁻¹ := by
          have : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
          field_simp
  · simp

/-- **The two folds combine**: `√(2m)|\frac{P_1+P_0}{2} − ψ − \frac{S_0+S_1}{2m}| ≤
√m|P_1 − ψ − S_1/m| + √m|P_0 − ψ − S_0/m|`. -/
theorem cross_bound (m : ℕ) (P1 P0 S1 S0 ψ : ℝ) :
    |Real.sqrt (2 * m : ℕ) * ((P1 + P0) / 2 - ψ - ((2 * m : ℕ) : ℝ)⁻¹ * (S0 + S1))| ≤
      Real.sqrt m * |P1 - ψ - (m : ℝ)⁻¹ * S1| + Real.sqrt m * |P0 - ψ - (m : ℝ)⁻¹ * S0| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (P1 + P0) / 2 - ψ - ((2 * m : ℕ) : ℝ)⁻¹ * (S0 + S1) =
      ((P1 - ψ - (m : ℝ)⁻¹ * S1) + (P0 - ψ - (m : ℝ)⁻¹ * S0)) / 2 := by
    push_cast; field_simp; ring
  have hs : Real.sqrt (2 * m : ℕ) = Real.sqrt 2 * Real.sqrt m := by
    push_cast; exact Real.sqrt_mul (by norm_num) _
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [e, hs, abs_mul, abs_of_nonneg (by positivity), abs_div, abs_two]
  have ht := abs_add_le (P1 - ψ - (m : ℝ)⁻¹ * S1) (P0 - ψ - (m : ℝ)⁻¹ * S0)
  have hsm := Real.sqrt_nonneg (m : ℝ)
  have hA := abs_nonneg (P1 - ψ - (m : ℝ)⁻¹ * S1 + (P0 - ψ - (m : ℝ)⁻¹ * S0))
  calc Real.sqrt 2 * Real.sqrt m * (|P1 - ψ - (m : ℝ)⁻¹ * S1 + (P0 - ψ - (m : ℝ)⁻¹ * S0)| / 2)
      ≤ 2 * Real.sqrt m * (|P1 - ψ - (m : ℝ)⁻¹ * S1 + (P0 - ψ - (m : ℝ)⁻¹ * S0)| / 2) := by
        gcongr
    _ = Real.sqrt m * |P1 - ψ - (m : ℝ)⁻¹ * S1 + (P0 - ψ - (m : ℝ)⁻¹ * S0)| := by ring
    _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left ht hsm

open VisitHilbert in
/-- The proof of `BellmanEfficiencyVisits`, with `ψ` a variable (`hψ : ψ = \E Y_T^⋆`). -/
theorem efficiency_core (hW : MixSob.WirthHFC) (hDS : MixSob.DualSudakov) {k : ℕ}
    {d : Fin (k + 1) → ℕ} (hd : Monotone d) {s a : ℝ} (hs : 1 / 2 < s) (ha1 : 1 / 2 < a)
    (ha2 : a < (1 + 1 / (2 * s))⁻¹) {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)
    {π : VisitFn k d} {χ : Dispersion} (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    {μ : VisitFn k d} (hS : StackedRegressions M μ) (hV : CondVarBounded M μ)
    {μhat : (m : ℕ) → (Fin m → Obs k d) → VisitFn k d} (hμU : ∀ m o, InU s d (μhat m o))
    (hρ : BoundedInProb M.sampleLaw (fun m o => rho s d (μhat m o - μ)))
    {γhat : (m : ℕ) → (Fin m → Obs k d) → VisitFn k d} (hsel : WeightSelection s a χ γhat)
    (e : (m : ℕ) → (Fin m ⊕ Fin m ≃ Fin (2 * m)))
    (hmeas : ∀ m, Measurable (crossFit m (e m) μhat γhat)) {ψ : ℝ} (hψ : ψ = ∫ ω, M.Ys ω ∂M.P) :
    MemLp (eif hd π μ ψ) 2 M.obsLaw ∧
    VanishesInProb (fun m => M.sampleLaw (2 * m)) (fun m o => ENNReal.ofReal
      |Real.sqrt (2 * m : ℕ) * (crossFit m (e m) μhat γhat o - ψ -
        ((2 * m : ℕ) : ℝ)⁻¹ * ∑ i, eif hd π μ ψ (o i))|) ∧
    TendstoInDistribution (fun m o => Real.sqrt (2 * m : ℕ) * (crossFit m (e m) μhat γhat o - ψ))
      atTop id (fun m => M.sampleLaw (2 * m))
      (ProbabilityTheory.gaussianReal 0 (∫ r, eif hd π μ ψ r ^ 2 ∂M.obsLaw).toNNReal) := by
  set φ := eif hd π μ ψ
  have : Fact (1 / 2 < s) := ⟨hs⟩
  obtain ⟨π', hEq, hπm, ⟨Cπ, hπb⟩, hπ1⟩ := pi_regular M hA hC hs
  have hA' := assumptions_congr M hA hEq
  have hC' := conditions_congr M hC hEq
  obtain ⟨πlow, hlow0, hlow⟩ := hC'.i_lower
  set γψ := gammaPsiV s hd hC'.i_smooth hlow0 hlow
  have htw : EqOnCube (trueWeight hd π) (iota s γψ) := fun t x hx => by
    rw [← trueWeight_congr hd hEq t hx]
    exact iota_gammaPsiV s hd hC'.i_smooth hlow0 hlow t x hx
  obtain ⟨gμ, hμ⟩ := (inU_iff s μ).mp (mu_inU M s hμU hρ)
  have hξ := xi_memLp M s hd hA hV hμ
  have h0 := xi_orth M s hd hA hS hμ
  -- a measurable version of `φ_{EIF}`
  set φt : Obs k d → ℝ := fun r =>
    iota s gμ 0 (r.1 0) - ψ + ∑ t, xiI s gμ r t * (KV s).ev γψ (stateZ t r)
  have hφeq : ∀ r, InCube r → φ r = φt r := fun r hr => by
    have h1 := noise_eq_inner s gμ γψ hμ htw hr
    rw [inner_VinnI] at h1
    show μ 0 (r.1 0) - ψ + _ = _
    rw [h1, hμ 0 _ (hr 0)]
  have hφae : φ =ᵐ[M.obsLaw] φt := (ae_obsLaw_inCube M hA).mono hφeq
  have hφtm : Measurable φt :=
    ((measurable_iota_state s gμ 0).sub_const ψ).add (Finset.measurable_sum _ fun t _ =>
      (measurable_xiI s gμ t).mul (((KV s).meas γψ).comp (measurable_stateZ t)))
  have h3 : MemLp (fun r => ∑ t, xiI s gμ r t * (KV s).ev γψ (stateZ t r)) 2 M.obsLaw :=
    ((memLp_VinnI s gμ hξ).const_inner γψ).ae_eq
      (Eventually.of_forall fun r => inner_VinnI s gμ γψ r)
  have h1 : MemLp (fun r : Obs k d => iota s gμ 0 (r.1 0)) 2 M.obsLaw :=
    MemLp.of_bound (measurable_iota_state s gμ 0).aestronglyMeasurable
      (Real.sqrt (∑' j : Fin (d 0) → ℤ, (mixWeight s j)⁻¹) * ‖gμ.ofLp 0‖)
      (Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs]; exact MixSob.abs_evalH_le_global s _ _)
  have hφt2 : MemLp φt 2 M.obsLaw := (h1.sub (memLp_const ψ)).add h3
  have hid := identification M hA' hπm hπb (stacked_iota M s hd hA hS hμ)
    (fun t => (MixSob.continuous_evalH s _).measurable)
  have hφt0 : ∫ r, φt r ∂M.obsLaw = 0 := by
    have i1 := h1.integrable one_le_two
    have i3 := h3.integrable one_le_two
    have i1' : Integrable (fun r : Obs k d => iota s gμ 0 (r.1 0) - ψ) M.obsLaw :=
      i1.sub (integrable_const ψ)
    have hA1 : ∫ r, φt r ∂M.obsLaw = ∫ r, (iota s gμ 0 (r.1 0) - ψ) ∂M.obsLaw +
        ∫ r, ∑ t, xiI s gμ r t * (KV s).ev γψ (stateZ t r) ∂M.obsLaw :=
      integral_add i1' i3
    have hA2 : ∫ r, (iota s gμ 0 (r.1 0) - ψ) ∂M.obsLaw = ∫ r, iota s gμ 0 (r.1 0) ∂M.obsLaw - ψ := by
      rw [integral_sub i1 (integrable_const ψ)]
      simp
    have e1 : ∫ r, iota s gμ 0 (r.1 0) ∂M.obsLaw = ψ := by
      unfold VisitModel.obsLaw
      rw [integral_map M.measurable_obs.aemeasurable
        (measurable_iota_state s gμ 0).aestronglyMeasurable]
      rw [hψ]; exact hid.symm
    have e3 : ∫ r, ∑ t, xiI s gμ r t * (KV s).ev γψ (stateZ t r) ∂M.obsLaw = 0 := by
      rw [← integral_congr_ae (Eventually.of_forall fun r => inner_VinnI s gμ γψ r),
        integral_inner ((memLp_VinnI s gμ hξ).integrable one_le_two), integral_VinnI s gμ hξ h0,
        inner_zero_right]
    rw [hA1, hA2, e1, e3]
    ring
  -- the expansion
  have hf1 := fold_vanish M s hd hA' hW hDS hC' hπm hπb hπ1 hlow0 hlow ha1 ha2 hsel hξ h0 hμ htw hμU hρ
    ψ (fun m => fold₁ (e m)) (fun m => fold₀ (e m)) (fun m => mp_fold₁ M.obsLaw (e m))
    (fun m => mp_fold₀ M.obsLaw (e m))
  have hf0 := fold_vanish M s hd hA' hW hDS hC' hπm hπb hπ1 hlow0 hlow ha1 ha2 hsel hξ h0 hμ htw hμU hρ
    ψ (fun m => fold₀ (e m)) (fun m => fold₁ (e m)) (fun m => mp_fold₀ M.obsLaw (e m))
    (fun m => mp_fold₁ M.obsLaw (e m))
  have hexp : VanishesInProb (fun m => M.sampleLaw (2 * m)) (fun m o => ENNReal.ofReal
      |Real.sqrt (2 * m : ℕ) * (crossFit m (e m) μhat γhat o - ψ -
        ((2 * m : ℕ) : ℝ)⁻¹ * ∑ i, φ (o i))|) := by
    refine vanishes_of_ae_le (fun m => Eventually.of_forall fun o => ENNReal.ofReal_le_ofReal ?_)
      (VisitHilbert.vanishes_add (fun _ _ => by positivity) (fun _ _ => by positivity) hf1 hf0)
    have hS2 : ∑ i, φ (o i) = ∑ i, φ (fold₀ (e m) o i) + ∑ i, φ (fold₁ (e m) o i) := by
      rw [← Equiv.sum_comp (e m), Fintype.sum_sum_type]; rfl
    rw [hS2]
    exact cross_bound m _ _ _ _ ψ
  refine ⟨hφt2.ae_eq hφae.symm, hexp, ?_⟩
  -- the CLT
  have hrem : VanishesInProb (fun m => Measure.pi fun _ : Fin (2 * m) => M.obsLaw) fun m o =>
      ENNReal.ofReal |Real.sqrt (2 * m : ℕ) * (crossFit m (e m) μhat γhat o - ψ) -
        (Real.sqrt (2 * m : ℕ))⁻¹ * ∑ i, φt (o i)| := by
    refine vanishes_of_ae_le (fun m => (ae_sample_cube M hd hA (2 * m)).mono fun o ho =>
      le_of_eq ?_) hexp
    have hS : ∑ i, φt (o i) = ∑ i, φ (o i) := Finset.sum_congr rfl fun i _ => (hφeq _ (ho i)).symm
    rw [hS, ← sqrt_mul_inv_self (Nat.cast_nonneg _)]
    congr 2
    ring
  have hclt := clt_slutsky_two M.obsLaw hφtm hφt2 hφt0
    (fun m o => Real.sqrt (2 * m : ℕ) * (crossFit m (e m) μhat γhat o - ψ))
    (fun m => ((hmeas m).sub_const ψ).const_mul _) hrem
  have hvar : ∫ r, φ r ^ 2 ∂M.obsLaw = ∫ r, φt r ^ 2 ∂M.obsLaw :=
    integral_congr_ae (hφae.mono fun r h => by simp only [h])
  simp only [hvar]
  exact hclt

-- ---- \ref{prop:bellman-visits} (Part 2) ----
/-- **`BellmanEfficiencyVisits`**, with both `WirthHFC` and `DualSudakov` discharged via `SomeBounds`. -/
theorem bellmanEfficiencyVisits :
    BellmanEfficiencyVisits := by
  intro k d hd s a hs ha1 ha2 Ω _ M π χ hA hC μ hS _ _ hV μhat hμU hρ γhat hsel e hmeas
  exact efficiency_core MixSob.wirthHFC_proved MixSob.dualSudakov_proved hd hs ha1 ha2 M hA hC hS hV hμU hρ hsel e hmeas rfl

end SurvivalDynamics

import VisitDischarge
import SomeBounds.Inference.InferenceVariance

/-!
# Finite-cost feasibility at visits: `γ_0 = (\hP I_{K-1})^{-1} → 1/\E G_{K-1}` (M1c item 5b)

`InferenceVariance` and `InferenceSlutsky` are the shared toolkit modules (`spinoffs` `6a96e5c`,
`lean/shared`), staged at build time and not copied into this tree.

* `vip_const_mul`: convergence in probability to `0` is preserved by a constant factor.
* `vip_bridge`: the toolkit's `VanishesInProbability` (real-valued measures of `\{ε ≤ ‖Y‖\}`) gives this
  project's `VanishesInProb` of `\mathrm{ofReal}|Y|`.
* `gamma0_consistent`: `|(\hP I_{K-1})^{-1} - \P(I_{K-1}=1)^{-1}| = o_p(1)`, by the toolkit's Chebyshev
  law (`vanishes_of_variance_sum`) and `vanishesInProbability_inv_sub_one`.
  `risk_eq` gives `\P(I_{K-1}=1) = \E G_{K-1}(X^\star_{K-1})`.
-/

open MeasureTheory Filter Set ProbabilityTheory InferenceToolkit
open scoped ENNReal NNReal Topology

noncomputable section

namespace SurvivalDynamics

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {hd : Monotone d} {Ω : Type} [MeasurableSpace Ω]

theorem vip_const_mul {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {μ : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Y : (n : ℕ) → Ωs n → ℝ}
    (hY : VanishesInProbability μ atTop Y) (a : ℝ) :
    VanishesInProbability μ atTop (fun n ω => a * Y n ω) := by
  intro ε hε
  by_cases ha : a = 0
  · have : ∀ n, {ω | ε ≤ ‖(fun n ω => a * Y n ω) n ω‖} = ∅ := fun n => by
      ext ω; simp [ha, not_le.mpr hε]
    simp only [this, measureReal_empty]; exact tendsto_const_nhds
  · have hpos : 0 < |a| := abs_pos.mpr ha
    have e : ∀ n, {ω | ε ≤ ‖a * Y n ω‖} = {ω | ε / |a| ≤ ‖Y n ω‖} := fun n => by
      ext ω; simp only [mem_ofPred_eq, Real.norm_eq_abs, abs_mul]
      rw [div_le_iff₀ hpos, mul_comm]
    simp only [e]
    exact hY (ε / |a|) (by positivity)

theorem vip_bridge {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {μ : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Y : (n : ℕ) → Ωs n → ℝ}
    (hY : VanishesInProbability μ atTop Y) :
    VanishesInProb μ (fun n ω => ENNReal.ofReal |Y n ω|) := by
  intro ε hε
  have e : ∀ n, {ω | (ε : ℝ≥0∞) ≤ ENNReal.ofReal |Y n ω|} = {ω | (ε : ℝ) ≤ ‖Y n ω‖} := fun n => by
    ext ω
    simp only [mem_ofPred_eq, Real.norm_eq_abs]
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  simp only [e]
  have h := hY (ε : ℝ) (by exact_mod_cast hε)
  have h2 := (ENNReal.tendsto_ofReal h)
  simp only [ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  rw [ofReal_measureReal]

/-- `\P(I_{K-1} = 1) = \E G_{K-1}(X^\star_{K-1})`, `G = 1/γ_{\dot ψ}`, from `ipw`. -/
theorem risk_eq (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ) :
    M.P.real {ω | M.I (Fin.last k) ω} =
      ∫ ω, (trueWeight hd π (Fin.last k) (M.Xs (Fin.last k) ω))⁻¹ ∂M.P := by
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  set L := Fin.last k
  set F : CF k d → ℝ := fun z => (trueWeight hd π L (z.1 L))⁻¹ with hF
  have hFm : Measurable F := ((measurable_trueWeight hd hπm L).comp
    ((measurable_pi_apply L).comp measurable_fst)).inv
  have hipw := ipw M hA hπm hπb hFm L
  have e1 : (fun ω => (if M.I L ω then (1 : ℝ) else 0) * trueWeight hd π L (M.X L ω) * F (M.Zs ω)) =
      {ω | M.I L ω}.indicator 1 := by
    funext ω
    by_cases hI : M.I L ω
    · have hX := X_eq_Xs_of_I M hA hI L (by omega)
      have hw : 0 < trueWeight hd π L (M.X L ω) := by
        rw [trueWeight_split]
        have hx := hA.states_cube L ω
        have hp := hc.trans_le (hpos L _ hx)
        refine mul_pos ?_ (inv_pos.mpr hp)
        have := Gpre_bound hd hc hpos L hx
        unfold Gpre
        refine inv_pos.mpr (Finset.prod_pos fun j _ => hc.trans_le (hpos j.1 _ (restr_cube hd _ hx)))
      simp only [hF, VisitModel.Zs, hI, ↓reduceIte, one_mul, ← hX, Set.indicator_apply, mem_ofPred_eq,
        Pi.one_apply]
      exact mul_inv_cancel₀ hw.ne'
    · simp [hI]
  rw [e1, integral_indicator_one (M.measurableSet_I L)] at hipw
  rw [hipw]
  rfl

-- ---- \ref{prop:bellman-visits}, proof: finite-cost feasibility ----
--> the constant weight $\gamma_0 \equiv (\hP I_{K-1})^{-1}\mathbf{1}$ calibrates $\mathcal{K} = \operatorname{span}\{\mathbf{1}\}$ and converges in probability to $1/\E[G_{K-1}] \in [\min\griesz, \max\griesz] \subset \mathrm{int}(\mathcal{I})$.
/-- **`γ_0 = (\hP I_{K-1})^{-1} → 1/\P(I_{K-1}=1) = 1/\E G_{K-1}` in probability** (`risk_eq`).
Membership in `[\min γ_{\dot ψ}, \max γ_{\dot ψ}]` follows from `trueWeight_range`. -/
theorem gamma0_consistent (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) :
    VanishesInProb M.sampleLaw (fun _ o => ENNReal.ofReal
      |((sampleAvg o).real (fun r => ind (regB r (Fin.last k))))⁻¹ -
        (M.P.real {ω | M.I (Fin.last k) ω})⁻¹|) := by
  have := M.prob
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  set L := Fin.last k
  set p := M.P.real {ω | M.I L ω} with hp
  have hp0 : 0 < p := (pow_pos hc _).trans_le (risk_lower M hA hπm hπb hπ1 hc hpos)
  set Y : Obs k d → ℝ := fun r => ind (regB r L) with hY
  have hYm : Measurable Y := measurable_ind_regB L
  have hYb : ∀ r, Y r ∈ Set.Icc (0 : ℝ) 1 := fun r => by
    simp only [hY, ind]; split_ifs <;> simp
  have hEY : ∫ r, Y r ∂M.obsLaw = p := by
    rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable hYm.aestronglyMeasurable]
    have : (fun ω => Y (M.obs ω)) = {ω | M.I L ω}.indicator 1 := by
      funext ω; simp only [hY]; rw [VisitModel.ind_regB_obs_I]; by_cases hI : M.I L ω <;> simp [hI]
    rw [this, integral_indicator_one (M.measurableSet_I L)]
  -- Chebyshev: `\hP Y - p → 0`
  set Z : (n : ℕ) → Fin n → (Fin n → Obs k d) → ℝ := fun n j o => (n : ℝ)⁻¹ * Y (o j) with hZ
  have hZm : ∀ n j, Measurable (Z n j) := fun n j => measurable_const.mul (hYm.comp (measurable_pi_apply j))
  have hind : ∀ n, iIndepFun (Z n) (M.sampleLaw n) := fun n => by
    have := iIndepFun_pi (μ := fun _ : Fin n => M.obsLaw) (X := fun _ r => (n : ℝ)⁻¹ * Y r)
      (fun _ => (measurable_const.mul hYm).aemeasurable)
    exact this
  have hL2 : ∀ n j, MemLp (Z n j) 2 (M.sampleLaw n) := fun n j =>
    MemLp.of_bound (hZm n j).aestronglyMeasurable (n : ℝ)⁻¹ (Eventually.of_forall fun o => by
      simp only [hZ, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
      have := hYb (o j)
      calc (n : ℝ)⁻¹ * |Y (o j)| ≤ (n : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg this.1]; exact this.2) (by positivity)
        _ = (n : ℝ)⁻¹ := mul_one _)
  have hvar : Tendsto (fun n => ∑ j, variance (Z n j) (M.sampleLaw n)) atTop (𝓝 0) := by
    have hub : ∀ n, ∑ j, variance (Z n j) (M.sampleLaw n) ≤ (4 * (n : ℝ))⁻¹ := fun n => by
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp
      calc ∑ j, variance (Z n j) (M.sampleLaw n) ≤ ∑ _j : Fin n, (((n : ℝ)⁻¹ - 0) / 2) ^ 2 :=
            Finset.sum_le_sum fun j _ => variance_le_sq_of_bounded (Eventually.of_forall fun o => by
              have := hYb (o j)
              simp only [hZ, Set.mem_Icc]
              constructor
              · exact mul_nonneg (by positivity) this.1
              · calc (n : ℝ)⁻¹ * Y (o j) ≤ (n : ℝ)⁻¹ * 1 :=
                      mul_le_mul_of_nonneg_left this.2 (by positivity)
                  _ = (n : ℝ)⁻¹ := mul_one _) (hZm n j).aemeasurable
        _ = (4 * (n : ℝ))⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
            field_simp; ring
    refine squeeze_zero (fun n => Finset.sum_nonneg fun j _ => variance_nonneg _ _) hub ?_
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hcheb := vanishes_of_variance_sum (k := fun n => n) hind hL2 hvar
  -- `∑_j (Z_j - \E Z_j) = \hP Y - p` for `n ≥ 1`
  have hEZ : ∀ n (j : Fin n), ∫ o, Z n j o ∂M.sampleLaw n = (n : ℝ)⁻¹ * p := fun n j => by
    simp only [hZ]
    rw [integral_const_mul, VisitModel.sampleLaw, ← hEY]
    congr 1
    have h := (measurePreserving_eval (fun _ : Fin n => M.obsLaw) j).map_eq
    calc ∫ o, Y (o j) ∂Measure.pi (fun _ : Fin n => M.obsLaw)
        = ∫ y, Y y ∂(Measure.pi (fun _ : Fin n => M.obsLaw)).map (Function.eval j) :=
          (integral_map (measurable_pi_apply j).aemeasurable (by rw [h]; exact hYm.aestronglyMeasurable)).symm
      _ = ∫ y, Y y ∂M.obsLaw := by rw [h]
  have hsum : ∀ n, 1 ≤ n → ∀ o : Fin n → Obs k d,
      ∑ j, (Z n j o - ∫ x, Z n j x ∂M.sampleLaw n) = (sampleAvg o).real Y - p := fun n hn o => by
    rw [Finset.sum_congr rfl fun j _ => by rw [hEZ n j]]
    simp only [hZ, sampleAvg]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hdiff : VanishesInProbability M.sampleLaw atTop (fun n o => (sampleAvg o).real Y - p) := by
    intro ε hε
    refine (hcheb ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext o; simp only [mem_ofPred_eq, hsum n hn o]
  -- `R = \hP Y / p → 1`, so `R^{-1} → 1`
  have hR : VanishesInProbability M.sampleLaw atTop (fun n o => (sampleAvg o).real Y / p - 1) := by
    have := vip_const_mul hdiff p⁻¹
    refine fun ε hε => (this ε hε).congr fun n => ?_
    congr 1; ext o; simp only [mem_ofPred_eq]
    rw [show p⁻¹ * ((sampleAvg o).real Y - p) = (sampleAvg o).real Y / p - 1 by field_simp]
  have hRinv := vanishesInProbability_inv_sub_one hR
  have hfin := vip_const_mul hRinv p⁻¹
  refine vip_bridge (fun ε hε => (hfin ε hε).congr fun n => ?_)
  congr 1; ext o; simp only [mem_ofPred_eq]
  have e : p⁻¹ * (((sampleAvg o).real Y / p)⁻¹ - 1) = ((sampleAvg o).real Y)⁻¹ - p⁻¹ := by
    rw [inv_div]
    by_cases h0 : (sampleAvg o).real Y = 0
    · simp [h0]
    · field_simp
  rw [e]

end SurvivalDynamics

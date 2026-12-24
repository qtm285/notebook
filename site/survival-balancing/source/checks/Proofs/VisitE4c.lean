import VisitE4b2

/-!
# E4c1: `\mathcal B h ∈ Γ` and (A1) on `𝒟_n` at visits

* `integral_mul_eq_zero_of_setIntegral`: if `∫_{Y⁻¹B} F = 0` for every measurable `B`, then
  `∫ φ(Y)F = 0` for every bounded measurable `φ`. The proof takes the conditional expectation on
  `σ(Y)`.
* `BV`: `\mathcal Bh ∈ Γ` with slots `h_t − \mathcal T_t h_{t+1}` (`h_K = 0`). By condition (iii), `\mathcal T_t`
  maps `U_{s,t+1}` boundedly into `U_{s,t}`, so `‖\mathcal Bh‖_Γ ≤ (1 + C_{\mathcal T})‖h‖` (`norm_BV_le`).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

/-- **Orthogonality to `σ(Y)` extends from sets to bounded functions.** -/
theorem integral_mul_eq_zero_of_setIntegral {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → E} (hY : Measurable Y) {F : Ω → ℝ}
    (hF : Integrable F P) (h0 : ∀ B : Set E, MeasurableSet B → ∫ ω in Y ⁻¹' B, F ω ∂P = 0)
    {φ : E → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : ∀ x, |φ x| ≤ c) :
    ∫ ω, φ (Y ω) * F ω ∂P = 0 := by
  set m : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
  have hm : m ≤ mΩ := hY.comap_le
  have hce : (fun _ => (0 : ℝ)) =ᵐ[P] P[F | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hF (fun _ _ _ => integrableOn_const ?_)
      (fun s hs _ => ?_) aestronglyMeasurable_const
    · exact measure_ne_top _ _
    · obtain ⟨B, hB, rfl⟩ := hs
      rw [h0 B hB]; simp
  have hφm : StronglyMeasurable[m] fun ω => φ (Y ω) :=
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hmul := condExp_stronglyMeasurable_mul_of_bound hm hφm hF c
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hc _)
  calc ∫ ω, φ (Y ω) * F ω ∂P = ∫ ω, P[(fun ω => φ (Y ω)) * F | m] ω ∂P :=
        (integral_condExp hm).symm
    _ = ∫ ω, φ (Y ω) * P[F | m] ω ∂P := integral_congr_ae hmul
    _ = 0 := by
        rw [integral_congr_ae (hce.mono fun ω h => by simp [← h] : (fun ω => φ (Y ω) * P[F | m] ω) =ᵐ[P] fun _ => (0 : ℝ))]
        simp

namespace VisitHilbert

open MixSob

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)
variable (s : ℝ) [Fact (1 / 2 < s)]

open Classical in
/-- **Condition (iii) with a `Γ`-representative**: `\E[I_t φ(X_t) h_{t+1}(X_{t+1})] = \E[I_t φ(X_t) G(X_t)]`
for bounded measurable `φ`, where `G ∈ U_{s,t}` and `‖G‖ ≤ C_t‖h_{t+1}‖`. -/
theorem exists_TV {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion} (hA : VisitAssumptions M hd π)
    (hC : VisitConditions s M hd π χ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (h : GammaV s d) (t : Fin (k + 1)) (ht : t.val + 1 < k + 1),
      ∃ G : Hmix s (d t), ‖G‖ ≤ Cs * ‖h‖ ∧
        ∀ φ : (Fin (d t) → ℝ) → ℝ, Measurable φ → ∀ c, (∀ x, |φ x| ≤ c) →
          ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) *
              iota s h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) ∂M.P =
            ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) * evalH s G (M.X t ω) ∂M.P := by
  classical
  choose T C hTC using hC.iii_transition
  set Cs : ℝ := ∑ t : Fin (k + 1), if ht : t.val + 1 < k + 1 then (C t ht : ℝ) else 0
  have hCs : ∀ t ht, (C t ht : ℝ) ≤ Cs := fun t ht => by
    have h1 : (C t ht : ℝ) ≤ (fun t : Fin (k + 1) =>
        if ht : t.val + 1 < k + 1 then (C t ht : ℝ) else 0) t := by
      show (C t ht : ℝ) ≤ if ht : t.val + 1 < k + 1 then (C t ht : ℝ) else 0
      split_ifs
      exact le_rfl
    exact h1.trans (Finset.single_le_sum (f := fun t : Fin (k + 1) =>
      if ht : t.val + 1 < k + 1 then (C t ht : ℝ) else 0) (fun t _ => by split_ifs <;> positivity)
      (Finset.mem_univ t))
  refine ⟨Cs, Finset.sum_nonneg fun t _ => by split_ifs <;> positivity, fun h t ht => ?_⟩
  set t' : Fin (k + 1) := ⟨t.val + 1, ht⟩
  set g := iota s h t'
  have hg : mixNorm s (d t') g < ⊤ := inU_iota s h t'
  obtain ⟨hbd, hid⟩ := hTC t ht g hg
  have hTg : mixNorm s (d t) (T t ht g) < ⊤ :=
    lt_of_le_of_lt hbd (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)
  obtain ⟨G, hG⟩ := (mixNorm_lt_top_iff s _).mp hTg
  refine ⟨G, ?_, fun φ hφ c hc => ?_⟩
  · have e1 := mixNorm_eq_norm s G (T t ht g) hG
    have e2 : mixNorm s (d t') g = ENNReal.ofReal ‖h.ofLp t'‖ := mixNorm_iota s h t'
    rw [e1, e2] at hbd
    have h3 : ‖G‖ ≤ C t ht * ‖h.ofLp t'‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hbd
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd
    exact h3.trans (mul_le_mul (hCs t ht) (PiLp.norm_apply_le h t') (norm_nonneg _)
      ((NNReal.coe_nonneg _).trans (hCs t ht)))
  · -- `F = I_t(h_{t+1}(X_{t+1}) − G(X_t))` is orthogonal to `σ(X_t)`
    have hcube := hA.states_cube
    have hgc : Continuous g := continuous_evalH s _
    have hGc : Continuous (evalH s G) := continuous_evalH s G
    obtain ⟨Bg, hBg⟩ : ∃ B, ∀ ω, |g (M.X t' ω)| ≤ B :=
      ⟨_, fun ω => abs_iota_le_global s h t' (M.X t' ω)⟩
    obtain ⟨BG, hBG⟩ : ∃ B, ∀ x, |evalH s G x| ≤ B := ⟨_, abs_evalH_le_global s G⟩
    have hIm : Measurable fun ω => if M.I t ω then (1 : ℝ) else 0 :=
      Measurable.ite (M.measurableSet_I t) measurable_const measurable_const
    have hIb : ∀ ω, |(if M.I t ω then (1 : ℝ) else 0)| ≤ 1 := fun ω => by split_ifs <;> norm_num
    set F : Ω → ℝ := fun ω => (if M.I t ω then (1 : ℝ) else 0) *
      (g (M.X t' ω) - evalH s G (M.X t ω))
    have hFm : Measurable F := hIm.mul ((hgc.measurable.comp (M.mX t')).sub
      (hGc.measurable.comp (M.mX t)))
    have hFi : Integrable F M.P := Integrable.of_bound hFm.aestronglyMeasurable (Bg + BG)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hIb ω)).trans ?_
        exact (abs_sub _ _).trans (add_le_add (hBg ω) (hBG _)))
    have h0 : ∀ B : Set (Fin (d t) → ℝ), MeasurableSet B → ∫ ω in M.X t ⁻¹' B, F ω ∂M.P = 0 := by
      intro B hB
      have hS : MeasurableSet {ω | M.I t ω ∧ M.X t ω ∈ B} := (M.measurableSet_I t).inter ((M.mX t) hB)
      have e : ∫ ω in M.X t ⁻¹' B, F ω ∂M.P =
          ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, (g (M.X t' ω) - evalH s G (M.X t ω)) ∂M.P := by
        have : (fun ω => F ω) = {ω | M.I t ω}.indicator
            (fun ω => g (M.X t' ω) - evalH s G (M.X t ω)) := by
          funext ω; by_cases hI : M.I t ω <;> simp [F, hI]
        have hset : M.X t ⁻¹' B ∩ {ω | M.I t ω} = {ω | M.I t ω ∧ M.X t ω ∈ B} := by
          ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]; exact and_comm
        rw [this, setIntegral_indicator (M.measurableSet_I t), hset]
      have hid' := hid B hB
      have hTG : ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, T t ht g (M.X t ω) ∂M.P =
          ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, evalH s G (M.X t ω) ∂M.P :=
        setIntegral_congr_fun hS fun ω _ => hG _ (hcube t ω)
      rw [e, integral_sub, hid', hTG, sub_self]
      · exact (Integrable.of_bound (hgc.measurable.comp (M.mX t')).aestronglyMeasurable Bg
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hBg ω)).integrableOn
      · exact (Integrable.of_bound (hGc.measurable.comp (M.mX t)).aestronglyMeasurable BG
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hBG _)).integrableOn
    have hz := integral_mul_eq_zero_of_setIntegral (M.mX t) hFi h0 hφ hc
    have hi1 : Integrable (fun ω => (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) *
        g (M.X t' ω)) M.P :=
      Integrable.of_bound ((hIm.mul (hφ.comp (M.mX t))).mul (hgc.measurable.comp (M.mX t'))).aestronglyMeasurable
        (|c| * Bg) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          refine mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (hIb ω)).trans
            ((hc _).trans (le_abs_self c))) (hBg ω) (abs_nonneg _) (abs_nonneg _))
    have hi2 : Integrable (fun ω => (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) *
        evalH s G (M.X t ω)) M.P :=
      Integrable.of_bound ((hIm.mul (hφ.comp (M.mX t))).mul (hGc.measurable.comp (M.mX t))).aestronglyMeasurable
        (|c| * BG) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          refine mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (hIb ω)).trans
            ((hc _).trans (le_abs_self c))) (hBG _) (abs_nonneg _) (abs_nonneg _))
    have e : (fun ω => φ (M.X t ω) * F ω) = fun ω =>
        (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) * g (M.X t' ω) -
          (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) * evalH s G (M.X t ω) := by
      funext ω; simp only [F]; ring
    rw [e, integral_sub hi1 hi2, sub_eq_zero] at hz
    exact hz

open Classical in
/-- **`\mathcal Bh ∈ Γ`**, with slots `h_t − \mathcal T_t h_{t+1}` (`h_K = 0`), `‖\mathcal Bh‖ ≤ (1 + (k+1)C)‖h‖`,
and the tower identity `\E[I_tφ(X_t)(h_t(X_t) − h_{t+1}(X_{t+1}))] = \E[I_tφ(X_t)(\mathcal Bh)_t(X_t)]`. -/
theorem exists_BV {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion} (hA : VisitAssumptions M hd π)
    (hC : VisitConditions s M hd π χ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ h : GammaV s d, ∃ Bh : GammaV s d,
      ‖Bh‖ ≤ (1 + (k + 1) * Cs) * ‖h‖ ∧
      (∀ (t : Fin (k + 1)) (φ : (Fin (d t) → ℝ) → ℝ), Measurable φ → ∀ c, (∀ x, |φ x| ≤ c) →
        ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) *
            (iota s h t (M.X t ω) - nextVal (iota s h) (M.obs ω) t) ∂M.P =
          ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) * iota s Bh t (M.X t ω) ∂M.P) ∧
      (∀ (t : Fin (k + 1)) (ht : t.val + 1 < k + 1),
        ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2 ∂M.P ≤
          ∫ ω, (if M.I t ω then (1 : ℝ) else 0) *
            iota s h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) ^ 2 ∂M.P) ∧
      (∀ t : Fin (k + 1), ¬ t.val + 1 < k + 1 → ∀ x, iota s Bh t x = iota s h t x) := by
  obtain ⟨Cs, hCs0, hTV⟩ := exists_TV M s hA hC
  refine ⟨Cs, hCs0, fun h => ?_⟩
  choose G hGn hGid using hTV h
  set Gv : GammaV s d := WithLp.toLp 2 fun t => if ht : t.val + 1 < k + 1 then G t ht else 0
  have hiotaG : ∀ t x, iota s (h - Gv) t x = iota s h t x -
      (if ht : t.val + 1 < k + 1 then evalH s (G t ht) x else 0) := fun t x => by
    simp only [iota, WithLp.ofLp_sub, Pi.sub_apply, evalH_sub']
    congr 1
    show evalH s (if ht : t.val + 1 < k + 1 then G t ht else 0) x = _
    split_ifs
    · rfl
    · simp [evalH]
  refine ⟨h - Gv, ?_, fun t φ hφ c hc => ?_, fun t ht => ?_, fun t ht x => ?_⟩
  · have hGv : ‖Gv‖ ≤ (k + 1) * Cs * ‖h‖ := by
      have hsq : ‖Gv‖ ^ 2 ≤ ((k + 1) * Cs * ‖h‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have : ∀ t, ‖Gv.ofLp t‖ ^ 2 ≤ (Cs * ‖h‖) ^ 2 := fun t => by
          show ‖(if ht : t.val + 1 < k + 1 then G t ht else 0)‖ ^ 2 ≤ _
          split_ifs with ht
          · exact pow_le_pow_left₀ (norm_nonneg _) (hGn t ht) 2
          · rw [norm_zero, zero_pow two_ne_zero]; positivity
        calc ∑ t, ‖Gv.ofLp t‖ ^ 2 ≤ ∑ _t : Fin (k + 1), (Cs * ‖h‖) ^ 2 :=
              Finset.sum_le_sum fun t _ => this t
          _ = (k + 1) * (Cs * ‖h‖) ^ 2 := by simp
          _ ≤ ((k + 1) * Cs * ‖h‖) ^ 2 := by
              have h1 : (1 : ℝ) ≤ k + 1 := by linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
              have : (k + 1 : ℝ) ≤ (k + 1) ^ 2 := by nlinarith
              nlinarith [sq_nonneg (Cs * ‖h‖)]
      exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.mp hsq
    calc ‖h - Gv‖ ≤ ‖h‖ + ‖Gv‖ := norm_sub_le _ _
      _ ≤ ‖h‖ + (k + 1) * Cs * ‖h‖ := by linarith
      _ = _ := by ring
  · simp_rw [hiotaG t]
    have hIm : Measurable fun ω => if M.I t ω then (1 : ℝ) else 0 :=
      Measurable.ite (M.measurableSet_I t) measurable_const measurable_const
    have hIb : ∀ ω, |(if M.I t ω then (1 : ℝ) else 0)| ≤ 1 := fun ω => by split_ifs <;> norm_num
    have hbd : ∀ (f : Ω → ℝ), Measurable f → (∃ B, ∀ ω, |f ω| ≤ B) →
        Integrable (fun ω => (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) * f ω) M.P := by
      rintro f hf ⟨B, hB⟩
      exact Integrable.of_bound ((hIm.mul (hφ.comp (M.mX t))).mul hf).aestronglyMeasurable
        (|c| * B) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (hIb ω)).trans
            ((hc _).trans (le_abs_self c))) (hB ω) (abs_nonneg _) (abs_nonneg _))
    have hht : Measurable fun ω => iota s h t (M.X t ω) := (continuous_evalH s _).measurable.comp (M.mX t)
    have hhtB : ∃ B, ∀ ω, |iota s h t (M.X t ω)| ≤ B := ⟨_, fun ω => abs_iota_le_global s h t _⟩
    by_cases ht : t.val + 1 < k + 1
    · have hnext : ∀ ω, nextVal (iota s h) (M.obs ω) t = iota s h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) :=
        fun ω => by simp only [nextVal, ht, ↓reduceDIte]; rfl
      simp only [ht, ↓reduceDIte, hnext, mul_sub]
      have hn : Measurable fun ω => iota s h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) :=
        (continuous_evalH s _).measurable.comp (M.mX _)
      have hG : Measurable fun ω => evalH s (G t ht) (M.X t ω) :=
        (continuous_evalH s _).measurable.comp (M.mX t)
      rw [integral_sub (hbd _ hht hhtB) (hbd _ hn ⟨_, fun ω => abs_iota_le_global s h _ _⟩),
        integral_sub (hbd _ hht hhtB) (hbd _ hG ⟨_, fun ω => abs_evalH_le_global s _ _⟩),
        hGid t ht φ hφ c hc]
    · have hnext : ∀ ω, nextVal (iota s h) (M.obs ω) t = 0 :=
        fun ω => by simp only [nextVal, ht, ↓reduceDIte]
      simp only [ht, ↓reduceDIte, hnext, sub_zero]
  · -- Jensen: `\E[I_tG(X_t)²] ≤ \E[I_t h_{t+1}(X_{t+1})²]`
    have hdiff : ∀ x, iota s h t x - iota s (h - Gv) t x = evalH s (G t ht) x := fun x => by
      rw [hiotaG t x]; simp only [ht, ↓reduceDIte]; ring
    simp_rw [hdiff]
    set g := fun ω => iota s h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω)
    set Gx := fun ω => evalH s (G t ht) (M.X t ω)
    have hIm : Measurable fun ω => if M.I t ω then (1 : ℝ) else 0 :=
      Measurable.ite (M.measurableSet_I t) measurable_const measurable_const
    have hIb : ∀ ω, |(if M.I t ω then (1 : ℝ) else 0)| ≤ 1 := fun ω => by split_ifs <;> norm_num
    have hI0 : ∀ ω, 0 ≤ (if M.I t ω then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    have hgm : Measurable g := (continuous_evalH s _).measurable.comp (M.mX _)
    have hGm : Measurable Gx := (continuous_evalH s _).measurable.comp (M.mX t)
    obtain ⟨Bg, hBg⟩ : ∃ B, ∀ ω, |g ω| ≤ B := ⟨_, fun ω => abs_iota_le_global s h _ _⟩
    obtain ⟨BG, hBG⟩ : ∃ B, ∀ x, |evalH s (G t ht) x| ≤ B := ⟨_, abs_evalH_le_global s _⟩
    have hint : ∀ (u v : Ω → ℝ), Measurable u → Measurable v → (∀ ω, |u ω| ≤ Bg + BG) →
        (∀ ω, |v ω| ≤ Bg + BG) →
        Integrable (fun ω => (if M.I t ω then (1 : ℝ) else 0) * (u ω * v ω)) M.P :=
      fun u v hu hv hub hvb => Integrable.of_bound (hIm.mul (hu.mul hv)).aestronglyMeasurable
        ((Bg + BG) * (Bg + BG)) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact (mul_le_of_le_one_left (by positivity) (hIb ω)).trans
            (mul_le_mul (hub ω) (hvb ω) (abs_nonneg _) ((abs_nonneg _).trans (hub ω))))
    have hgb : ∀ ω, |g ω| ≤ Bg + BG := fun ω => (hBg ω).trans (by linarith [(abs_nonneg _).trans (hBG 0)])
    have hGb : ∀ ω, |Gx ω| ≤ Bg + BG := fun ω => (hBG _).trans (by linarith [(abs_nonneg _).trans (hBg ω)])
    -- the tower identity at `φ = G`
    have htow := hGid t ht (evalH s (G t ht)) (continuous_evalH s _).measurable BG hBG
    have hgG : ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * (Gx ω * g ω) ∂M.P =
        ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * (Gx ω * Gx ω) ∂M.P := by
      have e1 : (fun ω => (if M.I t ω then (1 : ℝ) else 0) * (Gx ω * g ω)) = fun ω =>
          (if M.I t ω then (1 : ℝ) else 0) * evalH s (G t ht) (M.X t ω) *
            iota s h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) := by funext ω; simp only [g, Gx]; ring
      have e2 : (fun ω => (if M.I t ω then (1 : ℝ) else 0) * (Gx ω * Gx ω)) = fun ω =>
          (if M.I t ω then (1 : ℝ) else 0) * evalH s (G t ht) (M.X t ω) *
            evalH s (G t ht) (M.X t ω) := by funext ω; simp only [Gx]; ring
      rw [e1, e2]; exact htow
    have hsq : 0 ≤ ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * ((g ω - Gx ω) * (g ω - Gx ω)) ∂M.P :=
      integral_nonneg fun ω => mul_nonneg (hI0 ω) (mul_self_nonneg _)
    have hexp : ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * ((g ω - Gx ω) * (g ω - Gx ω)) ∂M.P =
        ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * (g ω * g ω) ∂M.P -
          2 * ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * (Gx ω * g ω) ∂M.P +
            ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * (Gx ω * Gx ω) ∂M.P := by
      rw [← integral_const_mul, ← integral_sub (hint _ _ hgm hgm hgb hgb)
        ((hint _ _ hGm hgm hGb hgb).const_mul 2), ← integral_add _ (hint _ _ hGm hGm hGb hGb)]
      · congr 1; funext ω; ring
      · exact (hint _ _ hgm hgm hgb hgb).sub ((hint _ _ hGm hgm hGb hgb).const_mul 2)
    have e3 : (fun ω => (if M.I t ω then (1 : ℝ) else 0) * evalH s (G t ht) (M.X t ω) ^ 2) =
        fun ω => (if M.I t ω then (1 : ℝ) else 0) * (Gx ω * Gx ω) := by funext ω; simp only [Gx]; ring
    have e4 : (fun ω => (if M.I t ω then (1 : ℝ) else 0) *
        iota s h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) ^ 2) =
        fun ω => (if M.I t ω then (1 : ℝ) else 0) * (g ω * g ω) := by funext ω; simp only [g]; ring
    rw [e3, e4]
    linarith
  · rw [hiotaG t x]; simp [ht]

open Classical in
/-- **The tower identity**: `⟪δ, L_\P h⟫ = (k+1)∫ δ·\mathcal Bh dm`, for any `\mathcal Bh` with the slotwise
tower identity of `exists_BV`. -/
theorem inner_L_eq_of_tower {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (h Bh : GammaV s d)
    (hBid : ∀ (t : Fin (k + 1)) (φ : (Fin (d t) → ℝ) → ℝ), Measurable φ → ∀ c, (∀ x, |φ x| ≤ c) →
        ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) *
            (iota s h t (M.X t ω) - nextVal (iota s h) (M.obs ω) t) ∂M.P =
          ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * φ (M.X t ω) * iota s Bh t (M.X t ω) ∂M.P)
    (δ : GammaV s d) :
    ⟪δ, (DpV s hd M hA).L h⟫_ℝ =
      ((k : ℝ) + 1) * ∫ z, (KV s).ev δ z * (KV s).ev Bh z ∂(mV M.obsLaw) := by
  have := isFiniteMeasure_mV M.obsLaw
  have hcube := hA.states_cube
  -- left side as a sum over slots on `Ω`
  have hL : ⟪δ, (DpV s hd M hA).L h⟫_ℝ = ∑ t, ∫ ω, (if M.I t ω then (1 : ℝ) else 0) *
      iota s δ t (M.X t ω) * (iota s h t (M.X t ω) - nextVal (iota s h) (M.obs ω) t) ∂M.P := by
    show ⟪δ, LV s M.obsLaw (ae_obsLaw_inCube M hA) h⟫_ℝ = _
    rw [inner_LV]
    have hFm : Measurable (Fint s h δ) := by
      unfold Fint
      exact Finset.measurable_sum _ fun t _ => (measurable_iota_state s δ t).mul (measurable_wV s h t)
    rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable hFm.aestronglyMeasurable]
    unfold Fint
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun t _ => integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [wV, VisitModel.ind_regB_obs_I]
      show iota s δ t (M.X t ω) * ((if M.I t ω then (1 : ℝ) else 0) *
        (iota s h t (M.X t ω) - nextVal (iota s h) (M.obs ω) t)) = _
      ring
    · intro t _
      refine Integrable.of_bound (((measurable_iota_state s δ t).mul (measurable_wV s h t)).comp
        M.measurable_obs).aestronglyMeasurable
        ((kapStar s d * ‖δ‖) * (2 * (kapStar s d * ‖h‖))) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_iota_le_global s δ t _) (abs_wV_le_global s h _ t) (abs_nonneg _)
        (mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (norm_nonneg _))
  -- right side as a sum over slots on `Ω`
  have hfm : Measurable fun z => (KV s).ev δ z * (KV s).ev Bh z := ((KV s).meas δ).mul ((KV s).meas Bh)
  have hfb : ∀ z, |(KV s).ev δ z * (KV s).ev Bh z| ≤ ((KV (d := d) s).κ * ‖δ‖) * ((KV (d := d) s).κ * ‖Bh‖) :=
    fun z => by
      rw [abs_mul]
      have := (KV (d := d) s).kappa_pos
      exact mul_le_mul ((KV s).abs_ev_le δ z) ((KV s).abs_ev_le Bh z) (abs_nonneg _) (by positivity)
  rw [integral_mV M.obsLaw hfm hfb, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, hL]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmt : Measurable fun o : Obs k d =>
      ind (regB o t) * ((KV s).ev δ (stateZ t o) * (KV s).ev Bh (stateZ t o)) :=
    (measurable_ind_regB t).mul (hfm.comp (measurable_stateZ t))
  rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable hmt.aestronglyMeasurable]
  rw [hBid t (iota s δ t) (continuous_evalH s _).measurable _ (fun x => abs_iota_le_global s δ t x)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [VisitModel.ind_regB_obs_I]
  show _ = (if M.I t ω then (1 : ℝ) else 0) * ((KV s).ev δ (padState t (M.X t ω), (t : ℕ)) *
    (KV s).ev Bh (padState t (M.X t ω), (t : ℕ)))
  rw [ev_KV_pad s δ t (hcube t ω), ev_KV_pad s Bh t (hcube t ω)]
  simp only [iota]; ring

/-- **The tower identity**, with `\mathcal Bh` from `exists_BV`. -/
theorem inner_L_eq_B {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion}
    (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ h : GammaV s d, ∃ Bh : GammaV s d,
      ‖Bh‖ ≤ (1 + (k + 1) * Cs) * ‖h‖ ∧
      ∀ δ, ⟪δ, (DpV s hd M hA).L h⟫_ℝ =
        ((k : ℝ) + 1) * ∫ z, (KV s).ev δ z * (KV s).ev Bh z ∂(mV M.obsLaw) := by
  obtain ⟨Cs, hCs, hBV⟩ := exists_BV M s hA hC
  refine ⟨Cs, hCs, fun h => ?_⟩
  obtain ⟨Bh, hBn, hBid, -, -⟩ := hBV h
  exact ⟨Bh, hBn, inner_L_eq_of_tower M s hA h Bh hBid⟩

/-- `y² ≤ D(ay + b)`, `a, b, D ≥ 0` ⟹ `y ≤ Da + \sqrt{Db}`. -/
theorem le_of_sq_le_lin {y D a b : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : y ^ 2 ≤ D * (a * y + b)) : y ≤ D * a + Real.sqrt (D * b) := by
  by_contra hlt
  push Not at hlt
  have hs := Real.sqrt_nonneg (D * b)
  have hss : Real.sqrt (D * b) * Real.sqrt (D * b) = D * b := Real.mul_self_sqrt (by positivity)
  have h1 : y * (D * a) + y * Real.sqrt (D * b) < y * y := by
    have : 0 < y := lt_of_le_of_lt (by positivity) hlt
    nlinarith
  have hDa := mul_nonneg hD ha
  have h2 : Real.sqrt (D * b) * Real.sqrt (D * b) ≤ y * Real.sqrt (D * b) :=
    mul_le_mul_of_nonneg_right (by linarith) hs
  nlinarith

-- ---- \ref{lem:bellman-ridge-deficit} ((A1) on `𝒟_n`), at visits ----
--> $\|\mathcal{B}(\phi - q)\|_m^2 \le C_{\mathcal{B}}\bigl\{D_{\Phi^\conj}(L_{\P}\phi, u^\star) + \|L_{\P}q - u^\star\|_{P,w,*}^2 + \epsilon_{\eta_\Gamma}^2\rho(\phi - q)^2\bigr\}$
/-- **(A1) at visits, `W`-free**: if `‖L_\P h‖_{P,w,*} ≤ D` (that is, `⟪δ, L_\P h⟫ ≤ D\sqrt{Q(δ) + η‖δ‖²}`), with
`Q ≤ C_χ‖·‖²_m` on the tube, then `‖\mathcal Bh‖_m ≤ \frac{D}{k+1}\sqrt{C_χ} + \sqrt{\frac{D}{k+1}\sqrt η‖\mathcal Bh‖_Γ}`. -/
theorem B_small {Bh h : GammaV s d} {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hB : ∀ δ, ⟪δ, (DpV s hd M hA).L h⟫_ℝ =
      ((k : ℝ) + 1) * ∫ z, (KV s).ev δ z * (KV s).ev Bh z ∂(mV M.obsLaw))
    {Qc : GammaV s d → ℝ} {η D Cχ : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D) (hCχ : 0 ≤ Cχ)
    (hQ : Qc Bh ≤ Cχ * ∫ z, (KV s).ev Bh z ^ 2 ∂(mV M.obsLaw))
    (hdual : ∀ δ, ⟪δ, (DpV s hd M hA).L h⟫_ℝ ≤ D * Real.sqrt (Qc δ + η * ‖δ‖ ^ 2)) :
    Real.sqrt (∫ z, (KV s).ev Bh z ^ 2 ∂(mV M.obsLaw)) ≤
      D / ((k : ℝ) + 1) * Real.sqrt Cχ +
        Real.sqrt (D / ((k : ℝ) + 1) * (Real.sqrt η * ‖Bh‖)) := by
  have := isFiniteMeasure_mV M.obsLaw
  set x := ∫ z, (KV s).ev Bh z ^ 2 ∂(mV M.obsLaw)
  have hx : 0 ≤ x := integral_nonneg fun z => sq_nonneg _
  set y := Real.sqrt x
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := hdual Bh
  rw [hB Bh] at h1
  have hxx : ∫ z, (KV s).ev Bh z * (KV s).ev Bh z ∂(mV M.obsLaw) = x := by
    simp only [x, sq]
  rw [hxx] at h1
  have h2 : Real.sqrt (Qc Bh + η * ‖Bh‖ ^ 2) ≤ Real.sqrt Cχ * y + Real.sqrt η * ‖Bh‖ := by
    calc Real.sqrt (Qc Bh + η * ‖Bh‖ ^ 2) ≤ Real.sqrt (Cχ * x + η * ‖Bh‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt (Cχ * x) + Real.sqrt (η * ‖Bh‖ ^ 2) := by
          have hu : 0 ≤ Cχ * x := by positivity
          have hv : 0 ≤ η * ‖Bh‖ ^ 2 := by positivity
          rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (Cχ * x)) (Real.sqrt_nonneg (η * ‖Bh‖ ^ 2)))]
          refine Real.sqrt_le_sqrt ?_
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg (Cχ * x),
            Real.sqrt_nonneg (η * ‖Bh‖ ^ 2), mul_nonneg (Real.sqrt_nonneg (Cχ * x))
              (Real.sqrt_nonneg (η * ‖Bh‖ ^ 2))]
      _ = Real.sqrt Cχ * y + Real.sqrt η * ‖Bh‖ := by
          rw [Real.sqrt_mul hCχ, Real.sqrt_mul hη, Real.sqrt_sq (norm_nonneg _)]
  have hyy : y ^ 2 = x := Real.sq_sqrt hx
  have h3 : y ^ 2 ≤ D / ((k : ℝ) + 1) * (Real.sqrt Cχ * y + Real.sqrt η * ‖Bh‖) := by
    rw [hyy, div_mul_eq_mul_div, le_div_iff₀ hk]
    calc x * ((k : ℝ) + 1) = ((k : ℝ) + 1) * x := by ring
      _ ≤ D * Real.sqrt (Qc Bh + η * ‖Bh‖ ^ 2) := h1
      _ ≤ D * (Real.sqrt Cχ * y + Real.sqrt η * ‖Bh‖) := mul_le_mul_of_nonneg_left h2 hD
  exact le_of_sq_le_lin (by positivity) (Real.sqrt_nonneg _) (by positivity) h3

/-! ## Stability: the propensity lower bound -/

theorem I_iff (t : Fin (k + 1)) (ω : Ω) : M.I t ω ↔ M.Iprev t ω ∧ M.D t ω = true := by
  constructor
  · intro h; exact ⟨fun j hj => h j hj.le, h t le_rfl⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact h1 j hlt
    · exact h2

open Classical in
/-- **`\E[I_t f(X_t)] ≥ c\E[I_{t-1} f(X_t)]`** for bounded measurable `f ≥ 0`. `F = 𝟙_{I_{t-1}}(𝟙_{D_t} − π_t(X_t))`
is orthogonal to `σ(X_t)` by `propensity`; `positivity` gives `π_t ≥ c`. -/
theorem propensity_lower {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    {c : ℝ} (hc : 0 < c) (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x)
    (t : Fin (k + 1)) {f : (Fin (d t) → ℝ) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {B : ℝ}
    (hfB : ∀ x, f x ≤ B) :
    c * ∫ ω, (if M.Iprev t ω then (1 : ℝ) else 0) * f (M.X t ω) ∂M.P ≤
      ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * f (M.X t ω) ∂M.P := by
  have hcube := hA.states_cube
  have hIp : MeasurableSet {ω | M.Iprev t ω} := by
    have : {ω | M.Iprev t ω} = ⋂ j ∈ {j : Fin (k + 1) | j < t}, {ω | M.D j ω = true} := by
      ext ω; simp [VisitModel.Iprev]
    rw [this]
    exact MeasurableSet.biInter (to_countable _) fun j _ => (M.mD j) (measurableSet_singleton _)
  have hD : MeasurableSet {ω | M.D t ω = true} := (M.mD t) (measurableSet_singleton _)
  set ip : Ω → ℝ := fun ω => if M.Iprev t ω then (1 : ℝ) else 0
  set iD : Ω → ℝ := fun ω => if M.D t ω = true then (1 : ℝ) else 0
  have hipm : Measurable ip := Measurable.ite hIp measurable_const measurable_const
  have hiDm : Measurable iD := Measurable.ite hD measurable_const measurable_const
  have hpx : Measurable fun ω => π t (M.X t ω) := (hπm t).comp (M.mX t)
  have hpb : ∀ ω, |π t (M.X t ω)| ≤ Cπ := fun ω => hπb t _ (hcube t ω)
  have hib : ∀ (b : Prop) [Decidable b], |(if b then (1 : ℝ) else 0)| ≤ 1 := fun b _ => by
    split_ifs <;> norm_num
  set F : Ω → ℝ := fun ω => ip ω * (iD ω - π t (M.X t ω))
  have hFm : Measurable F := hipm.mul (hiDm.sub hpx)
  have hFi : Integrable F M.P := Integrable.of_bound hFm.aestronglyMeasurable (1 + Cπ)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hib _)).trans ?_
      exact (abs_sub _ _).trans (add_le_add (hib _) (hpb ω)))
  have h0 : ∀ S : Set (Fin (d t) → ℝ), MeasurableSet S → ∫ ω in M.X t ⁻¹' S, F ω ∂M.P = 0 := by
    intro S hS
    have hprop := hA.propensity t S hS
    have hS' : MeasurableSet {ω | M.Iprev t ω ∧ M.X t ω ∈ S} := hIp.inter ((M.mX t) hS)
    have e1 : ∫ ω in M.X t ⁻¹' S, ip ω * iD ω ∂M.P =
        M.P.real {ω | M.Iprev t ω ∧ M.X t ω ∈ S ∧ M.D t ω = true} := by
      have : (fun ω => ip ω * iD ω) =
          ({ω | M.Iprev t ω} ∩ {ω | M.D t ω = true}).indicator (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases h1 : M.Iprev t ω <;> by_cases h2 : M.D t ω = true <;> simp [ip, iD, h1, h2]
      rw [this, setIntegral_indicator (hIp.inter hD), setIntegral_const, smul_eq_mul, mul_one]
      congr 1; ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
    have e2 : ∫ ω in M.X t ⁻¹' S, ip ω * π t (M.X t ω) ∂M.P =
        ∫ ω in {ω | M.Iprev t ω ∧ M.X t ω ∈ S}, π t (M.X t ω) ∂M.P := by
      have : (fun ω => ip ω * π t (M.X t ω)) = {ω | M.Iprev t ω}.indicator fun ω => π t (M.X t ω) := by
        funext ω; by_cases h1 : M.Iprev t ω <;> simp [ip, h1]
      have hset : M.X t ⁻¹' S ∩ {ω | M.Iprev t ω} = {ω | M.Iprev t ω ∧ M.X t ω ∈ S} := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
      rw [this, setIntegral_indicator hIp, hset]
    have hint1 : Integrable (fun ω => ip ω * iD ω) M.P :=
      Integrable.of_bound (hipm.mul hiDm).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hib _)).trans (hib _))
    have hint2 : Integrable (fun ω => ip ω * π t (M.X t ω)) M.P :=
      Integrable.of_bound (hipm.mul hpx).aestronglyMeasurable Cπ (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hib _)).trans (hpb ω))
    have e3 : (fun ω => F ω) = fun ω => ip ω * iD ω - ip ω * π t (M.X t ω) := by
      funext ω; simp only [F]; ring
    rw [e3, integral_sub hint1.integrableOn hint2.integrableOn, e1, e2, hprop, sub_self]
  have hz := integral_mul_eq_zero_of_setIntegral (M.mX t) hFi h0 hf
    (c := B) (fun x => by rw [abs_of_nonneg (hf0 x)]; exact hfB x)
  have hfX : Measurable fun ω => f (M.X t ω) := hf.comp (M.mX t)
  have hfb' : ∀ ω, |f (M.X t ω)| ≤ B := fun ω => by rw [abs_of_nonneg (hf0 _)]; exact hfB _
  have hi3 : Integrable (fun ω => f (M.X t ω) * (ip ω * iD ω)) M.P :=
    Integrable.of_bound (hfX.mul (hipm.mul hiDm)).aestronglyMeasurable B (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have := mul_le_of_le_one_left (abs_nonneg (iD ω)) (hib (M.Iprev t ω))
      exact (mul_le_of_le_one_right (abs_nonneg _) (this.trans (hib _))).trans (hfb' ω))
  have hi4 : Integrable (fun ω => f (M.X t ω) * (ip ω * π t (M.X t ω))) M.P :=
    Integrable.of_bound (hfX.mul (hipm.mul hpx)).aestronglyMeasurable (B * Cπ)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (hfb' ω) ((mul_le_of_le_one_left (abs_nonneg _) (hib _)).trans (hpb ω))
          (by positivity) ((abs_nonneg _).trans (hfb' ω)))
  have e4 : (fun ω => f (M.X t ω) * F ω) = fun ω =>
      f (M.X t ω) * (ip ω * iD ω) - f (M.X t ω) * (ip ω * π t (M.X t ω)) := by
    funext ω; simp only [F]; ring
  rw [e4, integral_sub hi3 hi4, sub_eq_zero] at hz
  have eI : ∀ ω, (if M.I t ω then (1 : ℝ) else 0) * f (M.X t ω) = f (M.X t ω) * (ip ω * iD ω) :=
    fun ω => by
      simp only [ip, iD]
      by_cases h1 : M.Iprev t ω <;> by_cases h2 : M.D t ω = true <;>
        simp [h1, h2, I_iff M t ω, mul_comm]
  have hip0 : ∀ ω, 0 ≤ ip ω := fun ω => by by_cases h1 : M.Iprev t ω <;> simp [ip, h1]
  have hstep : ∀ ω, c * (ip ω * f (M.X t ω)) ≤ f (M.X t ω) * (ip ω * π t (M.X t ω)) := fun ω => by
    have hp := hpos t _ (hcube t ω)
    have hf0' := hf0 (M.X t ω)
    by_cases h1 : M.Iprev t ω
    · simp only [ip, h1, ↓reduceIte, one_mul]; nlinarith
    · simp [ip, h1]
  simp_rw [eI]
  rw [hz, ← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_nonneg hc.le
    (mul_nonneg (hip0 ω) (hf0 _))) hi4 (Eventually.of_forall hstep)

/-- **The backward recursion**: `a_{K-1} ≤ S`, `a_t ≤ S + μa_{t+1}` ⟹ `a_t ≤ (1+μ)^{k-t}S`. -/
theorem stab_rec (a : Fin (k + 1) → ℝ) {S μ : ℝ} (hS : 0 ≤ S) (hμ : 0 ≤ μ)
    (hlast : a (Fin.last k) ≤ S)
    (hstep : ∀ (t : Fin (k + 1)) (ht : t.val + 1 < k + 1), a t ≤ S + μ * a ⟨t.val + 1, ht⟩) :
    ∀ t : Fin (k + 1), a t ≤ (1 + μ) ^ (k - t.val) * S := by
  suffices h : ∀ m : ℕ, ∀ t : Fin (k + 1), k - t.val = m → a t ≤ (1 + μ) ^ m * S from
    fun t => h _ t rfl
  intro m
  induction m with
  | zero =>
    intro t ht
    have : t = Fin.last k := Fin.ext (by have := t.isLt; simp [Fin.last]; omega)
    subst this; simpa using hlast
  | succ m ih =>
    intro t ht
    have hlt : t.val + 1 < k + 1 := by omega
    have h1 := ih ⟨t.val + 1, hlt⟩ (by simp; omega)
    have hp : 1 ≤ (1 + μ) ^ m := one_le_pow₀ (by linarith)
    calc a t ≤ S + μ * a ⟨t.val + 1, hlt⟩ := hstep t hlt
      _ ≤ S + μ * ((1 + μ) ^ m * S) := by gcongr
      _ ≤ (1 + μ) ^ m * S + μ * ((1 + μ) ^ m * S) := by nlinarith
      _ = (1 + μ) ^ (m + 1) * S := by ring

theorem I_iff_Iprev_succ (t : Fin (k + 1)) (ht : t.val + 1 < k + 1) (ω : Ω) :
    M.I t ω ↔ M.Iprev ⟨t.val + 1, ht⟩ ω := by
  constructor
  · intro h j hj; exact h j (by rw [Fin.lt_def] at hj; rw [Fin.le_def]; simp at hj; omega)
  · intro h j hj; exact h j (by rw [Fin.le_def] at hj; rw [Fin.lt_def]; simp; omega)

open Classical in
-- ---- \ref{lem:bellman-telescoping}(4) at visits: `‖h_t‖_{m_t} ≲ ‖\mathcal Bh‖_m` ----
/-- **Stability**: `\E[I_t h_t(X_t)²] ≤ (1 + 2/c)^{k-t}·2∑_s\E[I_s(\mathcal Bh)_s(X_s)²]`, for any `\mathcal Bh`
with the Jensen step and the last-slot identity of `exists_BV`. Each step uses
`h_t = (\mathcal Bh)_t + \mathcal T_th_{t+1}`, Jensen for `\mathcal T_t`, and `\E[I_t f(X_{t+1})] ≤ c⁻¹\E[I_{t+1}f(X_{t+1})]`. -/
theorem stability_of {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ}
    (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x) (h Bh : GammaV s d)
    (hjen : ∀ (t : Fin (k + 1)) (ht : t.val + 1 < k + 1),
        ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2 ∂M.P ≤
          ∫ ω, (if M.I t ω then (1 : ℝ) else 0) *
            iota s h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) ^ 2 ∂M.P)
    (hlast : ∀ t : Fin (k + 1), ¬ t.val + 1 < k + 1 → ∀ x, iota s Bh t x = iota s h t x) :
    ∀ t : Fin (k + 1),
      ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * iota s h t (M.X t ω) ^ 2 ∂M.P ≤
        (1 + 2 / c) ^ (k - t.val) *
          (2 * ∑ u, ∫ ω, (if M.I u ω then (1 : ℝ) else 0) * iota s Bh u (M.X u ω) ^ 2 ∂M.P) := by
  have hIm : ∀ u : Fin (k + 1), Measurable fun ω => if M.I u ω then (1 : ℝ) else 0 := fun u =>
    Measurable.ite (M.measurableSet_I u) measurable_const measurable_const
  have hI0 : ∀ u ω, 0 ≤ (if M.I u ω then (1 : ℝ) else 0) := fun u ω => by split_ifs <;> norm_num
  have hIb : ∀ u ω, |(if M.I u ω then (1 : ℝ) else 0)| ≤ 1 := fun u ω => by split_ifs <;> norm_num
  have hint : ∀ (u : Fin (k + 1)) (g : GammaV s d) (v : Fin (k + 1)),
      Integrable (fun ω => (if M.I u ω then (1 : ℝ) else 0) * iota s g v (M.X v ω) ^ 2) M.P :=
    fun u g v => Integrable.of_bound ((hIm u).mul
      (((continuous_evalH s _).measurable.comp (M.mX v)).pow_const 2)).aestronglyMeasurable
      ((kapStar s d * ‖g‖) ^ 2) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hI0 u ω), abs_of_nonneg (sq_nonneg _)]
        refine (mul_le_of_le_one_left (sq_nonneg _) (by split_ifs <;> norm_num)).trans ?_
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_iota_le_global s g v _) 2)
  set a : Fin (k + 1) → ℝ := fun t =>
    ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * iota s h t (M.X t ω) ^ 2 ∂M.P
  set b : Fin (k + 1) → ℝ := fun t =>
    ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * iota s Bh t (M.X t ω) ^ 2 ∂M.P
  have hb0 : ∀ t, 0 ≤ b t := fun t => integral_nonneg fun ω => mul_nonneg (hI0 t ω) (sq_nonneg _)
  set S := 2 * ∑ u, b u
  have hS : 0 ≤ S := by have := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => hb0 u; positivity
  have hbS : ∀ t, 2 * b t ≤ S := fun t =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun u _ => hb0 u) (Finset.mem_univ t)) zero_le_two
  refine stab_rec a hS (by positivity) ?_ ?_
  · -- the last slot: `(\mathcal Bh)_{K-1} = h_{K-1}`
    have hnl : ¬ (Fin.last k).val + 1 < k + 1 := by simp
    have : a (Fin.last k) = b (Fin.last k) := by
      simp only [a, b]; congr 1; funext ω; rw [hlast _ hnl]
    rw [this]; linarith [hbS (Fin.last k), hb0 (Fin.last k)]
  · intro t ht
    set t' : Fin (k + 1) := ⟨t.val + 1, ht⟩
    -- `a_t ≤ 2b_t + 2∫I_t(h_t − (\mathcal Bh)_t)²`
    have hjm : Integrable (fun ω => (if M.I t ω then (1 : ℝ) else 0) *
        (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2) M.P := by
      have := (hint t h t).add (hint t Bh t)
      refine Integrable.mono' (this.const_mul 2) ((hIm t).mul
        ((((continuous_evalH s _).measurable.comp (M.mX t)).sub
          ((continuous_evalH s _).measurable.comp (M.mX t))).pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hI0 t ω) (sq_nonneg _))]
      have hxy : (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2 ≤
          2 * (iota s h t (M.X t ω) ^ 2 + iota s Bh t (M.X t ω) ^ 2) := by
        nlinarith [sq_nonneg (iota s h t (M.X t ω) + iota s Bh t (M.X t ω))]
      have := mul_le_mul_of_nonneg_left hxy (hI0 t ω)
      show _ ≤ 2 * ((if M.I t ω then (1 : ℝ) else 0) * iota s h t (M.X t ω) ^ 2 +
        (if M.I t ω then (1 : ℝ) else 0) * iota s Bh t (M.X t ω) ^ 2)
      linarith
    have h1 : a t ≤ 2 * b t + 2 * ∫ ω, (if M.I t ω then (1 : ℝ) else 0) *
        (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2 ∂M.P := by
      simp only [a, b]
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint t Bh t).const_mul 2)
        (hjm.const_mul 2)]
      refine integral_mono (hint t h t) (((hint t Bh t).const_mul 2).add (hjm.const_mul 2))
        fun ω => ?_
      have hxy : iota s h t (M.X t ω) ^ 2 ≤ 2 * iota s Bh t (M.X t ω) ^ 2 +
          2 * (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2 := by
        nlinarith [sq_nonneg (iota s h t (M.X t ω) - 2 * iota s Bh t (M.X t ω))]
      have := mul_le_mul_of_nonneg_left hxy (hI0 t ω)
      show _ ≤ 2 * ((if M.I t ω then (1 : ℝ) else 0) * iota s Bh t (M.X t ω) ^ 2) +
        2 * ((if M.I t ω then (1 : ℝ) else 0) * (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2)
      linarith
    -- Jensen, then the propensity bound
    have h2 := hjen t ht
    have hf : Measurable fun x => iota s h t' x ^ 2 := ((continuous_evalH s _).measurable).pow_const 2
    have h3 := propensity_lower M hA hπm hπb hc hpos t' hf (fun x => sq_nonneg _)
      (B := (kapStar s d * ‖h‖) ^ 2) (fun x => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_iota_le_global s h t' x) 2)
    have e : ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * iota s h t' (M.X t' ω) ^ 2 ∂M.P =
        ∫ ω, (if M.Iprev t' ω then (1 : ℝ) else 0) * iota s h t' (M.X t' ω) ^ 2 ∂M.P := by
      congr 1; funext ω
      by_cases hI : M.I t ω
      · have h' : M.Iprev t' ω := (I_iff_Iprev_succ M t ht ω).mp hI
        simp only [hI, h', ↓reduceIte]
      · have hI' : ¬ M.Iprev t' ω := fun h' => hI ((I_iff_Iprev_succ M t ht ω).mpr h')
        simp only [hI, hI', ↓reduceIte]
    rw [e] at h2
    have h4 : c * ∫ ω, (if M.I t ω then (1 : ℝ) else 0) *
        (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2 ∂M.P ≤ a t' := by
      calc _ ≤ c * ∫ ω, (if M.Iprev t' ω then (1 : ℝ) else 0) * iota s h t' (M.X t' ω) ^ 2 ∂M.P :=
            mul_le_mul_of_nonneg_left h2 hc.le
        _ ≤ a t' := h3
    have h5 : 2 * ∫ ω, (if M.I t ω then (1 : ℝ) else 0) *
        (iota s h t (M.X t ω) - iota s Bh t (M.X t ω)) ^ 2 ∂M.P ≤ 2 / c * a t' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    linarith [hbS t]

open Classical in
/-- **Stability**, with `\mathcal Bh` from `exists_BV` (tower identity included). -/
theorem stability_V {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion} (hA : VisitAssumptions M hd π)
    (hC : VisitConditions s M hd π χ) (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ}
    (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ h : GammaV s d, ∃ Bh : GammaV s d,
      ‖Bh‖ ≤ (1 + (k + 1) * Cs) * ‖h‖ ∧
      (∀ δ, ⟪δ, (DpV s hd M hA).L h⟫_ℝ =
        ((k : ℝ) + 1) * ∫ z, (KV s).ev δ z * (KV s).ev Bh z ∂(mV M.obsLaw)) ∧
      ∀ t : Fin (k + 1),
        ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * iota s h t (M.X t ω) ^ 2 ∂M.P ≤
          (1 + 2 / c) ^ (k - t.val) *
            (2 * ∑ u, ∫ ω, (if M.I u ω then (1 : ℝ) else 0) * iota s Bh u (M.X u ω) ^ 2 ∂M.P) := by
  obtain ⟨Cs, hCs, hBV⟩ := exists_BV M s hA hC
  refine ⟨Cs, hCs, fun h => ?_⟩
  obtain ⟨Bh, hBn, htow, hjen, hlast⟩ := hBV h
  exact ⟨Bh, hBn, inner_L_eq_of_tower M s hA h Bh htow,
    stability_of M s hA hπm hπb hc hpos h Bh hjen hlast⟩

open Classical in
/-- **Slot sums are `m`-norms**: `∑_u\E[I_u g_u(X_u)²] = (k+1)∫(ev g)² dm`. -/
theorem sum_slots_eq_m {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (g : GammaV s d) :
    ∑ u, ∫ ω, (if M.I u ω then (1 : ℝ) else 0) * iota s g u (M.X u ω) ^ 2 ∂M.P =
      ((k : ℝ) + 1) * ∫ z, (KV s).ev g z ^ 2 ∂(mV M.obsLaw) := by
  have := isFiniteMeasure_mV M.obsLaw
  have hfm : Measurable fun z => (KV s).ev g z ^ 2 := ((KV s).meas g).pow_const 2
  have hfb : ∀ z, |(KV s).ev g z ^ 2| ≤ ((KV (d := d) s).κ * ‖g‖) ^ 2 := fun z => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((KV s).abs_ev_le g z) 2
  rw [integral_mV M.obsLaw hfm hfb, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hmt : Measurable fun o : Obs k d => ind (regB o u) * (KV s).ev g (stateZ u o) ^ 2 :=
    (measurable_ind_regB u).mul (hfm.comp (measurable_stateZ u))
  rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable hmt.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [VisitModel.ind_regB_obs_I]
  show _ = (if M.I u ω then (1 : ℝ) else 0) * (KV s).ev g (padState u (M.X u ω), (u : ℕ)) ^ 2
  rw [ev_KV_pad s g u (hA.states_cube u ω)]
  rfl

end VisitHilbert
end SurvivalDynamics

import VisitE3
import MixSobTrace

/-!
# E3b: `d_η` at visits, from MixSob Part 3

The core's `d_η = ∫⟪C_w⁻¹k_z, k_z⟫ dm` (`CurvWeight.dEff`) is bounded by the Lebesgue effective
dimensions of the slots:

`d_η(1) ≤ ∑_t (k+1)⁻¹ (C_t / a_t) effDim_{d_t}(η / a_t)`, with `a_t = c_t / (k+1)`,

where `c_t ≤ f_t ≤ C_t` are condition (ii)'s density bounds on `[0,1]^{d_t}`.

* `quad_le_resolvent`: `2⟪z,k⟫ − a((Σ+η')z, z) ≤ a⁻¹⟪(Σ+η')⁻¹k, k⟫` (completing the square).
* `slot_identity`: `\E[I_t G(X_t)] = ∫_{[0,1]^{d_t}} f_t G` (condition (ii)).
* `Cinv_slot_le`: `⟪C⁻¹ ι_t k_x, ι_t k_x⟫ ≤ a_t⁻¹ ⟪(Σ_t + η/a_t)⁻¹ k_x, k_x⟫`, with the density
  *lower* bound inside `C`.
* `dEff_one_le`: integrate with the density *upper* bound, then `integral_resolvent_le`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)] (D : ℕ)

theorem inner_shift_self {η' : ℝ} (hη' : 0 < η') (z : Hmix s D) :
    ⟪shiftEquiv s D hη' z, z⟫_ℝ = covForm s D z z + η' * ‖z‖ ^ 2 := by
  rw [shiftEquiv_apply, inner_add_left, inner_Sig, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

theorem shift_symm' {η' : ℝ} (hη' : 0 < η') (x y : Hmix s D) :
    ⟪shiftEquiv s D hη' x, y⟫_ℝ = ⟪x, shiftEquiv s D hη' y⟫_ℝ := by
  rw [shiftEquiv_apply, shiftEquiv_apply, inner_add_left, inner_add_right, Sig_symm,
    real_inner_smul_left, real_inner_smul_right]

theorem inner_Bop_nonneg {η' : ℝ} (hη' : 0 < η') (k : Hmix s D) :
    0 ≤ ⟪Bop s D hη' k, k⟫_ℝ := by
  obtain ⟨y, rfl⟩ := (shiftEquiv s D hη').surjective k
  show 0 ≤ ⟪(shiftEquiv s D hη').symm (shiftEquiv s D hη' y), _⟫_ℝ
  rw [ContinuousLinearEquiv.symm_apply_apply, real_inner_comm, inner_shift_self]
  have := covForm_self_nonneg s D y
  positivity

/-- **Completing the square**: `2⟪z,k⟫ − a((Σ+η')z,z) ≤ a⁻¹⟪(Σ+η')⁻¹k,k⟫`. -/
theorem quad_le_resolvent {η' : ℝ} (hη' : 0 < η') {a : ℝ} (ha : 0 < a) (z k : Hmix s D) :
    2 * ⟪z, k⟫_ℝ - a * (covForm s D z z + η' * ‖z‖ ^ 2) ≤ a⁻¹ * ⟪Bop s D hη' k, k⟫_ℝ := by
  obtain ⟨y, rfl⟩ := (shiftEquiv s D hη').surjective k
  have hB : Bop s D hη' (shiftEquiv s D hη' y) = y := (shiftEquiv s D hη').symm_apply_apply y
  rw [hB, ← inner_shift_self s D hη' z]
  have h0 : 0 ≤ ⟪shiftEquiv s D hη' (z - a⁻¹ • y), z - a⁻¹ • y⟫_ℝ := by
    rw [inner_shift_self]; have := covForm_self_nonneg s D (z - a⁻¹ • y); positivity
  have h1 : ⟪shiftEquiv s D hη' y, z⟫_ℝ = ⟪z, shiftEquiv s D hη' y⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪shiftEquiv s D hη' z, y⟫_ℝ = ⟪z, shiftEquiv s D hη' y⟫_ℝ := shift_symm' s D hη' z y
  have h2 : ⟪shiftEquiv s D hη' y, y⟫_ℝ = ⟪y, shiftEquiv s D hη' y⟫_ℝ := real_inner_comm _ _
  have hexp : ⟪shiftEquiv s D hη' (z - a⁻¹ • y), z - a⁻¹ • y⟫_ℝ =
      ⟪shiftEquiv s D hη' z, z⟫_ℝ - 2 * a⁻¹ * ⟪z, shiftEquiv s D hη' y⟫_ℝ +
        a⁻¹ * a⁻¹ * ⟪y, shiftEquiv s D hη' y⟫_ℝ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [h1, h3, h2]; ring
  rw [hexp] at h0
  have e : a * (⟪shiftEquiv s D hη' z, z⟫_ℝ - 2 * a⁻¹ * ⟪z, shiftEquiv s D hη' y⟫_ℝ +
        a⁻¹ * a⁻¹ * ⟪y, shiftEquiv s D hη' y⟫_ℝ) =
      a * ⟪shiftEquiv s D hη' z, z⟫_ℝ - 2 * ⟪z, shiftEquiv s D hη' y⟫_ℝ +
        a⁻¹ * ⟪y, shiftEquiv s D hη' y⟫_ℝ := by
    field_simp
  have := mul_nonneg ha.le h0
  rw [e] at this
  linarith

end MixSob

namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)]

/-- **Part 3 with the logarithm absorbed**: for every `q > 1/(2s)`,
`effDim_D(η) ≤ K η^{-q}` on `(0, 1/2]`. For `D ≥ 1` this is `effDim_bound`
(`C_{D,s} η^{-1/(2s)}(1 + \log(1/η))^{D-1}`) with `\log x ≤ x^δ/δ`. For `D = 0`, `effDim ≤ 4`. -/
theorem effDim_rpow (D : ℕ) {q : ℝ} (hq : 1 / (2 * s) < q) :
    ∃ K > 0, ∀ (η : ℝ) (hη : 0 < η), η ≤ 1 / 2 → (effDim s D hη).toReal ≤ K * η ^ (-q) := by
  have hs0 : 0 < s := by linarith [hs.out]
  have hp0 : 0 < 1 / (2 * s) := by positivity
  have hq0 : 0 < q := hp0.trans hq
  have hone : ∀ {η : ℝ}, 0 < η → η ≤ 1 / 2 → 1 ≤ η ^ (-q) := fun hη hη2 =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη (by linarith) (by linarith)
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine ⟨4, by norm_num, fun η hη hη2 => ?_⟩
    have h1 := effDim_le_Hsum s 0 hη
    rw [Hsum_zero] at h1
    have h2 : (effDim s 0 hη).toReal ≤ 2 ^ (0 + 2) * min 1 ((η ^ (-(1 / (2 * s)))) ^ (2 * s)) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have h3 : (2 : ℝ) ^ (0 + 2) * min 1 ((η ^ (-(1 / (2 * s)))) ^ (2 * s)) ≤ 4 := by
      norm_num
    nlinarith [hone hη hη2]
  · obtain ⟨C, hC, hb⟩ := effDim_bound s D hD
    set m := D - 1
    set δ := (q - 1 / (2 * s)) / ((m : ℝ) + 1)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    refine ⟨C * (1 + 1 / δ) ^ m, by positivity, fun η hη hη2 => ?_⟩
    have hb' : (effDim s D hη).toReal ≤ C * η ^ (-(1 / (2 * s))) * (1 + Real.log (1 / η)) ^ m :=
      ENNReal.toReal_le_of_le_ofReal (by
        have : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
        positivity) (hb η hη hη2)
    have hx1 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    have hinv : (1 / η) ^ δ = η ^ (-δ) := by
      rw [one_div, Real.inv_rpow hη.le, Real.rpow_neg hη.le]
    have hlog : 1 + Real.log (1 / η) ≤ (1 + 1 / δ) * η ^ (-δ) := by
      have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 1 / η) hδ
      have h2 : 1 ≤ (1 / η) ^ δ := Real.one_le_rpow hx1 hδ.le
      rw [hinv] at h1 h2
      have : η ^ (-δ) / δ = 1 / δ * η ^ (-δ) := by ring
      nlinarith
    have hlog0 : 0 ≤ 1 + Real.log (1 / η) := by
      have := Real.log_nonneg hx1; linarith
    have hpow : (1 + Real.log (1 / η)) ^ m ≤ (1 + 1 / δ) ^ m * η ^ (-(δ * m)) := by
      calc (1 + Real.log (1 / η)) ^ m ≤ ((1 + 1 / δ) * η ^ (-δ)) ^ m :=
            pow_le_pow_left₀ hlog0 hlog m
        _ = (1 + 1 / δ) ^ m * η ^ (-(δ * m)) := by
            rw [mul_pow, ← Real.rpow_natCast (η ^ (-δ)), ← Real.rpow_mul hη.le]; ring_nf
    have hexp : η ^ (-(1 / (2 * s))) * η ^ (-(δ * m)) ≤ η ^ (-q) := by
      rw [← Real.rpow_add hη]
      refine Real.rpow_le_rpow_of_exponent_ge hη (by linarith) ?_
      have : δ * m ≤ q - 1 / (2 * s) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hδ, (by positivity : (0:ℝ) ≤ m)]
      linarith
    calc (effDim s D hη).toReal ≤ C * η ^ (-(1 / (2 * s))) * (1 + Real.log (1 / η)) ^ m := hb'
      _ ≤ C * η ^ (-(1 / (2 * s))) * ((1 + 1 / δ) ^ m * η ^ (-(δ * m))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C * (1 + 1 / δ) ^ m * (η ^ (-(1 / (2 * s))) * η ^ (-(δ * m))) := by ring
      _ ≤ C * (1 + 1 / δ) ^ m * η ^ (-q) := mul_le_mul_of_nonneg_left hexp (by positivity)

end MixSob

namespace VisitHilbert

open MixSob Classical

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)

/-- **Condition (ii) as an integral identity**: `\E[I_t G(X_t)] = ∫_{[0,1]^{d_t}} f_t G`. -/
theorem slot_density_identity {s : ℝ} {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion}
    (hC : VisitConditions s M hd π χ) (t : Fin (k + 1)) :
    ∃ f : (Fin (d t) → ℝ) → ℝ, Measurable f ∧ ∃ c C : ℝ, 0 < c ∧
      (∀ x ∈ cube (d t), c ≤ f x ∧ f x ≤ C) ∧
      ∀ G : (Fin (d t) → ℝ) → ℝ, Measurable G →
        ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * G (M.X t ω) ∂M.P =
          ∫ x in cube (d t), f x * G x := by
  obtain ⟨f, hfm, c, C, hc, hcube, hP⟩ := hC.ii_density t
  refine ⟨f, hfm, c, C, hc, hcube, fun G hG => ?_⟩
  have hμ : (M.P.restrict {ω | M.I t ω}).map (M.X t) =
      (volume.restrict (cube (d t))).withDensity (fun x => ENNReal.ofReal (f x)) := by
    ext B hB
    rw [Measure.map_apply (M.mX t) hB, Measure.restrict_apply ((M.mX t) hB), withDensity_apply _ hB,
      Measure.restrict_restrict hB, ← hP B hB]
    congr 1; ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]; exact and_comm
  have e1 : ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * G (M.X t ω) ∂M.P =
      ∫ ω in {ω | M.I t ω}, G (M.X t ω) ∂M.P := by
    rw [← integral_indicator (M.measurableSet_I t)]
    congr 1; funext ω
    rw [indicator_apply]
    by_cases h : M.I t ω <;> simp [h]
  rw [e1, ← integral_map (M.mX t).aemeasurable hG.aestronglyMeasurable, hμ,
    integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_cube (d t)) fun x hx => ?_
  rw [ENNReal.toReal_ofReal (hc.le.trans (hcube x hx).1), smul_eq_mul]

/-- **Density sandwich** on the cube for a continuous `G ≥ 0`. -/
theorem cube_int_bounds {D : ℕ} {f G : (Fin D → ℝ) → ℝ} (hfm : Measurable f) {c C : ℝ}
    (hcube : ∀ x ∈ cube D, c ≤ f x ∧ f x ≤ C) (hG : Continuous G) (hG0 : ∀ x ∈ cube D, 0 ≤ G x) :
    c * ∫ x in cube D, G x ≤ ∫ x in cube D, f x * G x ∧
      ∫ x in cube D, f x * G x ≤ C * ∫ x in cube D, G x := by
  have hfin : volume (cube D) ≠ ⊤ := (isCompact_cube D).measure_lt_top.ne
  obtain ⟨B, hB⟩ := (isCompact_cube D).exists_bound_of_continuousOn hG.continuousOn
  have hGi : IntegrableOn G (cube D) := hG.continuousOn.integrableOn_compact (isCompact_cube D)
  have hfGi : IntegrableOn (fun x => f x * G x) (cube D) :=
    Measure.integrableOn_of_bounded (M := (|c| + |C|) * B) hfin
      (hfm.mul hG.measurable).aestronglyMeasurable ((ae_restrict_iff' (measurableSet_cube D)).mpr
        (Eventually.of_forall fun x hx => by
          rw [norm_mul]
          have h1 : ‖f x‖ ≤ |c| + |C| := by
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [(hcube x hx).1, (hcube x hx).2, abs_nonneg c, abs_nonneg C,
              neg_abs_le c, le_abs_self C]
          exact mul_le_mul h1 (hB x hx) (norm_nonneg _) (by positivity)))
  constructor
  · rw [← integral_const_mul]
    exact setIntegral_mono_on (hGi.const_mul c) hfGi (measurableSet_cube D) fun x hx =>
      mul_le_mul_of_nonneg_right (hcube x hx).1 (hG0 x hx)
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hfGi (hGi.const_mul C) (measurableSet_cube D) fun x hx =>
      mul_le_mul_of_nonneg_right (hcube x hx).2 (hG0 x hx)

variable (s : ℝ) [Fact (1 / 2 < s)]

/-- The unweighted curvature weight `w ≡ 1`, `c = η` (the printed `d_η`). -/
def oneW {η : ℝ} (hη : 0 < η) : CurvWeight (ZV d) where
  w _ := 1
  W := 1
  c := η
  meas := measurable_const
  nonneg _ := zero_le_one
  le _ := le_rfl
  c_pos := hη

/-- **The slot lower bound**: `∫(ev X)² dm ≥ (c_t/(k+1)) ∫_{[0,1]^{d_t}} X_t²`. -/
theorem L2m_ge_slot {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (t : Fin (k + 1)) {f : (Fin (d t) → ℝ) → ℝ} (hfm : Measurable f) {c C : ℝ}
    (hcube : ∀ x ∈ cube (d t), c ≤ f x ∧ f x ≤ C)
    (hid : ∀ G : (Fin (d t) → ℝ) → ℝ, Measurable G →
      ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * G (M.X t ω) ∂M.P = ∫ x in cube (d t), f x * G x)
    (X : GammaV s d) :
    ((k : ℝ) + 1)⁻¹ * (c * covForm s (d t) (X.ofLp t) (X.ofLp t)) ≤
      ∫ z, (KV s).ev X z * (KV s).ev X z ∂(mV M.obsLaw) := by
  have := isFiniteMeasure_mV M.obsLaw
  have hfm' : Measurable fun z => (KV s).ev X z * (KV s).ev X z := ((KV s).meas X).mul ((KV s).meas X)
  have hfb : ∀ z, |(KV s).ev X z * (KV s).ev X z| ≤ ((KV (d := d) s).κ * ‖X‖) ^ 2 := fun z => by
    rw [abs_mul, sq]
    exact mul_le_mul ((KV s).abs_ev_le X z) ((KV s).abs_ev_le X z) (abs_nonneg _)
      (by have := (KV (d := d) s).kappa_pos; positivity)
  rw [integral_mV M.obsLaw hfm' hfb]
  have hterm : ∀ t', 0 ≤ ∫ o, ind (regB o t') * ((KV s).ev X (stateZ t' o) * (KV s).ev X (stateZ t' o))
      ∂M.obsLaw := fun t' => integral_nonneg fun o => mul_nonneg (ind_nonneg _) (mul_self_nonneg _)
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Finset.single_le_sum (fun t' _ => hterm t')
    (Finset.mem_univ t))) (by positivity)
  have hmt : Measurable fun o : Obs k d =>
      ind (regB o t) * ((KV s).ev X (stateZ t o) * (KV s).ev X (stateZ t o)) :=
    (measurable_ind_regB t).mul (hfm'.comp (measurable_stateZ t))
  rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable hmt.aestronglyMeasurable]
  have e : ∀ ω, ind (regB (M.obs ω) t) *
      ((KV s).ev X (stateZ t (M.obs ω)) * (KV s).ev X (stateZ t (M.obs ω))) =
      (if M.I t ω then (1 : ℝ) else 0) *
        (evalH s (X.ofLp t) (M.X t ω) * evalH s (X.ofLp t) (M.X t ω)) := fun ω => by
    rw [VisitModel.ind_regB_obs_I]
    show _ * ((KV s).ev X (padState t (M.X t ω), (t : ℕ)) *
      (KV s).ev X (padState t (M.X t ω), (t : ℕ))) = _
    rw [ev_KV_pad s X t (hA.states_cube t ω)]
  simp only [e]
  have hGc : Continuous fun y => evalH s (X.ofLp t) y * evalH s (X.ofLp t) y :=
    (continuous_evalH s _).mul (continuous_evalH s _)
  rw [hid _ hGc.measurable]
  exact (cube_int_bounds hfm hcube hGc fun y _ => mul_self_nonneg _).1

/-- **The pointwise inverse bound** at a slot feature, for any `0 < a ≤ c_t/(k+1)`. -/
theorem Cinv_slot_le {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (t : Fin (k + 1)) {f : (Fin (d t) → ℝ) → ℝ} (hfm : Measurable f) {c C : ℝ}
    (hcube : ∀ x ∈ cube (d t), c ≤ f x ∧ f x ≤ C)
    (hid : ∀ G : (Fin (d t) → ℝ) → ℝ, Measurable G →
      ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * G (M.X t ω) ∂M.P = ∫ x in cube (d t), f x * G x)
    {a : ℝ} (ha : 0 < a) (hac : a ≤ c / ((k : ℝ) + 1))
    {η : ℝ} (hη : 0 < η) {x : Fin (d t) → ℝ} (hx : x ∈ cube (d t)) :
    ⟪((oneW hη).Cw (KV s) (mV M.obsLaw)).symm ((KV s).k (padState t x, (t : ℕ))),
        (KV s).k (padState t x, (t : ℕ))⟫_ℝ ≤
      a⁻¹ * ⟪MixSob.Bop s (d t) (div_pos hη ha) (kH s x), kH s x⟫_ℝ := by
  have := isFiniteMeasure_mV M.obsLaw
  have hCX : (oneW hη).Cw (KV s) (mV M.obsLaw)
      (((oneW hη).Cw (KV s) (mV M.obsLaw)).symm ((KV s).k (padState t x, (t : ℕ)))) =
      (KV s).k (padState t x, (t : ℕ)) := ContinuousLinearEquiv.apply_symm_apply _ _
  generalize ((oneW hη).Cw (KV s) (mV M.obsLaw)).symm ((KV s).k (padState t x, (t : ℕ))) = X at hCX ⊢
  have hform : ⟪X, (KV s).k (padState t x, (t : ℕ))⟫_ℝ =
      ∫ z, (KV s).ev X z * (KV s).ev X z ∂(mV M.obsLaw) + η * ‖X‖ ^ 2 := by
    rw [← hCX, real_inner_comm, CurvWeight.Cw_inner]
    simp only [CurvWeight.form, oneW, one_mul, real_inner_self_eq_norm_sq]
  have hev : ⟪X, (KV s).k (padState t x, (t : ℕ))⟫_ℝ = ⟪X.ofLp t, kH s x⟫_ℝ := by
    rw [inner_kH s hx]; exact ev_KV_pad s X t hx
  have hlow := L2m_ge_slot M s hA t hfm hcube hid X
  have hcov0 := covForm_self_nonneg s (d t) (X.ofLp t)
  have hlow' : a * covForm s (d t) (X.ofLp t) (X.ofLp t) ≤
      ∫ z, (KV s).ev X z * (KV s).ev X z ∂(mV M.obsLaw) := by
    refine le_trans ?_ hlow
    calc a * covForm s (d t) (X.ofLp t) (X.ofLp t)
        ≤ c / ((k : ℝ) + 1) * covForm s (d t) (X.ofLp t) (X.ofLp t) :=
          mul_le_mul_of_nonneg_right hac hcov0
      _ = _ := by ring
  have hnorm : ‖X.ofLp t‖ ^ 2 ≤ ‖X‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le X t) 2
  have hq := quad_le_resolvent s (d t) (div_pos hη ha) ha (X.ofLp t) (kH s x)
  have hae : a * (η / a) = η := by field_simp
  have h1 : a * (covForm s (d t) (X.ofLp t) (X.ofLp t) + η / a * ‖X.ofLp t‖ ^ 2) =
      a * covForm s (d t) (X.ofLp t) (X.ofLp t) + η * ‖X.ofLp t‖ ^ 2 := by
    rw [mul_add, ← mul_assoc, hae]
  have hηn : η * ‖X.ofLp t‖ ^ 2 ≤ η * ‖X‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm hη.le
  rw [h1] at hq
  have : ⟪X, (KV s).k (padState t x, (t : ℕ))⟫_ℝ ≤ 2 * ⟪X.ofLp t, kH s x⟫_ℝ -
      (a * covForm s (d t) (X.ofLp t) (X.ofLp t) + η * ‖X.ofLp t‖ ^ 2) := by
    rw [← hev]; linarith
  exact this.trans hq

theorem effDim_ne_top {D : ℕ} {η : ℝ} (hη : 0 < η) : effDim s D hη ≠ ⊤ :=
  ((effDim_le_Hsum s D hη).trans_lt ENNReal.ofReal_lt_top).ne

-- ---- \ref{prop:bellman-visits}: `d_η` by the slot effective dimensions ----
--> effective dimension $\operatorname{tr}\{\Sigma_{0,D}(\Sigma_{0,D} + \eta I)^{-1}\}$
/-- **`d_η` at visits is bounded by the slot effective dimensions**:
`d_η(1) ≤ (k+1)⁻¹ ∑_t C_t a_t⁻¹ effDim_{d_t}(η/a_t)` for `0 < a_t ≤ c_t/(k+1)`. -/
theorem dEff_one_le {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (f : ∀ t : Fin (k + 1), (Fin (d t) → ℝ) → ℝ) (hfm : ∀ t, Measurable (f t))
    (c C : Fin (k + 1) → ℝ) (hc : ∀ t, 0 < c t)
    (hcube : ∀ t, ∀ x ∈ cube (d t), c t ≤ f t x ∧ f t x ≤ C t)
    (hid : ∀ t, ∀ G : (Fin (d t) → ℝ) → ℝ, Measurable G →
      ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * G (M.X t ω) ∂M.P = ∫ x in cube (d t), f t x * G x)
    (a : Fin (k + 1) → ℝ) (ha : ∀ t, 0 < a t) (hac : ∀ t, a t ≤ c t / ((k : ℝ) + 1))
    {η : ℝ} (hη : 0 < η) :
    (oneW hη).dEff (KV s) (mV M.obsLaw) ≤
      ((k : ℝ) + 1)⁻¹ * ∑ t, C t * ((a t)⁻¹ * (effDim s (d t) (div_pos hη (ha t))).toReal) := by
  have := isFiniteMeasure_mV M.obsLaw
  set Cs := (((oneW hη).Cw (KV s) (mV M.obsLaw)).symm : GammaV s d →L[ℝ] GammaV s d)
  set Φ : ZV d → ℝ := fun z => ⟪Cs ((KV s).k z), (KV s).k z⟫_ℝ
  have hΦm : Measurable Φ :=
    ((Cs.continuous.inner continuous_id).comp_stronglyMeasurable
      (stronglyMeasurable_featV s)).measurable
  have hΦb : ∀ z, |Φ z| ≤ ‖Cs‖ * (KV (d := d) s).κ ^ 2 := fun z => by
    calc |Φ z| ≤ ‖Cs ((KV s).k z)‖ * ‖(KV s).k z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Cs‖ * ‖(KV s).k z‖ * ‖(KV s).k z‖ :=
          mul_le_mul_of_nonneg_right (Cs.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖Cs‖ * (KV (d := d) s).κ * (KV (d := d) s).κ := by
          have h := (KV s).bound z
          exact mul_le_mul (mul_le_mul_of_nonneg_left h (norm_nonneg _)) h (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (KV (d := d) s).kappa_pos.le)
      _ = _ := by ring
  show ∫ z, Φ z ∂(mV M.obsLaw) ≤ _
  rw [integral_mV M.obsLaw hΦm hΦb]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
  set B := MixSob.Bop s (d t) (div_pos hη (ha t))
  set G : (Fin (d t) → ℝ) → ℝ := fun x => (a t)⁻¹ * ⟪B (kH s x), kH s x⟫_ℝ
  have hGc : Continuous G := continuous_const.mul
    ((B.continuous.comp (continuous_kH s)).inner (continuous_kH s))
  have hG0 : ∀ x ∈ cube (d t), 0 ≤ G x := fun x _ =>
    mul_nonneg (inv_nonneg.mpr (ha t).le) (MixSob.inner_Bop_nonneg s (d t) _ _)
  set κt := ∑' j : Fin (d t) → ℤ, (mixWeight s j)⁻¹
  have hGb : ∀ x ∈ cube (d t), |G x| ≤ (a t)⁻¹ * (‖B‖ * κt) := fun x hx => by
    rw [abs_of_nonneg (hG0 x hx)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (ha t).le)
    have hk : ‖kH s x‖ ^ 2 = κt := by
      rw [norm_kH s hx, Real.sq_sqrt (tsum_nonneg fun j => inv_nonneg.mpr (mixWeight_pos s j).le)]
    calc ⟪B (kH s x), kH s x⟫_ℝ ≤ ‖B (kH s x)‖ * ‖kH s x‖ := real_inner_le_norm _ _
      _ ≤ ‖B‖ * ‖kH s x‖ * ‖kH s x‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ * κt := by rw [mul_assoc, ← sq, hk]
  have hmt : Measurable fun o : Obs k d => ind (regB o t) * Φ (stateZ t o) :=
    (measurable_ind_regB t).mul (hΦm.comp (measurable_stateZ t))
  rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable hmt.aestronglyMeasurable]
  have hle : ∀ ω, ind (regB (M.obs ω) t) * Φ (stateZ t (M.obs ω)) ≤
      (if M.I t ω then (1 : ℝ) else 0) * G (M.X t ω) := fun ω => by
    rw [VisitModel.ind_regB_obs_I]
    by_cases hI : M.I t ω
    · simp only [hI, ↓reduceIte, one_mul]
      exact Cinv_slot_le M s hA t (hfm t) (hcube t) (hid t) (ha t) (hac t) hη
        (hA.states_cube t ω)
    · simp [hI]
  have hint1 : Integrable (fun ω => ind (regB (M.obs ω) t) * Φ (stateZ t (M.obs ω))) M.P :=
    Integrable.of_bound (hmt.comp M.measurable_obs).aestronglyMeasurable (‖Cs‖ * (KV (d := d) s).κ ^ 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_ind_le _)).trans (hΦb _))
  have hint2 : Integrable (fun ω => (if M.I t ω then (1 : ℝ) else 0) * G (M.X t ω)) M.P := by
    refine Integrable.of_bound ?_ ((a t)⁻¹ * (‖B‖ * κt)) (Eventually.of_forall fun ω => ?_)
    · exact ((Measurable.ite (M.measurableSet_I t) measurable_const measurable_const).mul
        (hGc.measurable.comp (M.mX t))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hGb _ (hA.states_cube t ω))
      split_ifs <;> norm_num
  have hC0 : 0 ≤ C t := by
    have h0 : (fun _ => (0 : ℝ)) ∈ cube (d t) := fun _ _ => ⟨le_rfl, zero_le_one⟩
    exact (hc t).le.trans ((hcube t _ h0).1.trans (hcube t _ h0).2)
  calc ∫ ω, ind (regB (M.obs ω) t) * Φ (stateZ t (M.obs ω)) ∂M.P
      ≤ ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * G (M.X t ω) ∂M.P := integral_mono hint1 hint2 hle
    _ = ∫ x in cube (d t), f t x * G x := hid t G hGc.measurable
    _ ≤ C t * ∫ x in cube (d t), G x := (cube_int_bounds (hfm t) (hcube t) hGc hG0).2
    _ = C t * ((a t)⁻¹ * ∫ x in cube (d t), ⟪B (kH s x), kH s x⟫_ℝ) := by
        rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (MixSob.integral_resolvent_le s (d t) _ (effDim_ne_top s _)) (inv_nonneg.mpr (ha t).le)) hC0

theorem dEff_nonneg (μ : Measure (ZV d)) [IsFiniteMeasure μ] (cw : CurvWeight (ZV d)) :
    0 ≤ cw.dEff (KV s) μ := by
  unfold CurvWeight.dEff
  refine integral_nonneg fun z => ?_
  show 0 ≤ ⟪(cw.Cw (KV s) μ).symm ((KV s).k z), (KV s).k z⟫_ℝ
  generalize (KV s).k z = u
  obtain ⟨X, rfl⟩ := (cw.Cw (KV s) μ).surjective u
  rw [ContinuousLinearEquiv.symm_apply_apply, real_inner_comm, CurvWeight.Cw_inner]
  exact CurvWeight.form_nonneg (KV s) μ cw X

/-- **`d_η ≤ K η^{-q}` at visits** for every `q > 1/(2s)`, once `η ≤ η₀`. -/
theorem dEff_one_rpow {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion}
    (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ) {q : ℝ}
    (hq : 1 / (2 * s) < q) :
    ∃ K η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ η₀ →
      (oneW hη).dEff (KV s) (mV M.obsLaw) ≤ K * η ^ (-q) := by
  choose f hfm c C hc hcube hid using fun t => slot_density_identity M hC t
  choose K hK hKb using fun t : Fin (k + 1) => MixSob.effDim_rpow s (d t) hq
  set a : Fin (k + 1) → ℝ := fun t => c t / ((k : ℝ) + 1)
  have ha : ∀ t, 0 < a t := fun t => div_pos (hc t) (by positivity)
  have hC0 : ∀ t, 0 ≤ C t := fun t => by
    have h0 : (fun _ => (0 : ℝ)) ∈ cube (d t) := fun _ _ => ⟨le_rfl, zero_le_one⟩
    exact (hc t).le.trans ((hcube t _ h0).1.trans (hcube t _ h0).2)
  refine ⟨((k : ℝ) + 1)⁻¹ * ∑ t, C t * ((a t)⁻¹ * (K t * a t ^ q)),
    Finset.univ.inf' Finset.univ_nonempty fun t => a t / 2,
    by rw [Finset.lt_inf'_iff]; intro t _; have := ha t; positivity, fun η hη hη0 => ?_⟩
  refine (dEff_one_le M s hA f hfm c C hc hcube hid a ha (fun t => le_rfl) hη).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  have hηt : η / a t ≤ 1 / 2 := by
    rw [div_le_iff₀ (ha t)]
    have := (Finset.inf'_le (fun t => a t / 2) (Finset.mem_univ t)).trans' hη0
    linarith
  have hb := hKb t (η / a t) (div_pos hη (ha t)) hηt
  have hsplit : (η / a t) ^ (-q) = η ^ (-q) * a t ^ q := by
    rw [Real.div_rpow hη.le (ha t).le, Real.rpow_neg (ha t).le, div_inv_eq_mul]
  rw [hsplit] at hb
  have := ha t
  calc ((k : ℝ) + 1)⁻¹ * (C t * ((a t)⁻¹ *
        (effDim s (d t) (div_pos hη (ha t))).toReal))
      ≤ ((k : ℝ) + 1)⁻¹ * (C t * ((a t)⁻¹ * (K t * (η ^ (-q) * a t ^ q)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (ha t).le)) (hC0 t)) (by positivity)
    _ = _ := by ring

/-- **`d_η/(nη) → 0`** along `η = n^{-a}` for `a < (1 + 1/(2s))^{-1}`. -/
theorem dEff_rate {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion}
    (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ) {a : ℝ} (ha0 : 0 < a)
    (ha : a < (1 + 1 / (2 * s))⁻¹) :
    Tendsto (fun n : ℕ => (oneW (etaV_pos a n)).dEff (KV s) (mV M.obsLaw) / (etaV a n * n))
      atTop (𝓝 0) := by
  have := isFiniteMeasure_mV M.obsLaw
  have hs0 : 0 < s := by linarith [(Fact.out : 1 / 2 < s)]
  have hp0 : 0 < 1 / (2 * s) := by positivity
  have hwin : 1 / (2 * s) < 1 / a - 1 := by
    rw [lt_inv_comm₀ ha0 (by positivity)] at ha
    have : 1 / a = a⁻¹ := one_div a
    linarith
  set q := (1 / (2 * s) + (1 / a - 1)) / 2
  have hq : 1 / (2 * s) < q := by simp only [q]; linarith
  have hε : 0 < 1 - a * (1 + q) := by
    have : q < 1 / a - 1 := by simp only [q]; linarith
    have h2 : a * (1 + q) < a * (1 / a) := mul_lt_mul_of_pos_left (by linarith) ha0
    rw [mul_one_div_cancel ha0.ne'] at h2; linarith
  obtain ⟨K, η₀, hη₀, hb⟩ := dEff_one_rpow M s hA hC hq
  have hlim : Tendsto (fun n : ℕ => K * ((n : ℝ) ^ (-(1 - a * (1 + q))))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => div_nonneg (dEff_nonneg s _ _)
      (mul_nonneg (etaV_pos a n).le (Nat.cast_nonneg n))) ?_
  filter_upwards [(etaV_tendsto ha0).eventually (ge_mem_nhds hη₀), eventually_ge_atTop 1]
    with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hηn : etaV a n = (n : ℝ) ^ (-a) := by rw [etaV_eq a hn1]; rfl
  have hbn := hb (etaV a n) (etaV_pos a n) hn
  rw [div_le_iff₀ (mul_pos (etaV_pos a n) hn0)]
  have e1 : ((n : ℝ) ^ (-a)) ^ (-q) = (n : ℝ) ^ (a * q) := by
    rw [← Real.rpow_mul hn0.le]; ring_nf
  have e2 : (n : ℝ) ^ (-(1 - a * (1 + q))) * ((n : ℝ) ^ (-a) * n) = (n : ℝ) ^ (a * q) := by
    calc (n : ℝ) ^ (-(1 - a * (1 + q))) * ((n : ℝ) ^ (-a) * n)
        = (n : ℝ) ^ (-(1 - a * (1 + q))) * ((n : ℝ) ^ (-a) * (n : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ (-(1 - a * (1 + q)) + (-a + 1)) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      _ = _ := by congr 1; ring
  refine hbn.trans (le_of_eq ?_)
  rw [hηn, e1, mul_assoc, e2]

variable (hd : Monotone d) in
-- ---- \ref{thm:bellman-balancing} (A2), at visits ----
-- > With probability tending to $1$, $|(\hP_{\mathrm{RB}} - \P_{\mathrm{RB}})[R_s w_0\delta^2]|
/-- **(A2) at visits**: with probability tending to `1`, the sample curvature form at
`\tildeγ_n` is within `½Q + (η/4)‖·‖²` of the population one. -/
theorem hA2_visits {π : VisitFn k d} {χ : Dispersion} (hA : VisitAssumptions M hd π)
    (hW : WirthHFC) (hC : VisitConditions s M hd π χ) (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ}
    (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ) (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1)
    {πlow : ℝ} (hlow0 : 0 < πlow) (hlow : ∀ t, ∀ x ∈ cube (d t), πlow ≤ π t x)
    {a : ℝ} (ha0 : 0 < a) (ha : a < (1 + 1 / (2 * s))⁻¹) :
    Tendsto (fun n => M.sampleLaw n {o | ¬ ∀ δ : GammaV s d,
      |curvQ (KV s) χ (mV (empQ o)) (gammaTildeV M s hd hA hC hπm hπb hπ1 a n) δ -
          curvQ (KV s) χ (mV M.obsLaw) (gammaTildeV M s hd hA hC hπm hπb hπ1 a n) δ| ≤
        1 / 2 * curvQ (KV s) χ (mV M.obsLaw) (gammaTildeV M s hd hA hC hπm hπb hπ1 a n) δ +
          etaV a n / 4 * ‖δ‖ ^ 2}) atTop (𝓝 0) := by
  have := isFiniteMeasure_mV M.obsLaw
  obtain ⟨U₁, cχ, Cχ, Lχ, hχ, δ₀, hδ0, hreg⟩ := chiNear_psi s hd M hC hlow0 hlow
  have htube := tilde_tube M s hd hA hW hC hπm hπb hπ1 hlow0 hlow ha0 hδ0 hreg
  set L := max cχ⁻¹ 1
  set g : ℕ → ℝ := fun n => 4 * (max Cχ 0 * (KV (d := d) s).κ *
    Real.sqrt (L * ((oneW (etaV_pos a n)).dEff (KV s) (mV M.obsLaw) / (etaV a n * n))))
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := ((dEff_rate M s hA hC ha0 ha).const_mul L).sqrt.const_mul (max Cχ 0 * (KV (d := d) s).κ)
      |>.const_mul 4
    have e : (4 : ℝ) * (max Cχ 0 * (KV (d := d) s).κ * Real.sqrt (L * 0)) = 0 := by simp
    rw [e] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hg) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [htube, eventually_ge_atTop 1] with n hn hn1
  set γt := gammaTildeV M s hd hA hC hπm hπb hπ1 a n
  have hU : ∀ z, (KV s).ev γt z ∈ U₁ := fun z => hn z _ (by rw [sub_self, abs_zero]; positivity)
  set cw := curvW s hχ γt (etaV_pos a n)
  have hset : {o : Fin n → Obs k d | ¬ ∀ δ : GammaV s d,
      |curvQ (KV s) χ (mV (empQ o)) γt δ - curvQ (KV s) χ (mV M.obsLaw) γt δ| ≤
        1 / 2 * curvQ (KV s) χ (mV M.obsLaw) γt δ + etaV a n / 4 * ‖δ‖ ^ 2} =
      {o | ¬ ∀ δ : GammaV s d, |Qf s cw (empQ o) δ - Qf s cw M.obsLaw δ| ≤
        1 / 2 * Qf s cw M.obsLaw δ + cw.c / 4 * ‖δ‖ ^ 2} := by
    have hq : ∀ (Q : Measure (Obs k d)) (δ : GammaV s d),
        Qf s cw Q δ = curvQ (KV s) χ (mV Q) γt δ := fun Q δ =>
      Qf_eq_curvQ s hχ (etaV_pos a n) hU Q δ
    ext o
    simp only [mem_ofPred_eq, hq]
    rfl
  rw [hset]
  refine (show M.sampleLaw n _ ≤ _ from A2_prob' s M.obsLaw cw hn1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hwa : ∀ z, cχ ≤ cw.w z := fun z => by
    have h1 := hχ.lower _ (hU z)
    have h2 := hχ.upper _ (hU z)
    show cχ ≤ max 0 (min Cχ (deriv (deriv χ.real) ((KV s).ev γt z)))
    exact le_max_of_le_right (le_min (h1.trans h2) h1)
  have hdeff := (CurvWeight.dEff_two_sided (KV s) (mV M.obsLaw)
    (stronglyMeasurable_featV s).aestronglyMeasurable cw (oneW (etaV_pos a n)) hχ.cpos hwa
    (fun _ => rfl)).2
  have hcc : (oneW (d := d) (etaV_pos a n)).c / cw.c = 1 := div_self (etaV_pos a n).ne'
  rw [hcc] at hdeff
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpos : 0 < cw.c * n := mul_pos (etaV_pos a n) hn0
  have hW0 : 0 ≤ cw.W := le_max_right _ _
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (mul_nonneg hW0 (KV (d := d) s).kappa_pos.le)) (by norm_num)
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hdeff hpos.le

end VisitHilbert
end SurvivalDynamics

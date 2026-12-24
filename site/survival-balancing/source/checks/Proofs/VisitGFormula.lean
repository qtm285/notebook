import VisitAdjoint

/-!
# The g-formula at visits (M1b, OPEN item 10)

The identification `ψ = \E μ_0(X_0)` of `\eqref{eq:stacked-regressions}` is due to
Robins (1986), \citep{robins1986new}. The print cites it and does not prove it; this file proves it
from the consistency, sequential exchangeability and positivity fields of `VisitAssumptions`.

This file proves the identity.
* `exch_fun` (π-λ step): the exchangeability field is stated on rectangles
  `\{X_t ∈ B, \text{future}^\star ∈ F\}`. It extends to all measurable `g(X_t, \text{future}^\star)`,
  because two finite measures on the product agree on rectangles.
* `ipw`: `\E[I_t γ_{\dot ψ,t}(X_t) F(Z^\star)] = \E F(Z^\star)` for every measurable `F`
  of the counterfactual record `Z^\star = (X_0^\star,…,X_{K-1}^\star, Y_T^\star)`, by induction on `t`.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace SurvivalDynamics

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {hd : Monotone d} {Ω : Type} [MeasurableSpace Ω]

/-- The type of `(X_{t+1}^\star, …, X_{K-1}^\star, Y_T^\star)`. -/
abbrev Fut (k : ℕ) (d : Fin (k + 1) → ℕ) (t : Fin (k + 1)) :=
  ((u : {u : Fin (k + 1) // t < u}) → Fin (d u) → ℝ) × ℝ

/-- The type of the counterfactual record `Z^\star`. -/
abbrev CF (k : ℕ) (d : Fin (k + 1) → ℕ) := ((t : Fin (k + 1)) → Fin (d t) → ℝ) × ℝ

namespace VisitModel

theorem measurable_future (M : VisitModel k d Ω) (t : Fin (k + 1)) : Measurable (M.future t) :=
  (measurable_pi_iff.mpr fun u => M.mXs u.1).prodMk M.mYs

/-- `Z^\star`. -/
def Zs (M : VisitModel k d Ω) (ω : Ω) : CF k d := (fun t => M.Xs t ω, M.Ys ω)

theorem measurable_Zs (M : VisitModel k d Ω) : Measurable M.Zs :=
  (measurable_pi_iff.mpr fun t => M.mXs t).prodMk M.mYs

end VisitModel

/-- `Z^\star` rebuilt from `X_t^\star` and the future, using the nesting. -/
def assemble (hd : Monotone d) (t : Fin (k + 1)) (p : (Fin (d t) → ℝ) × Fut k d t) : CF k d :=
  (fun u => if h : u ≤ t then restr hd h p.1 else p.2.1 ⟨u, lt_of_not_ge h⟩, p.2.2)

theorem measurable_assemble (hd : Monotone d) (t : Fin (k + 1)) : Measurable (assemble hd t) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun u => ?_) measurable_snd.snd
  by_cases h : u ≤ t
  · simp only [h, ↓reduceDIte]
    exact (measurable_restr hd h).comp measurable_fst
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_snd.fst

theorem Zs_assemble (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (t : Fin (k + 1)) (ω : Ω) : M.Zs ω = assemble hd t (M.Xs t ω, M.future t ω) := by
  unfold VisitModel.Zs assemble VisitModel.future
  congr 1
  funext u
  split_ifs with h
  · exact (hA.nested_star u t h ω).symm
  · rfl

/-- On `\{I_{t-1} = 1\}`, `X_t = X_t^\star`. -/
theorem X_eq_Xs_of_Iprev (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (t : Fin (k + 1)) (ω : Ω) (hI : M.Iprev t ω) : M.X t ω = M.Xs t ω := by
  by_cases h0 : t.val = 0
  · have : t = 0 := Fin.ext h0
    subst this; exact hA.consistency_start ω
  · have hI' : M.I ⟨t.val - 1, by omega⟩ ω := fun j hj => hI j (by
      simp only [Fin.le_def, Fin.lt_def] at hj ⊢; omega)
    exact hA.consistency_states ⟨t.val - 1, by omega⟩ ω hI' t (by simp; omega)

-- ---- the π-λ step ----
/-- **Exchangeability for measurable functions** of `(X_t, \text{future}^\star)`:
`\E[1\{I_{t-1}=1, D_t=1\} g] = \E[1\{I_{t-1}=1\} π_t(X_t) g]`. Both sides are integrals of `g`
against one and the same finite measure on the product, so no integrability of `g` is needed:
they are finite together and equal (and both `0` together otherwise). -/
theorem exch_fun (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (t : Fin (k + 1)) (hπm : Measurable (π t)) {Cπ : ℝ} (hπb : ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    {g : (Fin (d t) → ℝ) × Fut k d t → ℝ} (hg : Measurable g) :
    ∫ ω in {ω | M.Iprev t ω} ∩ {ω | M.D t ω = true}, g (M.X t ω, M.future t ω) ∂M.P =
      ∫ ω in {ω | M.Iprev t ω}, π t (M.X t ω) * g (M.X t ω, M.future t ω) ∂M.P := by
  have := M.prob
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  set W : Ω → (Fin (d t) → ℝ) × Fut k d t := fun ω => (M.X t ω, M.future t ω) with hW
  have hWm : Measurable W := (M.mX t).prodMk (M.measurable_future t)
  set Ip := {ω | M.Iprev t ω}
  set Dt := {ω | M.D t ω = true}
  have hIp : MeasurableSet Ip := M.measurableSet_Iprev t
  have hDt : MeasurableSet Dt := M.mD t (measurableSet_singleton true)
  have hπ0 : ∀ ω, 0 ≤ π t (M.X t ω) := fun ω => hc.le.trans (hpos t _ (hA.states_cube t ω))
  set ρ : Ω → ℝ≥0 := fun ω => (π t (M.X t ω)).toNNReal
  have hρm : Measurable ρ := (hπm.comp (M.mX t)).real_toNNReal
  set ν1 := (M.P.restrict (Ip ∩ Dt)).map W
  set ν2 := ((M.P.restrict Ip).withDensity (fun ω => (ρ ω : ℝ≥0∞))).map W
  have hπint : ∀ s, MeasurableSet s → IntegrableOn (fun ω => π t (M.X t ω)) s M.P := fun s _ =>
    (Integrable.of_bound (hπm.comp (M.mX t)).aestronglyMeasurable Cπ
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hπb _ (hA.states_cube t ω))).integrableOn
  -- the two measures agree on rectangles
  have hrect : ∀ s ∈ image2 (· ×ˢ ·) {s : Set (Fin (d t) → ℝ) | MeasurableSet s}
      {s : Set (Fut k d t) | MeasurableSet s}, ν1 s = ν2 s := by
    rintro _ ⟨B, hB, F, hF, rfl⟩
    have hBF : MeasurableSet (B ×ˢ F) := hB.prod hF
    have hpre : MeasurableSet (W ⁻¹' (B ×ˢ F)) := hWm hBF
    rw [Measure.map_apply hWm hBF, Measure.map_apply hWm hBF, Measure.restrict_apply hpre,
      withDensity_apply _ hpre, Measure.restrict_restrict hpre]
    have hex := hA.exchangeability t B F hB hF
    have e1 : W ⁻¹' (B ×ˢ F) ∩ (Ip ∩ Dt) =
        {ω | M.Iprev t ω ∧ M.X t ω ∈ B ∧ M.future t ω ∈ F ∧ M.D t ω = true} := by
      ext ω; simp only [hW, Ip, Dt, mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]; tauto
    have e2 : W ⁻¹' (B ×ˢ F) ∩ Ip = {ω | M.Iprev t ω ∧ M.X t ω ∈ B ∧ M.future t ω ∈ F} := by
      ext ω; simp only [hW, Ip, mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]; tauto
    rw [e1, e2, ← ofReal_measureReal, hex]
    have hm2 : MeasurableSet {ω | M.Iprev t ω ∧ M.X t ω ∈ B ∧ M.future t ω ∈ F} := by
      rw [← e2]; exact hpre.inter hIp
    rw [ofReal_integral_eq_lintegral_ofReal (hπint _ hm2)
      (Eventually.of_forall fun ω => hπ0 ω)]
    rfl
  have hfin : IsFiniteMeasure ν1 := by infer_instance
  have hν : ν1 = ν2 := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod hrect ?_
    rw [← Set.univ_prod_univ]
    exact hrect _ (Set.mem_image2_of_mem (show MeasurableSet (univ : Set (Fin (d t) → ℝ)) from
      MeasurableSet.univ) (show MeasurableSet (univ : Set (Fut k d t)) from MeasurableSet.univ))
  -- integrate `g` against both
  have h1 : ∫ p, g p ∂ν1 = ∫ ω in Ip ∩ Dt, g (W ω) ∂M.P :=
    integral_map hWm.aemeasurable hg.aestronglyMeasurable
  have h2 : ∫ p, g p ∂ν2 = ∫ ω in Ip, π t (M.X t ω) * g (W ω) ∂M.P := by
    rw [integral_map hWm.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hρm]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [ρ, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hπ0 ω)]
  rw [← h1, hν, h2]

/-- One inverse-propensity step: `\E[I_tγ_{\dot ψ,t}(X_t)F(Z^\star)] = \E[1\{I_{t-1}=1\}\,Gpre_t(X_t)F(Z^\star)]`. -/
theorem ipw_step (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    {F : CF k d → ℝ} (hF : Measurable F) (t : Fin (k + 1)) :
    ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * F (M.Zs ω) ∂M.P =
      ∫ ω in {ω | M.Iprev t ω}, Gpre hd π t (M.X t ω) * F (M.Zs ω) ∂M.P := by
  have := M.prob
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  have hIp : MeasurableSet {ω | M.Iprev t ω} := M.measurableSet_Iprev t
  have hDt : MeasurableSet {ω | M.D t ω = true} := M.mD t (measurableSet_singleton true)
  have hπpos : ∀ ω, 0 < π t (M.X t ω) := fun ω => hc.trans_le (hpos t _ (hA.states_cube t ω))
  -- the integrand is an indicator of `\{I_{t-1}=1, D_t=1\}`
  have hind : (fun ω => (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * F (M.Zs ω)) =
      ({ω | M.Iprev t ω} ∩ {ω | M.D t ω = true}).indicator
        (fun ω => Gpre hd π t (M.X t ω) * (π t (M.X t ω))⁻¹ * F (M.Zs ω)) := by
    funext ω
    rw [← VisitModel.ind_regB_obs_I, VisitModel.ind_regB_obs, trueWeight_split]
    by_cases h1 : M.Iprev t ω <;> by_cases h2 : M.D t ω = true <;>
      simp [h1, h2]
  rw [hind, MeasureTheory.integral_indicator (hIp.inter hDt)]
  set g : (Fin (d t) → ℝ) × Fut k d t → ℝ := fun p =>
    Gpre hd π t p.1 * (π t p.1)⁻¹ * F (assemble hd t p) with hg
  have hgm : Measurable g :=
    (((measurable_Gpre hd hπm t).comp measurable_fst).mul ((hπm t).comp measurable_fst).inv).mul
      (hF.comp (measurable_assemble hd t))
  -- rewrite `F(Z^⋆)` as `g(X_t, future)` on `\{I_{t-1}=1\}`
  have hZ : ∀ ω, M.Iprev t ω → F (M.Zs ω) = F (assemble hd t (M.X t ω, M.future t ω)) :=
    fun ω hω => by rw [Zs_assemble M hA t ω, ← X_eq_Xs_of_Iprev M hA t ω hω]
  rw [setIntegral_congr_ae (hIp.inter hDt) (Eventually.of_forall fun ω hω => by
      show _ = g (M.X t ω, M.future t ω)
      simp only [hg]; rw [hZ ω hω.1])]
  rw [exch_fun M hA t (hπm t) (hπb t) hgm]
  refine setIntegral_congr_ae hIp (Eventually.of_forall fun ω hω => ?_)
  simp only [hg]
  rw [← hZ ω hω]
  have hne : π t (M.X t ω) ≠ 0 := (hπpos ω).ne'
  calc π t (M.X t ω) * (Gpre hd π t (M.X t ω) * (π t (M.X t ω))⁻¹ * F (M.Zs ω))
      = Gpre hd π t (M.X t ω) * F (M.Zs ω) * (π t (M.X t ω) * (π t (M.X t ω))⁻¹) := by ring
    _ = Gpre hd π t (M.X t ω) * F (M.Zs ω) := by rw [mul_inv_cancel₀ hne, mul_one]

-- ---- the inverse-propensity identity ----
/-- **`\E[I_tγ_{\dot ψ,t}(X_t)F(Z^\star)] = \E F(Z^\star)`** for every measurable `F` and every visit `t`,
from consistency, sequential exchangeability and positivity (Robins 1986). Each step is an
equality of integrals against equal measures, so no integrability of `F` is needed. -/
theorem ipw (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    {F : CF k d → ℝ} (hF : Measurable F) (t : Fin (k + 1)) :
    ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * F (M.Zs ω) ∂M.P =
      ∫ ω, F (M.Zs ω) ∂M.P := by
  have key : ∀ n : ℕ, ∀ t : Fin (k + 1), t.val = n →
      ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * F (M.Zs ω) ∂M.P =
        ∫ ω, F (M.Zs ω) ∂M.P := by
    intro n
    induction n with
    | zero =>
      intro t ht0
      rw [ipw_step M hA hπm hπb hF t]
      have hIp : {ω | M.Iprev t ω} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro j hj; exact absurd hj (by simp [Fin.lt_def, ht0])
      have hG : ∀ x, Gpre hd π t x = 1 := fun x => by
        have : IsEmpty {j : Fin (k + 1) // j < t} :=
          ⟨fun j => by have := j.2; simp [Fin.lt_def, ht0] at this⟩
        simp [Gpre]
      simp only [hIp, Measure.restrict_univ, hG, one_mul]
    | succ n ih =>
      intro t htn
      rw [ipw_step M hA hπm hπb hF t]
      have h0 : ¬ t.val = 0 := by omega
      set s : Fin (k + 1) := ⟨t.val - 1, by omega⟩ with hs
      have hpw : ∀ ω, (if M.Iprev t ω then (1 : ℝ) else 0) * Gpre hd π t (M.X t ω) =
          (if M.I s ω then (1 : ℝ) else 0) * trueWeight hd π s (M.X s ω) := fun ω => by
        rw [← VisitModel.prevW_true M hA ω t]
        unfold prevW
        simp only [h0, ↓reduceDIte]
        rw [VisitModel.ind_regB_obs_I]
        simp only [VisitModel.obs]
        ring
      rw [← ih s (by simp [hs]; omega), ← MeasureTheory.integral_indicator (M.measurableSet_Iprev t)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have := hpw ω
      simp only [Set.indicator_apply, mem_ofPred_eq]
      by_cases hI : M.Iprev t ω
      · simp only [hI, ↓reduceIte, one_mul] at this ⊢
        rw [this]
      · simp only [hI, ↓reduceIte, zero_mul] at this ⊢
        rw [← this, zero_mul]
  exact key _ t rfl

/-- `1\{I_{t-1}=1\}Gpre_t(X_t) = I_{t-1}γ_{\dot ψ,t-1}(X_{t-1})` on the path, `t ≥ 1`. -/
theorem prev_weight (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (t : Fin (k + 1)) (h0 : ¬ t.val = 0) (ω : Ω) :
    (if M.Iprev t ω then (1 : ℝ) else 0) * Gpre hd π t (M.X t ω) =
      (if M.I ⟨t.val - 1, by omega⟩ ω then (1 : ℝ) else 0) *
        trueWeight hd π ⟨t.val - 1, by omega⟩ (M.X ⟨t.val - 1, by omega⟩ ω) := by
  rw [← VisitModel.prevW_true M hA ω t]
  unfold prevW
  simp only [h0, ↓reduceDIte]
  rw [VisitModel.ind_regB_obs_I]
  simp only [VisitModel.obs]
  ring

/-- `ipw_step` for a function of `X_t`. -/
theorem ipw_step_X (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (t : Fin (k + 1)) {φ : (Fin (d t) → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * φ (M.X t ω) ∂M.P =
      ∫ ω in {ω | M.Iprev t ω}, Gpre hd π t (M.X t ω) * φ (M.X t ω) ∂M.P := by
  set F : CF k d → ℝ := fun z => φ (z.1 t) with hF
  have hFm : Measurable F := hφ.comp ((measurable_pi_apply t).comp measurable_fst)
  have hIp_of_I : ∀ ω, M.I t ω → M.Iprev t ω := fun ω hI j hj => hI j hj.le
  have e1 : (fun ω => (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * φ (M.X t ω)) =
      fun ω => (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * F (M.Zs ω) := by
    funext ω
    by_cases hI : M.I t ω
    · simp only [hF, VisitModel.Zs, X_eq_Xs_of_Iprev M hA t ω (hIp_of_I ω hI)]
    · simp [hI]
  rw [e1, ipw_step M hA hπm hπb hFm t]
  refine setIntegral_congr_ae (M.measurableSet_Iprev t) (Eventually.of_forall fun ω hω => ?_)
  simp only [hF, VisitModel.Zs, X_eq_Xs_of_Iprev M hA t ω hω]

-- ---- \ref{eq:stacked-regressions} (third line) ----
--> \psi &= \E\,\mu_0(X_0).
/-- **The g-formula** (Robins 1986, \citep{robins1986new}): under consistency, sequential
exchangeability and positivity, the chain of regressions identifies `ψ = \E Y_T^\star` as
`\E μ_0(X_0)`. `μ` is a measurable version of the chain; `π` is a measurable version, bounded on
the cube. -/
theorem identification (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    {μ : VisitFn k d} (hS : StackedRegressions M μ) (hμm : ∀ t, Measurable (μ t)) :
    ∫ ω, M.Ys ω ∂M.P = ∫ ω, μ 0 (M.X 0 ω) ∂M.P := by
  have := M.prob
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  set A : Fin (k + 1) → ℝ := fun t =>
    ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * nextValY μ (M.obs ω) t ∂M.P
    with hAdef
  set B : Fin (k + 1) → ℝ := fun t =>
    ∫ ω, (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * μ t (M.X t ω) ∂M.P
    with hBdef
  -- `A_t = B_t`, from the regression identity with the bounded weight `γ_{\dot ψ,t}(X_t)`
  have hAB : ∀ t, A t = B t := fun t => by
    have hIt : MeasurableSet {ω | M.I t ω} := M.measurableSet_I t
    have hind : ∀ u : Ω → ℝ, (fun ω => (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * u ω)
        = {ω | M.I t ω}.indicator (fun ω => trueWeight hd π t (M.X t ω) * u ω) := fun u => by
      funext ω; by_cases hI : M.I t ω <;> simp [hI]
    simp only [hAdef, hBdef]
    rw [hind, hind, MeasureTheory.integral_indicator hIt, MeasureTheory.integral_indicator hIt]
    have hwb : ∀ ω, |trueWeight hd π t (M.X t ω)| ≤
        (c ^ Fintype.card {j : Fin (k + 1) // j < t})⁻¹ * c⁻¹ := fun ω => by
      have hx := hA.states_cube t ω
      have hπp : 0 < π t (M.X t ω) := hc.trans_le (hpos t _ hx)
      rw [trueWeight_split, abs_mul, abs_inv, abs_of_pos hπp]
      exact mul_le_mul (Gpre_bound hd hc hpos t hx) (inv_anti₀ hc (hpos t _ hx))
        (inv_nonneg.mpr hπp.le) (inv_nonneg.mpr (pow_pos hc _).le)
    have hvm : StronglyMeasurable[MeasurableSpace.comap (M.X t) inferInstance] fun ω => μ t (M.X t ω) :=
      ((hμm t).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    refine setIntegral_ext_fun (μ := M.P.restrict {ω | M.I t ω}) (M.mX t) (hS.1 t).1 (hS.1 t).2 hvm
      (fun Bs hBs => ?_) (measurable_trueWeight hd hπm t) hwb
    rw [Measure.restrict_restrict (M.mX t hBs)]
    have e : M.X t ⁻¹' Bs ∩ {ω | M.I t ω} = {ω | M.I t ω ∧ M.X t ω ∈ Bs} := by
      ext ω; simp [and_comm]
    rw [e]
    exact hS.2 t Bs hBs
  -- `B_t = A_{t-1}` for `t ≥ 1`, and `B_0 = \E μ_0(X_0)`; hence `B_t = \E μ_0(X_0)` for every `t`
  have hB : ∀ n : ℕ, ∀ t : Fin (k + 1), t.val = n → B t = ∫ ω, μ 0 (M.X 0 ω) ∂M.P := by
    intro n
    induction n with
    | zero =>
      intro t ht0
      have ht : t = 0 := Fin.ext ht0
      subst ht
      simp only [hBdef]
      rw [ipw_step_X M hA hπm hπb 0 (hμm 0)]
      have hIp : {ω | M.Iprev (0 : Fin (k + 1)) ω} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro j hj; exact absurd hj (by simp)
      have hG : ∀ x, Gpre hd π (0 : Fin (k + 1)) x = 1 := fun x => by
        have : IsEmpty {j : Fin (k + 1) // j < 0} := ⟨fun j => by have := j.2; simp at this⟩
        simp [Gpre]
      simp only [hIp, Measure.restrict_univ, hG, one_mul]
    | succ n ih =>
      intro t htn
      have h0 : ¬ t.val = 0 := by omega
      set s : Fin (k + 1) := ⟨t.val - 1, by omega⟩ with hs
      have hst : s.val + 1 < k + 1 := by simp [hs]; omega
      have hts : (⟨s.val + 1, hst⟩ : Fin (k + 1)) = t := Fin.ext (by simp [hs]; omega)
      rw [← ih s (by simp [hs]; omega), ← hAB s]
      simp only [hBdef, hAdef]
      rw [ipw_step_X M hA hπm hπb t (hμm t), ← MeasureTheory.integral_indicator (M.measurableSet_Iprev t)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have hpw := prev_weight M hA t h0 ω
      have hnv : nextValY μ (M.obs ω) s = μ t (M.X t ω) := by
        unfold nextValY
        simp only [hst, ↓reduceDIte, VisitModel.obs]
        rw [hts]
      beta_reduce
      rw [hnv]
      simp only [Set.indicator_apply, mem_ofPred_eq]
      by_cases hI : M.Iprev t ω
      · simp only [hI, ↓reduceIte, one_mul] at hpw ⊢
        rw [hpw]
      · simp only [hI, ↓reduceIte, zero_mul] at hpw ⊢
        rw [← hpw, zero_mul]
  -- `ψ = A_{K-1}`, by `ipw` and consistency of the outcome
  have hψ : ∫ ω, M.Ys ω ∂M.P = A (Fin.last k) := by
    have h := ipw M hA hπm hπb (F := fun z => z.2) measurable_snd (Fin.last k)
    simp only [VisitModel.Zs] at h
    rw [← h]
    simp only [hAdef]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hlast : nextValY μ (M.obs ω) (Fin.last k) = M.Y ω := by simp [nextValY, VisitModel.obs]
    beta_reduce
    rw [hlast]
    by_cases hI : M.I (Fin.last k) ω
    · simp only [hI, ↓reduceIte, hA.consistency_outcome ω hI]
    · simp [hI]
  rw [hψ, hAB, hB _ _ rfl]

end SurvivalDynamics

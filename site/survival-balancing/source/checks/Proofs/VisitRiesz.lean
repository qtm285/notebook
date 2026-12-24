import VisitTelescopingProb

/-!
# `\ref{lem:bellman-telescoping}`(2) at discrete visits: the Riesz weights have mean-zero imbalance

At visits the pathwise likelihood identity is the summation by parts `imbalance_second_line`
(`ω_t = γ_tI_t`, `ω_{-1} = 1`). Here `γ = γ_{\dot ψ}` and the mean-zero conclusion
`ℓ_{γ_{\dot ψ},\P}(h) = 0` follows from the propensity identity, visit by visit.

`Gpre t x = 1/∏_{j<t} π_j(x_j)` is the weight before visit `t`, so `γ_{\dot ψ,t} = Gpre_t/π_t`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace SurvivalDynamics

open Classical in
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {d : Fin (k + 1) → ℕ}

theorem measurable_restr (hd : Monotone d) {j t : Fin (k + 1)} (h : j ≤ t) :
    Measurable (restr hd h : (Fin (d t) → ℝ) → Fin (d j) → ℝ) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem restr_cube (hd : Monotone d) {j t : Fin (k + 1)} (h : j ≤ t) {x : Fin (d t) → ℝ}
    (hx : x ∈ cube (d t)) : restr hd h x ∈ cube (d j) := by
  simp only [cube, Set.mem_univ_pi] at *
  exact fun i => hx _

/-- `1/∏_{j<t} π_j(x_j)`, the inverse-propensity weight before visit `t`. -/
def Gpre (hd : Monotone d) (π : VisitFn k d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) : ℝ :=
  (∏ j : {j : Fin (k + 1) // j < t}, π j.1 (restr hd (le_of_lt j.2) x))⁻¹

/-- `π_j(x_j)` for `j ≤ t`, and `1` otherwise. -/
def pref (hd : Monotone d) (π : VisitFn k d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ)
    (j : Fin (k + 1)) : ℝ :=
  if h : j ≤ t then π j (restr hd h x) else 1

theorem trueWeight_split (hd : Monotone d) (π : VisitFn k d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) :
    trueWeight hd π t x = Gpre hd π t x * (π t x)⁻¹ := by
  unfold trueWeight Gpre
  rw [← mul_inv]
  congr 1
  have h1 : ∏ j : {j : Fin (k + 1) // j ≤ t}, π j.1 (restr hd j.2 x) =
      ∏ j ∈ Finset.univ.filter (· ≤ t), pref hd π t x j := by
    rw [Finset.prod_subtype (p := (· ≤ t)) (Finset.univ.filter (· ≤ t)) (fun j => by simp)
      (pref hd π t x)]
    exact Finset.prod_congr rfl fun j _ => by simp [pref, j.2]
  have h2 : ∏ j : {j : Fin (k + 1) // j < t}, π j.1 (restr hd (le_of_lt j.2) x) =
      ∏ j ∈ Finset.univ.filter (· < t), pref hd π t x j := by
    rw [Finset.prod_subtype (p := (· < t)) (Finset.univ.filter (· < t)) (fun j => by simp)
      (pref hd π t x)]
    exact Finset.prod_congr rfl fun j _ => by simp [pref, le_of_lt j.2]
  have h3 : Finset.univ.filter (· ≤ t) = insert t (Finset.univ.filter (· < t)) := by
    ext j; simp [le_iff_lt_or_eq, or_comm]
  have hFt : pref hd π t x t = π t x := by
    unfold pref
    split_ifs with h
    · rfl
    · exact absurd le_rfl h
  rw [h1, h2, h3, Finset.prod_insert (by simp), hFt, mul_comm]

theorem measurable_Gpre (hd : Monotone d) {π : VisitFn k d} (hπm : ∀ t, Measurable (π t))
    (t : Fin (k + 1)) : Measurable (Gpre hd π t) := by
  exact (Finset.measurable_prod (f := fun (j : {j : Fin (k + 1) // j < t}) (x : Fin (d t) → ℝ) =>
    π j.1 (restr hd (le_of_lt j.2) x)) Finset.univ fun j _ =>
      (hπm j.1).comp (measurable_restr hd _)).inv

theorem measurable_trueWeight (hd : Monotone d) {π : VisitFn k d} (hπm : ∀ t, Measurable (π t))
    (t : Fin (k + 1)) : Measurable (trueWeight hd π t) := by
  exact (Finset.measurable_prod (f := fun (j : {j : Fin (k + 1) // j ≤ t}) (x : Fin (d t) → ℝ) =>
    π j.1 (restr hd j.2 x)) Finset.univ fun j _ =>
      (hπm j.1).comp (measurable_restr hd _)).inv

theorem Gpre_bound (hd : Monotone d) {π : VisitFn k d} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x) (t : Fin (k + 1)) {x : Fin (d t) → ℝ}
    (hx : x ∈ cube (d t)) :
    |Gpre hd π t x| ≤ (c ^ Fintype.card {j : Fin (k + 1) // j < t})⁻¹ := by
  unfold Gpre
  have hP : c ^ Fintype.card {j : Fin (k + 1) // j < t} ≤
      ∏ j : {j : Fin (k + 1) // j < t}, π j.1 (restr hd (le_of_lt j.2) x) := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hc.le) (fun j _ => hpos j.1 _ (restr_cube hd _ hx))
  have hcp : 0 < c ^ Fintype.card {j : Fin (k + 1) // j < t} := pow_pos hc _
  rw [abs_of_pos (inv_pos.mpr (hcp.trans_le hP))]
  exact inv_anti₀ hcp hP

theorem measurable_ind_regB (t : Fin (k + 1)) :
    Measurable fun r : Obs k d => ind (regB r t) :=
  (measurable_of_countable
      (fun b : Fin (k + 1) → Bool => ind (decide (∀ j : Fin (k + 1), j ≤ t → b j = true)))).comp
    (measurable_fst.comp measurable_snd)

theorem measurable_imbalanceTerm {γ h : VisitFn k d} (hγ : ∀ t, Measurable (γ t))
    (hh : ∀ t, Measurable (h t)) : Measurable (imbalanceTerm γ h) := by
  have hX : ∀ t, Measurable fun r : Obs k d => r.1 t := fun t =>
    (measurable_pi_apply t).comp measurable_fst
  have hN : ∀ t, Measurable fun r : Obs k d => nextVal h r t := fun t => by
    unfold nextVal
    split_ifs with ht
    · exact (hh _).comp (hX _)
    · exact measurable_const
  unfold imbalanceTerm
  refine ((hh 0).comp (hX 0)).sub (Finset.measurable_sum _ fun t _ => ?_)
  exact (((hγ t).comp (hX t)).mul (measurable_ind_regB t)).mul (((hh t).comp (hX t)).sub (hN t))

namespace VisitModel

variable {Ω : Type} [MeasurableSpace Ω]

theorem ind_regB_obs (M : VisitModel k d Ω) (ω : Ω) (t : Fin (k + 1)) :
    ind (regB (M.obs ω) t) =
      (if M.Iprev t ω then (1 : ℝ) else 0) * (if M.D t ω = true then (1 : ℝ) else 0) := by
  have key : (∀ j : Fin (k + 1), j ≤ t → M.D j ω = true) ↔ (M.Iprev t ω ∧ M.D t ω = true) := by
    constructor
    · intro h; exact ⟨fun j hj => h j hj.le, h t le_rfl⟩
    · rintro ⟨h1, h2⟩ j hj
      rcases hj.lt_or_eq with h | rfl
      · exact h1 j h
      · exact h2
  by_cases h1 : M.Iprev t ω <;> by_cases h2 : M.D t ω = true
  · have : regB (M.obs ω) t = true := by unfold regB; exact decide_eq_true (key.mpr ⟨h1, h2⟩)
    simp [this, ind, h1, h2]
  all_goals
    have : regB (M.obs ω) t = false := by
      unfold regB; exact decide_eq_false fun h => by have := key.mp h; tauto
    rw [this]; simp [ind, h1, h2]

/-- `γ_{\dot ψ,t-1}(X_{t-1})I_{t-1} = I_{t-1}·Gpre_t(X_t)` on the path (`γ_{-1}I_{-1} = 1`). -/
theorem prevW_true (M : VisitModel k d Ω) {hd : Monotone d} {π : VisitFn k d}
    (hA : VisitAssumptions M hd π) (ω : Ω) (t : Fin (k + 1)) :
    prevW (trueWeight hd π) (M.obs ω) t = (if M.Iprev t ω then (1 : ℝ) else 0) * Gpre hd π t (M.X t ω) := by
  unfold prevW
  split_ifs with h0 hI hI
  · have : IsEmpty {j : Fin (k + 1) // j < t} :=
      ⟨fun j => by have := j.2; simp [Fin.lt_def, h0] at this⟩
    simp [Gpre]
  · exact absurd (fun j hj => absurd hj (by simp [Fin.lt_def, h0])) hI
  · -- `t ≥ 1`
    have e : ∀ j : Fin (k + 1), j ≤ (⟨t.val - 1, by omega⟩ : Fin (k + 1)) ↔ j < t := fun j => by
      simp only [Fin.le_def, Fin.lt_def]; omega
    have hreg : regB (M.obs ω) ⟨t.val - 1, by omega⟩ = true := by
      unfold regB; exact decide_eq_true fun j hj => hI j ((e j).mp hj)
    rw [hreg]
    have hw : trueWeight hd π ⟨t.val - 1, by omega⟩ ((M.obs ω).1 ⟨t.val - 1, by omega⟩) =
        Gpre hd π t (M.X t ω) := by
      unfold trueWeight Gpre
      congr 1
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight e) _ _ fun j => ?_
      exact (congrArg (π j.1) (hA.nested j.1 _ j.2 ω)).trans
        (congrArg (π j.1) (hA.nested j.1 t (le_of_lt ((e j.1).mp j.2)) ω)).symm
    rw [hw]; simp [ind]
  · have hreg : regB (M.obs ω) ⟨t.val - 1, by omega⟩ = false := by
      unfold regB
      refine decide_eq_false fun h => hI fun j hj => h j ?_
      simp only [Fin.le_def, Fin.lt_def] at hj ⊢; omega
    rw [hreg]; simp [ind]

end VisitModel

open VisitModel in
-- ---- \ref{lem:bellman-telescoping} (Part 2, at visits) ----
-- > \qquad\Bigl(\text{discrete: }-\sum_{t=0}^{K-1} h_t(X_t)(\omega_t - \omega_{t-1})\Bigr),
-- > so $\ell_{\griesz,\P}(h)=0$.
/-- **`\ref{lem:bellman-telescoping}`(2)** at visits, the mean-zero conclusion on `(Ω, P)`. The
discrete pathwise identity is `imbalance_second_line`. `π` is a measurable version, bounded on the
cube; `h` is measurable and bounded on the cube. -/
theorem riesz_mean_zero_path {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)
    {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    {h : VisitFn k d} (hhm : ∀ t, Measurable (h t)) {Ch : ℝ}
    (hhb : ∀ t, ∀ x ∈ cube (d t), |h t x| ≤ Ch) :
    ∫ ω, imbalanceTerm (trueWeight hd π) h (M.obs ω) ∂M.P = 0 := by
  have := M.prob
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  -- the summand at visit `t`
  set iP : Fin (k + 1) → Ω → ℝ := fun t ω => if M.Iprev t ω then (1 : ℝ) else 0 with hiP
  set dD : Fin (k + 1) → Ω → ℝ := fun t ω => if M.D t ω = true then (1 : ℝ) else 0 with hdD
  set f : (t : Fin (k + 1)) → (Fin (d t) → ℝ) → ℝ := fun t x => Gpre hd π t x * h t x with hf
  set term : Fin (k + 1) → Ω → ℝ := fun t ω =>
    iP t ω * (f t (M.X t ω) - f t (M.X t ω) / π t (M.X t ω) * dD t ω) with hterm
  have hpt : (fun ω => imbalanceTerm (trueWeight hd π) h (M.obs ω)) = fun ω => ∑ t, term t ω := by
    funext ω
    rw [imbalance_second_line]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [prevW_true M hA ω t, ind_regB_obs, trueWeight_split]
    simp only [hterm, hiP, hdD, hf, VisitModel.obs]
    ring
  have hfm : ∀ t, Measurable (f t) := fun t => (measurable_Gpre hd hπm t).mul (hhm t)
  set Bf : Fin (k + 1) → ℝ := fun t => (c ^ Fintype.card {j : Fin (k + 1) // j < t})⁻¹ * Ch
  have hfb : ∀ t, ∀ x ∈ cube (d t), |f t x| ≤ Bf t := fun t x hx => by
    simp only [hf, Bf, abs_mul]
    exact mul_le_mul (Gpre_bound hd hc hpos t hx) (hhb t x hx) (abs_nonneg _)
      (inv_nonneg.mpr (pow_pos hc _).le)
  have hgb : ∀ t, ∀ x ∈ cube (d t), |f t x / π t x| ≤ Bf t / c := fun t x hx => by
    rw [abs_div, abs_of_pos (hc.trans_le (hpos t x hx))]
    exact div_le_div₀ ((abs_nonneg _).trans (hfb t x hx)) (hfb t x hx) hc (hpos t x hx)
  have hiPm : ∀ t, Measurable (iP t) := fun t =>
    Measurable.ite (M.measurableSet_Iprev t) measurable_const measurable_const
  have hdDm : ∀ t, Measurable (dD t) := fun t =>
    Measurable.ite (M.mD t (measurableSet_singleton true)) measurable_const measurable_const
  have hfX : ∀ t, Integrable (fun ω => f t (M.X t ω)) M.P := fun t =>
    Integrable.of_bound (((hfm t).comp (M.mX t)).aestronglyMeasurable) (Bf t)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfb t _ (hA.states_cube t ω))
  have hgX : ∀ t, Integrable (fun ω => f t (M.X t ω) / π t (M.X t ω)) M.P := fun t =>
    Integrable.of_bound ((((hfm t).div (hπm t)).comp (M.mX t)).aestronglyMeasurable) (Bf t / c)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb t _ (hA.states_cube t ω))
  have hbD : ∀ t, Integrable (fun ω => f t (M.X t ω) / π t (M.X t ω) * dD t ω) M.P := fun t =>
    (hgX t).mul_bdd (c := 1) (hdDm t).aestronglyMeasurable (Eventually.of_forall fun ω => by
      simp only [hdD]; split_ifs <;> simp)
  have hZ : ∀ t, Integrable (fun ω => f t (M.X t ω) - f t (M.X t ω) / π t (M.X t ω) * dD t ω) M.P :=
    fun t => (hfX t).sub (hbD t)
  have hint : ∀ t, Integrable (term t) M.P := fun t =>
    (hZ t).bdd_mul (c := 1) (hiPm t).aestronglyMeasurable (Eventually.of_forall fun ω => by
      simp only [hiP]; split_ifs <;> simp)
  have hzero : ∀ t, ∫ ω, term t ω ∂M.P = 0 := fun t => by
    have hind : term t = {ω | M.Iprev t ω}.indicator
        (fun ω => f t (M.X t ω) - f t (M.X t ω) / π t (M.X t ω) * dD t ω) := by
      funext ω
      simp only [hterm, hiP, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [hind, MeasureTheory.integral_indicator (M.measurableSet_Iprev t),
      integral_sub (hfX t).integrableOn (hbD t).integrableOn]
    have hp := propensity_fun M hA t (hπm t) (hπb t) (f := fun x => f t x / π t x)
      ((hfm t).div (hπm t)) (C := Bf t / c) (hgb t)
    beta_reduce at hp
    simp only [hdD]
    rw [hp, sub_eq_zero]
    congr 1
    funext ω
    rw [div_mul_cancel₀ _ (ne_of_gt (hc.trans_le (hpos t _ (hA.states_cube t ω))))]
  rw [hpt, MeasureTheory.integral_finsetSum _ fun t _ => hint t]
  exact Finset.sum_eq_zero fun t _ => hzero t

/-- **`\ref{lem:bellman-telescoping}`(2)** at visits: `ℓ_{γ_{\dot ψ},\P}(h) = 0`, with `\P` the law of
one record. -/
theorem riesz_mean_zero {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)
    {hd : Monotone d} {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    {h : VisitFn k d} (hhm : ∀ t, Measurable (h t)) {Ch : ℝ}
    (hhb : ∀ t, ∀ x ∈ cube (d t), |h t x| ≤ Ch) :
    ell (popAvg M.obsLaw) (trueWeight hd π) h = 0 := by
  unfold ell popAvg VisitModel.obsLaw
  simp only
  rw [integral_map M.measurable_obs.aemeasurable
    (measurable_imbalanceTerm (measurable_trueWeight hd hπm) hhm).aestronglyMeasurable]
  exact riesz_mean_zero_path M hA hπm hπb hhm hhb

end SurvivalDynamics

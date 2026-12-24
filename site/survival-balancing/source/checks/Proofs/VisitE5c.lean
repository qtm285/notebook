import VisitCoreApp
import VisitE5a

/-!
# E5c: `BellmanVisits`

`visits_core_tail` gives, on the tail `n ≥ N₀`, `√n·bias(\hat g) → 0` and `‖\hat g - \tilde g‖ → 0` for the
`Γ`-valued `\hat g = gammaHatV`, `\tilde g = gammaTildeV`. This file reads them as the printed clauses:

* on the good event `GdV` (probability `→ 1`), every printed selection `\hatγ` equals `ι(\hat g)` on the
  cube (`hat_eqOnCube`: uniqueness of the sample minimizer), and every population minimizer equals
  `ι(\tilde g)` on the cube (`tilde_eqOnCube`);
* `\hat b(\hatγ) = bias(\hat g)` (`bhat_eq_bias`), `‖·‖_{\mathcal A} = ‖·‖_Γ` (`normA_eq`), and
  `\sup_{cube}|\hatγ_t - γ_{\dotψ,t}| ≤ κ‖\hat g - \tilde g‖ + \sup|\tilde g - γ_{\dotψ}|`, whose last term
  is deterministic and `→ 0` (`tilde_sup_visits`);
* `π` is replaced by its regular version (E5a), which the printed statement cannot see.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SurvivalDynamics

/-- **Vanishing off a good event**: if `P(Gᶜ) → 0` and, for every `ε > 0`, eventually `X ≤ Y + ε` on
`G`, then `X` vanishes whenever `Y` does. -/
theorem vanishes_of_good {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → ℝ≥0∞} {G : (n : ℕ) → Set (Ω n)}
    (hG : Tendsto (fun n => P n (G n)ᶜ) atTop (𝓝 0))
    (hle : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, ∀ ω ∈ G n, X n ω ≤ Y n ω + ε)
    (hY : VanishesInProb P Y) : VanishesInProb P X := by
  intro ε hε
  have hε2 : (0 : ℝ≥0) < ε / 2 := half_pos hε
  have hsum := (hY (ε / 2) hε2).add hG
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hle (ε / 2) hε2] with n hn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hω' : ω ∈ G n
  · left
    show ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤ Y n ω
    by_contra hlt
    push Not at hlt
    have h2 : Y n ω + ((ε / 2 : ℝ≥0) : ℝ≥0∞) < ε := by
      calc Y n ω + ((ε / 2 : ℝ≥0) : ℝ≥0∞) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.add_lt_add_right ENNReal.coe_ne_top hlt
        _ = ε := by rw [← ENNReal.coe_add, add_halves]
    exact (not_le.mpr (lt_of_le_of_lt (hn ω hω') h2)) hω
  · right; exact hω'

namespace VisitHilbert

open MixSob

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)
variable (s : ℝ) [Fact (1 / 2 < s)] (hd : Monotone d) {π : VisitFn k d} {χ : Dispersion}

theorem eqOnCube_sub {f f' : VisitFn k d} {g g' : GammaV s d} (h : EqOnCube f (iota s g))
    (h' : EqOnCube f' (iota s g')) : EqOnCube (f - f') (iota s (g - g')) := fun t x hx => by
  show f t x - f' t x = evalH s ((g - g').ofLp t) x
  rw [h t x hx, h' t x hx, WithLp.ofLp_sub, Pi.sub_apply, evalH_sub']
  rfl

/-- `‖f‖_{\mathcal A} = ‖g‖_Γ` when `f = ι(g)` on the cube. -/
theorem normA_eq {f : VisitFn k d} {g : GammaV s d} (h : EqOnCube f (iota s g)) :
    normA s d f = ENNReal.ofReal ‖g‖ := by
  have e : ∀ t, mixNorm s (d t) (f t) = ENNReal.ofReal ‖g.ofLp t‖ := fun t => by
    rw [mixNorm_congr (h t), mixNorm_iota]
  simp_rw [normA, e, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun t _ => by positivity) (by norm_num),
    PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]

/-- **On `GdV`, every printed selection is `ι(\hat g)` on the cube.** -/
theorem hat_eqOnCube (hA : VisitAssumptions M hd π) {r : ℝ}
    (hball : Metric.ball (M.P.real {ω | M.I (Fin.last k) ω})⁻¹ r ⊆ interior {w | χ.χ w < ⊤})
    {a : ℝ} {γhat : (n : ℕ) → (Fin n → Obs k d) → VisitFn k d} (hsel : WeightSelection s a χ γhat)
    {n : ℕ} (hn : 1 ≤ n) {o : Fin n → Obs k d} (ho : o ∈ GdV M r n) :
    EqOnCube (γhat n o) (iota s (gammaHatV M s hd hA hball a n o)) := by
  have := isFiniteMeasure_empQ o
  have hQ : ∀ᵐ x ∂(empQ o), InCube x := ae_empQ ho.1
  have hD := DhV_of_cube s hd M hA ho.1
  have hη : etaV a n = etaSeq a n := etaV_eq a hn
  have hη0 : 0 ≤ etaSeq a n := (etaSeq_pos hn).le
  have hself : ∀ g : GammaV s d, EqOnCube (iota s g) (iota s g) := fun _ _ _ _ => rfl
  have hmin0 : IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (sampleAvg o)
      (iota s (gammaHatV M s hd hA hball a n o)) := by
    rw [sampleAvg_eq, isMinimizer_iota_iff s (empQ o) hQ _ _ hη0]
    intro g'
    have := (gammaHatV_argmin M s hd hA hball a ho g').1
    rwa [hD, hη] at this
  have hsel' := (hsel n o).2 ho.2.1 ⟨_, hmin0⟩
  obtain ⟨g', hg'⟩ := (inU_iff s _).mp hsel'.1
  have hg'min : ∀ g'', (DhV s hd M hA n o).primal (withRidge (dispF (KV s) χ (mV (empQ o)))
      (etaV a n)) (2 * etaV a n) g' ≤ (DhV s hd M hA n o).primal
        (withRidge (dispF (KV s) χ (mV (empQ o))) (etaV a n)) (2 * etaV a n) g'' := by
    intro g''
    have := hsel'.2 (iota s g'') (inU_iota s g'')
    rw [sampleAvg_eq, objective_eq_primal s (empQ o) hQ _ _ hη0 χ hg',
      objective_eq_primal s (empQ o) hQ _ _ hη0 χ (hself g'')] at this
    rw [hD, hη]
    exact this
  rw [← (gammaHatV_argmin M s hd hA hball a ho g').2 hg'min]
  exact hg'

/-- **Every population minimizer is `ι(\tilde g)` on the cube.** -/
theorem tilde_eqOnCube (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) {a : ℝ} {n : ℕ} (hn : 1 ≤ n) {γ : VisitFn k d}
    (hγ : IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (popAvg M.obsLaw) γ) :
    EqOnCube γ (iota s (gammaTildeV M s hd hA hC hπm hπb hπ1 a n)) := by
  have hQ := ae_obsLaw_inCube M hA
  have hη : etaV a n = etaSeq a n := etaV_eq a hn
  have hη0 : 0 ≤ etaSeq a n := (etaSeq_pos hn).le
  have hself : ∀ g : GammaV s d, EqOnCube (iota s g) (iota s g) := fun _ _ _ _ => rfl
  obtain ⟨g', hg'⟩ := (inU_iff s _).mp hγ.1
  have hg'min : ∀ g'', (DpV s hd M hA).primal (withRidge (dispF (KV s) χ (mV M.obsLaw))
      (etaV a n)) (2 * etaV a n) g' ≤ (DpV s hd M hA).primal
        (withRidge (dispF (KV s) χ (mV M.obsLaw)) (etaV a n)) (2 * etaV a n) g'' := by
    intro g''
    have := hγ.2 (iota s g'') (inU_iota s g'')
    rw [objective_eq_primal s M.obsLaw hQ _ _ hη0 χ hg',
      objective_eq_primal s M.obsLaw hQ _ _ hη0 χ (hself g'')] at this
    rw [hη]
    exact this
  have H := HpV s hd M hA hC hπm hπb hπ1 a n
  rw [eq_γhat_of_min H (gammaTildeV_min M s hd hA hC hπm hπb hπ1 a n), ← eq_γhat_of_min H hg'min]
  exact hg'

/-- **`BellmanVisits` for a regular `π`** (measurable, bounded and `≤ 1` on the cube). -/
theorem visits_regular (hA : VisitAssumptions M hd π) (hW : WirthHFC) (hDS : DualSudakov)
    (hC : VisitConditions s M hd π χ) (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ}
    (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ) (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1)
    {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a < (1 + 1 / (2 * s))⁻¹)
    {γhat : (n : ℕ) → (Fin n → Obs k d) → VisitFn k d} (hsel : WeightSelection s a χ γhat) :
    Tendsto (fun n => M.sampleLaw n {o | ¬ emptyRisk o ∧
      ¬ ∃ γ, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (sampleAvg o) γ}) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∃ γ, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (popAvg M.obsLaw) γ) ∧
    VanishesInProb M.sampleLaw
      (fun n o => ENNReal.ofReal (Real.sqrt n) * bhat s (sampleAvg o) (γhat n o)) ∧
    VanishesInProb M.sampleLaw
      (fun n o => ⨆ t, supCube (d t) (fun x => γhat n o t x - trueWeight hd π t x)) ∧
    ∀ γtilde : ℕ → VisitFn k d,
      (∀ᶠ n in atTop, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (popAvg M.obsLaw) (γtilde n)) →
      VanishesInProb M.sampleLaw (fun n o => normA s d (γhat n o - γtilde n)) := by
  obtain ⟨πlow, hlow0, hlow⟩ := hC.i_lower
  obtain ⟨r, hr, hball⟩ := exists_ball_cstar M s hd hA hC hπm hπb hπ1
  obtain ⟨N₀, hB, hN⟩ :=
    visits_core_tail M s hd hA hW hDS hC hπm hπb hπ1 hlow0 hlow ha1 ha2 hr hball
  set gh := gammaHatV M s hd hA hball a
  set gt := gammaTildeV M s hd hA hC hπm hπb hπ1 a
  have hG : Tendsto (fun m => M.sampleLaw (m + N₀) (GdV M r (m + N₀))ᶜ) atTop (𝓝 0) :=
    (GdV_compl_tendsto M hd hA hπm hπb hπ1 hr).comp (tendsto_add_atTop_nat N₀)
  refine ⟨sample_exists M hA hC hπm hπb hπ1, pop_exists M hA hC hπm hπb hπ1, ?_, ?_, ?_⟩
  · -- `\hat b(\hatγ) = o_p(n^{-1/2})`
    refine vanishes_unshift N₀ (vanishes_of_good (G := fun m => GdV M r (m + N₀)) hG ?_
      (vanishes_of_le (X := fun m o => Real.sqrt (1 + N₀) *
          (Real.sqrt m * ((DhV s hd M hA (m + N₀) o).bias (gh (m + N₀) o)).toReal))
        (Y := fun m o => Real.sqrt m * ((DhV s hd M hA (m + N₀) o).bias (gh (m + N₀) o)).toReal)
        (c := fun _ => 0) (Real.sqrt_nonneg _)
        (Eventually.of_forall fun m o => le_of_eq (add_zero _).symm) tendsto_const_nhds hB))
    intro ε _
    filter_upwards [eventually_ge_atTop 1] with m hm o ho
    have hn : 1 ≤ m + N₀ := le_add_right hm
    have := isFiniteMeasure_empQ o
    have hb : bhat s (sampleAvg o) (γhat (m + N₀) o) =
        (DhV s hd M hA (m + N₀) o).bias (gh (m + N₀) o) := by
      rw [sampleAvg_eq, bhat_eq_bias s (empQ o) (ae_empQ ho.1)
        (hat_eqOnCube M s hd hA hball hsel hn ho), DhV_of_cube s hd M hA ho.1]
    have hfin : (DhV s hd M hA (m + N₀) o).bias (gh (m + N₀) o) ≠ ⊤ := by
      simp only [gh]
      rw [gammaHatV_eq M s hd hA hball a ho]
      exact (HsV M s hd hA hball a ho).γhat_finite.2
    refine le_trans ?_ le_self_add
    beta_reduce
    rw [hb]
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) ENNReal.toReal_nonneg
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    push_cast
    nlinarith
  · -- `\max_t \|\hatγ_t - γ_{\dotψ,t}\|_∞ = o_p(1)`
    set γψ := gammaPsiV s hd hC.i_smooth hlow0 hlow
    have hψ := iota_gammaPsiV s hd hC.i_smooth hlow0 hlow
    have hK : ∀ t, kappa s (d t) ≤ ∑ t', kappa s (d t') := fun t =>
      Finset.single_le_sum (f := fun t' => kappa s (d t'))
        (fun t' _ => (kappa_pos (s := s) (D := d t')).le) (Finset.mem_univ t)
    set Kκ := ∑ t', kappa s (d t')
    have hK0 : 0 ≤ Kκ := (kappa_pos (s := s) (D := d 0)).le.trans (hK 0)
    refine vanishes_unshift N₀ (vanishes_of_good (G := fun m => GdV M r (m + N₀)) hG ?_
      (vanishes_of_le (X := fun m o => Kκ * ‖gh (m + N₀) o - gt (m + N₀)‖)
        (Y := fun m o => ‖gh (m + N₀) o - gt (m + N₀)‖) (c := fun _ => 0) hK0
        (Eventually.of_forall fun m o => le_of_eq (add_zero _).symm) tendsto_const_nhds hN))
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, (tendsto_add_atTop_nat N₀).eventually
      (tilde_sup_visits M s hd hA hW hC hπm hπb hπ1 hlow0 hlow (by linarith : 0 < a)
        (ε := (ε : ℝ)) (NNReal.coe_pos.mpr hε))] with m hm hsup o ho
    have hh := hat_eqOnCube M s hd hA hball hsel (le_add_right hm : 1 ≤ m + N₀) ho
    beta_reduce
    refine iSup_le fun t => iSup₂_le fun x hx => ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) ε.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    beta_reduce
    rw [hh t x hx, hψ t x hx]
    show |evalH s ((gh (m + N₀) o).ofLp t) x - evalH s (γψ.ofLp t) x| ≤ _
    have e : evalH s ((gh (m + N₀) o).ofLp t) x - evalH s ((gt (m + N₀)).ofLp t) x =
        evalH s ((gh (m + N₀) o - gt (m + N₀)).ofLp t) x := by
      rw [WithLp.ofLp_sub, Pi.sub_apply, evalH_sub']
    refine (abs_sub_le _ (evalH s ((gt (m + N₀)).ofLp t) x) _).trans (add_le_add ?_ (hsup t x hx))
    rw [e]
    exact (abs_evalH_le s _ hx).trans
      (mul_le_mul (hK t) (PiLp.norm_apply_le _ t) (norm_nonneg _) hK0)
  · -- `\|\hatγ - \tildeγ\|_{\mathcal A} = o_p(1)`
    intro γtilde hγt
    refine vanishes_unshift N₀ (vanishes_of_good (G := fun m => GdV M r (m + N₀)) hG ?_ hN)
    intro ε _
    filter_upwards [eventually_ge_atTop 1, (tendsto_add_atTop_nat N₀).eventually hγt]
      with m hm hmin o ho
    have hn : 1 ≤ m + N₀ := le_add_right hm
    refine le_trans (le_of_eq ?_) le_self_add
    exact normA_eq s (eqOnCube_sub s (hat_eqOnCube M s hd hA hball hsel hn ho)
      (tilde_eqOnCube M s hd hA hC hπm hπb hπ1 hn hmin))

end VisitHilbert

open VisitHilbert in
-- ---- \ref{prop:bellman-visits} (Part 1) ----
/-- **`BellmanVisits`**, with both `WirthHFC` and `DualSudakov` discharged via `SomeBounds`. -/
theorem bellmanVisits : BellmanVisits := by
  intro k d hd s a hs ha1 ha2 Ω _ M π χ hA hC γhat hsel
  have : Fact (1 / 2 < s) := ⟨hs⟩
  obtain ⟨π', hEq, hπm, ⟨Cπ, hπb⟩, hπ1⟩ := pi_regular M hA hC hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := visits_regular M s hd (assumptions_congr M hA hEq) MixSob.wirthHFC_proved MixSob.dualSudakov_proved
    (conditions_congr M hC hEq) hπm hπb hπ1 ha1 ha2 hsel
  refine ⟨h1, h2, h3, ?_, h5⟩
  have e : ∀ n o t, supCube (d t) (fun x => γhat n o t x - trueWeight hd π t x) =
      supCube (d t) (fun x => γhat n o t x - trueWeight hd π' t x) := fun n o t => by
    unfold supCube
    refine iSup_congr fun x => iSup_congr fun hx => ?_
    beta_reduce
    rw [trueWeight_congr hd hEq t hx]
  simp_rw [e]
  exact h4

end SurvivalDynamics

import VisitE1Data

/-!
# E2: `\tildeγ_n → γ_{\dotψ}` uniformly on the cubes (visits)

The printed route of `lem:bellman-offset`(3) gives the sup-norm limit. The Lean argument uses
equicontinuity and a density lower bound in place of precompactness and Fatou; you approved this
route (msg 11001817). The printed source of each fact:
* `L_2(m)` convergence (`tilde_L2_tendsto`): `D_F → 0` (`lem:bellman-offset`(3)) and `\ddotχ > 0`
  near the range (condition (iv)), via `bregman_chi_quad`. No range assumption on `\tildeγ_n`.
* uniform equicontinuity of bounded `Γ`-balls on the cube: `uniformEquicontinuous_ball`
  (`lem:mixed-sobolev-properties` Part 1);
* lower bound on `m`'s density: condition (ii) (`mass_box`);
* the bound on `‖\tildeγ_n‖`: `population_bounds` (`tilde_norm_le`).
A gap `> ε` at one cube point forces `∫(\tildeγ_n − γ_{\dotψ})²dm ≥ θ(ε) > 0` (`L2_lower`), so it
cannot persist.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

/-- A box around a cube point, inside the cube, of side `δ = \min(r/2, 1/2)`. -/
theorem exists_box_vol {D : ℕ} {x0 : Fin D → ℝ} (hx0 : x0 ∈ cube D) {r : ℝ} (hr : 0 < r) :
    ∃ a b : Fin D → ℝ, Icc a b ⊆ cube D ∧ (∀ y ∈ Icc a b, dist y x0 < r) ∧
      volume (Icc a b) = ENNReal.ofReal (min (r / 2) (1 / 2)) ^ D := by
  set δ := min (r / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  set a : Fin D → ℝ := fun i => if x0 i ≤ 1 / 2 then x0 i else x0 i - δ with ha
  refine ⟨a, fun i => a i + δ, ?_, ?_, ?_⟩
  · intro y hy
    have hδh : δ ≤ 1 / 2 := min_le_right _ _
    simp only [cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at hx0 ⊢
    intro i
    have h1 := hy.1 i; have h2 := hy.2 i
    have hx := hx0 i
    simp only [ha] at h1 h2
    split_ifs at h1 h2 with hc <;> constructor <;> linarith
  · intro y hy
    refine lt_of_le_of_lt ((dist_pi_le_iff hδ0.le).mpr fun i => ?_) hδr
    have h1 := hy.1 i; have h2 := hy.2 i
    simp only [ha] at h1 h2
    rw [Real.dist_eq, abs_le]
    split_ifs at h1 h2 <;> constructor <;> linarith
  · rw [Real.volume_Icc_pi]
    simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω)

/-- **Condition (ii) on a box**: `P(I_t, X_t ∈ box) ≥ c_t·vol(box)`. -/
theorem mass_box {s : ℝ} {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion}
    (hC : VisitConditions s M hd π χ) (t : Fin (k + 1)) :
    ∃ c > 0, ∀ {r : ℝ}, 0 < r → ∀ {x0 : Fin (d t) → ℝ}, x0 ∈ cube (d t) →
      ∃ a b : Fin (d t) → ℝ, (∀ y ∈ Icc a b, y ∈ cube (d t) ∧ dist y x0 < r) ∧
        ENNReal.ofReal (c * min (r / 2) (1 / 2) ^ d t) ≤
          M.P {ω | M.I t ω ∧ M.X t ω ∈ Icc a b} := by
  obtain ⟨f, hfm, c, C, hc, hcube, hP⟩ := hC.ii_density t
  refine ⟨c, hc, fun {r} hr {x0} hx0 => ?_⟩
  obtain ⟨a, b, hsub, hdist, hvol⟩ := exists_box_vol hx0 hr
  refine ⟨a, b, fun y hy => ⟨hsub hy, hdist y hy⟩, ?_⟩
  rw [hP _ measurableSet_Icc, inter_eq_left.mpr hsub]
  calc ENNReal.ofReal (c * min (r / 2) (1 / 2) ^ d t)
      = ∫⁻ _x in Icc a b, ENNReal.ofReal c ∂volume := by
        rw [setLIntegral_const, hvol, ENNReal.ofReal_mul hc.le,
          ENNReal.ofReal_pow (by positivity)]
    _ ≤ ∫⁻ x in Icc a b, ENNReal.ofReal (f x) ∂volume :=
        setLIntegral_mono hfm.ennreal_ofReal fun x hx =>
          ENNReal.ofReal_le_ofReal (hcube x (hsub hx)).1

variable (s : ℝ) [Fact (1 / 2 < s)] {hd : Monotone d} {π : VisitFn k d} {χ : Dispersion}

/-- **A gap forces `L_2(m)` mass**: for `‖v‖ ≤ R`, `|v_t(x₀)| > ε` at a cube point implies
`∫(ev v)²dm ≥ θ`, with `θ > 0` depending only on `ε`, `R` and the model. -/
theorem L2_lower (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, ∀ v : GammaV s d, ‖v‖ ≤ R → ∀ t, ∀ x0 ∈ cube (d t),
      ε < |evalH s (v.ofLp t) x0| → θ ≤ ∫ z, ((KV s).ev v z) ^ 2 ∂(mV M.obsLaw) := by
  have := isFiniteMeasure_mV M.obsLaw
  have hslot : ∀ t : Fin (k + 1), ∃ θt > 0, ∀ v : GammaV s d, ‖v‖ ≤ R → ∀ x0 ∈ cube (d t),
      ε < |evalH s (v.ofLp t) x0| → θt ≤ ∫ z, ((KV s).ev v z) ^ 2 ∂(mV M.obsLaw) := by
    intro t
    obtain ⟨c, hc, hbox⟩ := mass_box M hC t
    obtain ⟨r, hr, hmod⟩ := Metric.uniformEquicontinuous_iff.mp
      (uniformEquicontinuous_ball s (D := d t) R) (ε / 2) (by positivity)
    set δ := min (r / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    refine ⟨((k : ℝ) + 1)⁻¹ * ((ε / 2) ^ 2 * (c * δ ^ d t)), by positivity,
      fun v hv x0 hx0 hgap => ?_⟩
    obtain ⟨a, b, hab, hP⟩ := hbox hr hx0
    -- on the box, `|v_t| ≥ ε/2`
    have hnear : ∀ y ∈ Icc a b, ε / 2 ≤ |evalH s (v.ofLp t) y| := fun y hy => by
      have hd := hmod ⟨y, (hab y hy).1⟩ ⟨x0, hx0⟩ (by
        show dist y x0 < r; exact (hab y hy).2) ⟨v.ofLp t, (PiLp.norm_apply_le v t).trans hv⟩
      rw [Real.dist_eq] at hd
      have := abs_sub_abs_le_abs_sub (evalH s (v.ofLp t) x0) (evalH s (v.ofLp t) y)
      rw [abs_sub_comm (evalH s (v.ofLp t) x0)] at this
      change |evalH s (v.ofLp t) y - evalH s (v.ofLp t) x0| < ε / 2 at hd
      linarith
    have hfm : Measurable fun z => ((KV s).ev v z) ^ 2 := ((KV s).meas v).pow_const 2
    have hfb : ∀ z, |((KV s).ev v z) ^ 2| ≤ ((KV (d := d) s).κ * ‖v‖) ^ 2 := fun z => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((KV s).abs_ev_le v z) 2
    rw [integral_mV M.obsLaw hfm hfb]
    have hterm : ∀ t', 0 ≤ ∫ o, ind (regB o t') * ((KV s).ev v (stateZ t' o)) ^ 2 ∂M.obsLaw :=
      fun t' => integral_nonneg fun o => mul_nonneg (ind_nonneg _) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Finset.single_le_sum (fun t' _ => hterm t')
      (Finset.mem_univ t))) (by positivity)
    have hmt : Measurable fun o : Obs k d => ind (regB o t) * ((KV s).ev v (stateZ t o)) ^ 2 :=
      (measurable_ind_regB t).mul (hfm.comp (measurable_stateZ t))
    rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable hmt.aestronglyMeasurable]
    set S := {ω | M.I t ω ∧ M.X t ω ∈ Icc a b}
    have hS : MeasurableSet S :=
      (M.measurableSet_I t).inter ((M.mX t) measurableSet_Icc)
    have hlow : ∀ ω, S.indicator (fun _ => (ε / 2) ^ 2) ω ≤
        ind (regB (M.obs ω) t) * ((KV s).ev v (stateZ t (M.obs ω))) ^ 2 := fun ω => by
      by_cases hω : ω ∈ S
      · rw [indicator_of_mem hω, VisitModel.ind_regB_obs_I]
        simp only [hω.1, ↓reduceIte, one_mul]
        show (ε / 2) ^ 2 ≤ ((KV s).ev v (padState t (M.X t ω), (t : ℕ))) ^ 2
        rw [ev_KV_pad s v t (hA.states_cube t ω), ← sq_abs (evalH s (v.ofLp t) (M.X t ω))]
        exact pow_le_pow_left₀ (by positivity) (hnear _ hω.2) 2
      · rw [indicator_of_notMem hω]; exact mul_nonneg (ind_nonneg _) (sq_nonneg _)
    have hint2 : Integrable (fun ω => ind (regB (M.obs ω) t) * ((KV s).ev v (stateZ t (M.obs ω))) ^ 2)
        M.P :=
      Integrable.of_bound (hmt.comp M.measurable_obs).aestronglyMeasurable
        (((KV (d := d) s).κ * ‖v‖) ^ 2) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          show |ind (regB (M.obs ω) t) * ((KV s).ev v (stateZ t (M.obs ω))) ^ 2| ≤ _
          rw [abs_mul]
          calc |ind (regB (M.obs ω) t)| * |((KV s).ev v (stateZ t (M.obs ω))) ^ 2|
              ≤ 1 * ((KV (d := d) s).κ * ‖v‖) ^ 2 :=
                mul_le_mul (abs_ind_le _) (hfb _) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _)
    have hPr : c * δ ^ d t ≤ M.P.real S :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hP
    calc (ε / 2) ^ 2 * (c * δ ^ d t) ≤ (ε / 2) ^ 2 * M.P.real S :=
          mul_le_mul_of_nonneg_left hPr (sq_nonneg _)
      _ = ∫ ω, S.indicator (fun _ => (ε / 2) ^ 2) ω ∂M.P := by
          rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono ((integrable_const _).indicator hS) hint2 hlow
  choose θt hθt hθ using hslot
  refine ⟨Finset.univ.inf' Finset.univ_nonempty θt,
    (Finset.lt_inf'_iff _).mpr fun t _ => hθt t,
    fun v hv t x0 hx0 hgap => (Finset.inf'_le _ (Finset.mem_univ t)).trans (hθ t v hv x0 hx0 hgap)⟩

theorem evalH_sub' {D : ℕ} (g g' : Hmix s D) (x : Fin D → ℝ) :
    evalH s (g - g') x = evalH s g x - evalH s g' x := by
  simp only [evalH, map_sub, Submodule.coe_sub, inner_sub_right]

theorem etaV_tendsto {a : ℝ} (ha : 0 < a) : Tendsto (etaV a) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  refine h.congr' (eventually_ge_atTop 1 |>.mono fun n hn => ?_)
  simp only [Function.comp_apply, etaV_eq a hn, etaSeq]

variable (hd)

/-- `\tildeγ_n`, the population minimizer. -/
def gammaTildeV (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) (a : ℝ) (n : ℕ) : GammaV s d :=
  Classical.choose (pop_core_min s hd M hA hC hπm hπb hπ1 a n)

theorem gammaTildeV_min (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) (a : ℝ) (n : ℕ) (g' : GammaV s d) :
    (DpV s hd M hA).primal (withRidge (dispF (KV s) χ (mV M.obsLaw)) (etaV a n)) (2 * etaV a n)
        (gammaTildeV M s hd hA hC hπm hπb hπ1 a n) ≤
      (DpV s hd M hA).primal (withRidge (dispF (KV s) χ (mV M.obsLaw)) (etaV a n))
        (2 * etaV a n) g' :=
  Classical.choose_spec (pop_core_min s hd M hA hC hπm hπb hπ1 a n) g'

-- ---- \ref{lem:bellman-offset} (3), last clause, at visits ----
--> whenever bounded $\Gamma$-balls are precompact in sup norm on $\operatorname{supp}(m)$ … Fatou's lemma yields $\|\tilde\gamma - \griesz\|_{\infty,\operatorname{supp}(m)} \to 0$
/-- **`\tildeγ_n → γ_{\dotψ}` uniformly on the cubes.** -/
theorem tilde_sup_visits (hA : VisitAssumptions M hd π) (hW : WirthHFC)
    (hC : VisitConditions s M hd π χ) (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ}
    (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ) (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1)
    {πlow : ℝ} (hlow0 : 0 < πlow) (hlow : ∀ t, ∀ x ∈ cube (d t), πlow ≤ π t x)
    {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, ∀ x ∈ cube (d t),
      |evalH s ((gammaTildeV M s hd hA hC hπm hπb hπ1 a n).ofLp t) x -
        evalH s ((gammaPsiV s hd hC.i_smooth hlow0 hlow).ofLp t) x| ≤ ε := by
  set γψ := gammaPsiV s hd hC.i_smooth hlow0 hlow
  set γt := gammaTildeV M s hd hA hC hπm hπb hπ1 a
  obtain ⟨U₁, c, C, L, hχ, δ₀, hδ0, hreg⟩ := chiNear_psi s hd M hC hlow0 hlow
  obtain ⟨-, -, -, -, -, φSV, gψ, hgψ, hsource, -⟩ :=
    source_condition s hd M hA hW hC hπm hlow0 hlow
  have hbψ := bias_gammaPsiV s hd M hA hC.i_smooth hlow0 hlow hπm hπb
  have hmin := gammaTildeV_min M s hd hA hC hπm hπb hπ1 a
  have := isFiniteMeasure_mV M.obsLaw
  have hL2 := tilde_L2_tendsto (KV s) hχ (DpV s hd M hA) (etaV a) (etaV_pos a) (etaV_tendsto ha) γt
    hmin hbψ hgψ hsource hδ0 hreg
  set R := Real.sqrt (‖γψ‖ ^ 2 + 2 * 2 * (DpV s hd M hA).ρ φSV ^ 2) + ‖γψ‖
  obtain ⟨θ, hθ, hlowL2⟩ := L2_lower M s hA hC R hε
  filter_upwards [hL2.eventually (gt_mem_nhds hθ)] with n hn t x hx
  by_contra hgap
  rw [not_le] at hgap
  have hvR : ‖γt n - γψ‖ ≤ R := (norm_sub_le _ _).trans (add_le_add_left
    (tilde_norm_le (DpV s hd M hA) (etaV_pos a n) (hmin n) hbψ hgψ hsource) _)
  have hgap' : ε < |evalH s ((γt n - γψ).ofLp t) x| := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, evalH_sub']; exact hgap
  have h1 := hlowL2 (γt n - γψ) hvR t x hx hgap'
  have h2 : ∫ z, ((KV s).ev (γt n - γψ) z) ^ 2 ∂(mV M.obsLaw) =
      ∫ z, ((KV s).ev (γt n) z - (KV s).ev γψ z) ^ 2 ∂(mV M.obsLaw) := by
    simp only [(KV s).ev_sub]
  linarith

end VisitHilbert
end SurvivalDynamics

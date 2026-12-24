import VisitExist
import VisitGamma0
import VisitDischarge

/-!
# The existence clauses of `\ref{prop:bellman-visits}` (OPEN 3)

`BellmanVisits` asks that `\tilde γ` exist for all large `n` and that `\hat γ` exist with probability
tending to one off the empty-risk event. Both follow from `exists_isMinimizer` with the print's
constant weight `γ₀ = c𝟙` (L5078):
* population: `c^⋆ = 1/\P(I_{K-1})`, which lies in `int dom χ`. `\P(I_{K-1}) = \E G_{K-1}` (`risk_eq`)
  is between two values of `G_{K-1} = 1/γ_{\dot ψ,K-1}`, those values lie in `U₀ ⊆ int dom χ`, and
  `int dom χ` is convex (`cstar_mem_interior`);
* sample: `c = 1/\hP I_{K-1} → c^⋆` in probability (`gamma0_consistent`), so `c` lies in a ball around
  `c^⋆` inside `dom χ` with probability tending to one.

The π-regularity binders `hπm`, `hπb`, `hπ1` are inherited from `risk_eq` and `gamma0_consistent`;
they are the pending D items (VisitPiRegular pattern).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace SurvivalDynamics
namespace VisitHilbert

/-- `dom χ` is convex. -/
theorem dom_convex (χ : Dispersion) : Convex ℝ {w | χ.χ w < ⊤} := by
  intro x hx y hy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  show χ.χ (a • x + (1 - a) • y) < ⊤
  simp only [smul_eq_mul]
  exact lt_of_le_of_lt (χ.convex x y a ha (by linarith))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy⟩)

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {hd : Monotone d} {Ω : Type} [MeasurableSpace Ω]

theorem measurableSet_inCube : MeasurableSet {o : Obs k d | InCube o} := by
  have e : {o : Obs k d | InCube o} = ⋂ t, (fun o : Obs k d => o.1 t) ⁻¹' cube (d t) := by
    ext o; simp [InCube]
  rw [e]
  exact MeasurableSet.iInter fun t => ((measurable_pi_apply t).comp measurable_fst)
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

theorem ae_obsLaw_inCube (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π) :
    ∀ᵐ o ∂M.obsLaw, InCube o :=
  (ae_map_iff M.measurable_obs.aemeasurable measurableSet_inCube).mpr
    (ae_of_all _ fun ω t => hA.states_cube t ω)

theorem integral_ind_last (M : VisitModel k d Ω) :
    ∫ o, ind (regB o (Fin.last k)) ∂M.obsLaw = M.P.real {ω | M.I (Fin.last k) ω} := by
  rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable
    (measurable_ind_regB (Fin.last k)).aestronglyMeasurable]
  have : (fun ω => ind (regB (M.obs ω) (Fin.last k))) = {ω | M.I (Fin.last k) ω}.indicator 1 := by
    funext ω; rw [VisitModel.ind_regB_obs_I]; by_cases hI : M.I (Fin.last k) ω <;> simp [hI]
  rw [this, integral_indicator_one (M.measurableSet_I _)]

/-- **`c^⋆ = 1/\P(I_{K-1}) ∈ int dom χ`.** -/
theorem cstar_mem_interior (M : VisitModel k d Ω) {π : VisitFn k d} {χ : Dispersion} {s : ℝ}
    (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) :
    (M.P.real {ω | M.I (Fin.last k) ω})⁻¹ ∈ interior {w | χ.χ w < ⊤} := by
  have := M.prob
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  obtain ⟨U₀, -, hrange, hU, -⟩ := hC.iv_dispersion
  set L := Fin.last k
  set p := M.P.real {ω | M.I L ω} with hp_def
  have hp : 0 < p := (pow_pos hc _).trans_le (risk_lower M hA hπm hπb hπ1 hc hpos)
  set G : Ω → ℝ := fun ω => (trueWeight hd π L (M.Xs L ω))⁻¹ with hG
  have hEG : ∫ ω, G ω ∂M.P = p := (risk_eq M hA hπm hπb).symm
  have hw1 : ∀ ω, 1 ≤ trueWeight hd π L (M.Xs L ω) := fun ω =>
    (trueWeight_range (hd := hd) hc hpos hπ1 L (hA.states_cube_star L ω)).1
  have hGm : Measurable G := ((measurable_trueWeight hd hπm L).comp (M.mXs L)).inv
  have hGi : Integrable G M.P := Integrable.of_bound hGm.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hw1 ω])]
      exact inv_le_one_of_one_le₀ (hw1 ω))
  -- some `ω₁` has `G ω₁ ≥ p`, some `ω₂` has `G ω₂ ≤ p`
  have hstrict : ∀ f : Ω → ℝ, Integrable f M.P → (∀ ω, 0 < f ω) → 0 < ∫ ω, f ω ∂M.P := fun f hf hf0 => by
    rw [integral_pos_iff_support_of_nonneg (fun ω => (hf0 ω).le) hf]
    have : Function.support f = univ := eq_univ_of_forall fun ω => (hf0 ω).ne'
    rw [this, measure_univ]; exact one_pos
  obtain ⟨ω₁, h₁⟩ : ∃ ω, p ≤ G ω := by
    by_contra h
    push Not at h
    have := hstrict (fun ω => p - G ω) ((integrable_const p).sub hGi) fun ω => by linarith [h ω]
    rw [integral_sub (integrable_const p) hGi, integral_const, hEG] at this
    simp at this
  obtain ⟨ω₂, h₂⟩ : ∃ ω, G ω ≤ p := by
    by_contra h
    push Not at h
    have := hstrict (fun ω => G ω - p) (hGi.sub (integrable_const p)) fun ω => by linarith [h ω]
    rw [integral_sub hGi (integrable_const p), integral_const, hEG] at this
    simp at this
  have hmem : ∀ ω, trueWeight hd π L (M.Xs L ω) ∈ interior {w | χ.χ w < ⊤} := fun ω =>
    hU (hrange (mem_iUnion.mpr ⟨L, ⟨_, hA.states_cube_star L ω, rfl⟩⟩))
  have hG0 : ∀ ω, 0 < G ω := fun ω => inv_pos.mpr (by linarith [hw1 ω])
  have hle1 : trueWeight hd π L (M.Xs L ω₁) ≤ p⁻¹ := by
    rw [← inv_inv (trueWeight hd π L (M.Xs L ω₁))]
    exact inv_anti₀ hp h₁
  have hle2 : p⁻¹ ≤ trueWeight hd π L (M.Xs L ω₂) := by
    rw [← inv_inv (trueWeight hd π L (M.Xs L ω₂))]
    exact inv_anti₀ (hG0 ω₂) h₂
  exact (convex_iff_ordConnected.mp (dom_convex χ).interior).out (hmem ω₁) (hmem ω₂) ⟨hle1, hle2⟩

theorem empQ_univ {n : ℕ} (hn : 1 ≤ n) (o : Fin n → Obs k d) : (empQ o univ).toReal = 1 := by
  simp only [empQ, smul_apply, smul_eq_mul]
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (ENNReal.natCast_ne_top n)]
  rfl

theorem etaSeq_pos {a : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < etaSeq a n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

variable {s : ℝ} [Fact (1 / 2 < s)]

-- ---- \ref{lem:bellman-duality} (1), population, in the visits instance ----
/-- **`\tilde γ` exists for every `n ≥ 1`** (a fortiori for all large `n`). -/
theorem pop_exists (M : VisitModel k d Ω) {π : VisitFn k d} {χ : Dispersion} {a : ℝ}
    (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) :
    ∀ᶠ n in atTop, ∃ γ, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (popAvg M.obsLaw) γ := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hη := etaSeq_pos (a := a) hn
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  have hp : 0 < M.P.real {ω | M.I (Fin.last k) ω} :=
    (pow_pos hc _).trans_le (risk_lower M hA hπm hπb hπ1 hc hpos)
  refine exists_isMinimizer s M.obsLaw (ae_obsLaw_inCube M hA) _ _ hη (by positivity) χ
    (M.P.real {ω | M.I (Fin.last k) ω})⁻¹ ?_ ?_
  · rw [integral_ind_last, measure_univ, ENNReal.toReal_one, inv_mul_cancel₀ hp.ne']
  · exact (interior_subset (cstar_mem_interior M hA hC hπm hπb hπ1) : _ < ⊤).ne

-- ---- \ref{lem:bellman-duality} (1), sample, in the visits instance ----
--> on the event $\{\hP I_{K-1} > 0\}$ (whose complement has probability at most $(1 - \underline{\pi}^K)^n$) the constant weight $\gamma_0 \equiv (\hP I_{K-1})^{-1}\mathbf{1}$ calibrates $\mathcal{K} = \operatorname{span}\{\mathbf{1}\}$ and converges in probability to $1/\E[G_{K-1}] \in [\min\griesz, \max\griesz] \subset \mathrm{int}(\mathcal{I})$.
/-- **`\hat γ` exists with probability tending to one off the empty-risk event.** -/
theorem sample_exists (M : VisitModel k d Ω) {π : VisitFn k d} {χ : Dispersion} {a : ℝ}
    (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) :
    Tendsto (fun n => M.sampleLaw n {o | ¬ emptyRisk o ∧
      ¬ ∃ γ, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (sampleAvg o) γ}) atTop (𝓝 0) := by
  set L := Fin.last k
  set p := M.P.real {ω | M.I L ω}
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _
    (cstar_mem_interior M hA hC hπm hπb hπ1)
  set r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : 0 < r' := hr
  have hfar := gamma0_consistent M hA hπm hπb hπ1 r' hr'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfar
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hη := etaSeq_pos (a := a) hn
  have hbad : M.sampleLaw n {o | ∃ i, ¬ InCube (o i)} = 0 := by
    have e : {o : Fin n → Obs k d | ∃ i, ¬ InCube (o i)} =
        ⋃ i, Function.eval i ⁻¹' {x | ¬ InCube x} := by ext; simp
    rw [e]
    exact measure_iUnion_null fun i =>
      Measure.pi_eval_preimage_null _ (ae_iff.mp (ae_obsLaw_inCube M hA))
  calc M.sampleLaw n {o | ¬ emptyRisk o ∧
        ¬ ∃ γ, IsMinimizer s (etaSeq a n) (2 * etaSeq a n) χ (sampleAvg o) γ}
      ≤ M.sampleLaw n ({o | (r' : ℝ≥0∞) ≤ ENNReal.ofReal
          |((sampleAvg o).real (fun x => ind (regB x L)))⁻¹ - p⁻¹|} ∪
          {o | ∃ i, ¬ InCube (o i)}) := by
        refine measure_mono fun o ⟨hne, hnot⟩ => ?_
        by_cases hb : ∃ i, ¬ InCube (o i)
        · exact Or.inr hb
        left
        push Not at hb
        by_contra hfar'
        apply hnot
        set P := (sampleAvg o).real (fun x => ind (regB x L)) with hP
        -- `\hP I_{K-1} > 0`
        obtain ⟨i, hi⟩ : ∃ i, regB (o i) L = true := by
          by_contra h; push Not at h; exact hne fun i => by simpa using h i
        have hPpos : 0 < P := by
          simp only [hP, sampleAvg]
          have h1 : (1 : ℝ) ≤ ∑ j, ind (regB (o j) L) := by
            calc (1 : ℝ) = ind (regB (o i) L) := by simp [ind, hi]
              _ ≤ ∑ j, ind (regB (o j) L) :=
                  Finset.single_le_sum (f := fun j => ind (regB (o j) L))
                    (fun j _ => by unfold ind; split_ifs <;> norm_num) (Finset.mem_univ i)
          have : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
          nlinarith
        -- `P⁻¹` lies in the ball, hence in `dom χ`
        have hclose : |P⁻¹ - p⁻¹| < r := by
          by_contra h
          push Not at h
          apply hfar'
          show ((r' : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal |P⁻¹ - p⁻¹|
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal h
        have hχ : χ.χ P⁻¹ ≠ ⊤ :=
          (interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hclose)) :
            _ < ⊤).ne
        have := isFiniteMeasure_empQ o
        have hint : ∫ x, ind (regB x L) ∂(empQ o) = P := by
          rw [hP, sampleAvg_eq]; rfl
        rw [sampleAvg_eq]
        exact exists_isMinimizer s (empQ o) (ae_empQ hb) _ _ hη (by positivity) χ P⁻¹
          (by rw [empQ_univ hn, hint, inv_mul_cancel₀ hPpos.ne']) hχ
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [hbad, add_zero]

end VisitHilbert
end SurvivalDynamics

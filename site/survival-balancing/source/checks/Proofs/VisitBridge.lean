import CoreRKHS
import VisitHilbert

/-!
# The visits weight problem in the RKHS core (M1e bridge, part 1)

`ι : Γ → VisitFn` reads `g_t` on the cube. `InU` is agreement on the cube with some `ι(g)`
(`inU_iff`). The ridge of `objective` is `(η/2)‖g‖²` (`ridge_iota`), and its dispersion term is
`dispF KV χ (mV Q) g` (`disp_eq`). `mV Q` is the on-risk measure
`m = (k+1)⁻¹ ∑_t law(X_t; R_t = 1)`, pushed to the padded space.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

variable {k : ℕ} {d : Fin (k + 1) → ℕ} (s : ℝ) [Fact (1 / 2 < s)]

/-- `ι(g)_t = g_t` (evaluated on the cube). -/
def iota (g : GammaV s d) : VisitFn k d := fun t x => evalH s (g.ofLp t) x

theorem mixNorm_iota (g : GammaV s d) (t : Fin (k + 1)) :
    mixNorm s (d t) (iota s g t) = ENNReal.ofReal ‖g.ofLp t‖ :=
  mixNorm_eq_norm s (g.ofLp t) _ fun _ _ => rfl

theorem inU_iota (g : GammaV s d) : InU s d (iota s g) := fun t => by
  rw [mixNorm_iota]; exact ENNReal.ofReal_lt_top

/-- `f ∈ ⊕_t U_{s,t}` iff `f` agrees on the cube with `ι(g)` for some `g ∈ Γ`. -/
theorem inU_iff (f : VisitFn k d) :
    InU s d f ↔ ∃ g : GammaV s d, ∀ t, ∀ x ∈ cube (d t), f t x = iota s g t x := by
  constructor
  · intro h
    choose g hg using fun t => (mixNorm_lt_top_iff s (f t)).mp (h t)
    exact ⟨WithLp.toLp 2 g, fun t x hx => hg t x hx⟩
  · rintro ⟨g, hg⟩ t
    rw [mixNorm_eq_norm s (g.ofLp t) (f t) (hg t)]
    exact ENNReal.ofReal_lt_top

-- ---- \ref{prop:bellman-visits} (the regularizer) ----
--> $J_\Gamma(\gamma) = \frac{\eta_\Gamma}{2}\sum_{t=0}^{K-1}\|\gamma_t\|_{U_{s,t}}^2$
/-- The ridge of `objective` at `ι(g)` is `(η/2)‖g‖²_Γ`. -/
theorem ridge_iota (ηA : ℝ) (hηA : 0 ≤ ηA) (g : GammaV s d) :
    ENNReal.ofReal (ηA / 2) * ∑ t, mixNorm s (d t) (iota s g t) ^ 2 =
      ENNReal.ofReal (ηA / 2 * ‖g‖ ^ 2) := by
  simp_rw [mixNorm_iota, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity), PiLp.norm_sq_eq_of_L2]

/-! ## The on-risk measure and dispersion -/

/-- The state of visit `t`, in the padded space. -/
def stateZ (t : Fin (k + 1)) (o : Obs k d) : ZV d := (padState t (o.1 t), (t : ℕ))

theorem measurable_stateZ (t : Fin (k + 1)) : Measurable (stateZ (d := d) t) := by
  refine Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_const
  by_cases h : (j : ℕ) < d t
  · have e : (fun c : Obs k d => padState t (c.1 t) j) = fun c => c.1 t ⟨j, h⟩ := by
      funext c; simp [padState, h]
    rw [e]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply t).comp measurable_fst)
  · have e : (fun c : Obs k d => padState t (c.1 t) j) = fun _ => 0 := by
      funext c; simp [padState, h]
    rw [e]
    exact measurable_const

theorem measurableSet_regB (t : Fin (k + 1)) : MeasurableSet {o : Obs k d | regB o t = true} := by
  have e : {o : Obs k d | regB o t = true} = ⋂ j ∈ {j : Fin (k + 1) | j ≤ t}, {o | o.2.1 j = true} := by
    ext o; simp [regB]
  rw [e]
  refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
  have hm : Measurable fun o : Obs k d => o.2.1 j :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  exact hm (measurableSet_singleton true)

/-- **The on-risk measure** `m = (k+1)⁻¹ ∑_t law(X_t; R_t = 1)` on the padded space. -/
def mV (Q : Measure (Obs k d)) : Measure (ZV d) :=
  ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ t, (Q.restrict {o | regB o t = true}).map (stateZ t)

theorem isFiniteMeasure_mV (Q : Measure (Obs k d)) [IsFiniteMeasure Q] :
    IsFiniteMeasure (mV Q) := by
  constructor
  simp only [mV, smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity)) ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.mpr fun t _ => ?_
  rw [Measure.map_apply (measurable_stateZ t) MeasurableSet.univ, preimage_univ]
  exact measure_lt_top _ _

/-- **The dispersion term of `objective` at `ι(g)` is `F(g) = ∫χ(g)dm`.** -/
theorem disp_eq (Q : Measure (Obs k d)) (hQ : ∀ᵐ o ∂Q, ∀ t, o.1 t ∈ cube (d t))
    (χ : Dispersion) (g : GammaV s d) :
    ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ t, ∫⁻ o, (if regB o t then χ.χ (iota s g t (o.1 t)) else 0) ∂Q =
      dispF (KV s) χ (mV Q) g := by
  have hm : Measurable fun z => χ.χ ((KV s).ev g z) := χ.closed.measurable.comp ((KV s).meas g)
  simp only [dispF, mV]
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lintegral_map hm (measurable_stateZ t), ← lintegral_indicator (measurableSet_regB t)]
  refine lintegral_congr_ae (hQ.mono fun o ho => ?_)
  by_cases hr : regB o t = true
  · simp only [hr, ↓reduceIte]
    rw [indicator_of_mem (show o ∈ {o : Obs k d | regB o t = true} from hr)]
    show χ.χ (evalH s (g.ofLp t) (o.1 t)) = χ.χ ((KV s).ev g (padState t (o.1 t), (t : ℕ)))
    rw [ev_KV_pad s g t (ho t)]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    rw [indicator_of_notMem (show o ∉ {o : Obs k d | regB o t = true} from hr)]

end VisitHilbert
end SurvivalDynamics

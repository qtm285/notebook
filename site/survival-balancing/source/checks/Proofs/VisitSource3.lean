import VisitSource2
import CoreChiNear
import VisitA2

/-!
# E1: `γ_{\dotψ}`'s neighbourhood, the subgradient, and the source condition in core terms

* `evKV_mem_range`: every value `ev γ_{\dotψ} z` lies in `K = ⋃_t γ_{\dotψ,t}([0,1]^{d_t})`, which is
  compact and inside `U₀`;
* `chiNear_psi`: `ChiNear χ U₁` on a thickening `U₁` of `K` (condition (iv)), and a tube of
  `γ_{\dotψ}` inside `U₁`;
* `source_condition`: `∃ g_ψ ∈ ∂F(γ_{\dotψ})`, `L_\P φ^⋆ = g_ψ` (`hsource` of `bellman_balancing_print`).
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

variable (s : ℝ) [Fact (1 / 2 < s)] {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- `ev γ (x, n) = γ_t(clamp_t x)`, `t = slotOf n`. -/
theorem ev_KV (γ : GammaV s d) (x : Fin (Dmax d) → ℝ) (n : ℕ) :
    (KV s).ev γ (x, n) = evalH s (γ.ofLp (slotOf k n)) (clampState (slotOf k n) x) := by
  show ⟪γ, featV s (x, n)⟫_ℝ = _
  rw [inner_featV, inner_kH s (clampState_mem _ _)]

variable (hd : Monotone d)

/-- The range of `γ_{\dotψ}` over all visits. -/
def rangePsi (π : VisitFn k d) : Set ℝ := ⋃ t, trueWeight hd π t '' cube (d t)

theorem evKV_mem_range {π : VisitFn k d} (hπ : InU s d π) {πlow : ℝ} (hlow0 : 0 < πlow)
    (hlow : ∀ t, ∀ x ∈ cube (d t), πlow ≤ π t x) (z : ZV d) :
    (KV s).ev (gammaPsiV s hd hπ hlow0 hlow) z ∈ rangePsi hd π := by
  obtain ⟨x, n⟩ := z
  rw [ev_KV]
  refine mem_iUnion.mpr ⟨slotOf k n, clampState (slotOf k n) x, clampState_mem _ _, ?_⟩
  exact iota_gammaPsiV s hd hπ hlow0 hlow _ _ (clampState_mem _ _)

theorem isCompact_rangePsi {π : VisitFn k d} (hπ : InU s d π) {πlow : ℝ} (hlow0 : 0 < πlow)
    (hlow : ∀ t, ∀ x ∈ cube (d t), πlow ≤ π t x) : IsCompact (rangePsi hd π) := by
  refine isCompact_iUnion fun t => ?_
  have e : trueWeight hd π t '' cube (d t) =
      evalH s ((gammaPsiV s hd hπ hlow0 hlow).ofLp t) '' cube (d t) :=
    image_congr fun x hx => iota_gammaPsiV s hd hπ hlow0 hlow t x hx
  rw [e]
  exact (isCompact_cube _).image (continuous_evalH s _)

variable {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω) {π : VisitFn k d} {χ : Dispersion}

/-- **`ChiNear` around the range of `γ_{\dotψ}`, with a tube of `γ_{\dotψ}` inside it.** -/
theorem chiNear_psi (hC : VisitConditions s M hd π χ) {πlow : ℝ} (hlow0 : 0 < πlow)
    (hlow : ∀ t, ∀ x ∈ cube (d t), πlow ≤ π t x) :
    ∃ U₁ : Set ℝ, ∃ c C L : ℝ, ChiNear χ U₁ c C L ∧ ∃ δ₀ > 0,
      ∀ z x, |x - (KV s).ev (gammaPsiV s hd hC.i_smooth hlow0 hlow) z| ≤ δ₀ → x ∈ U₁ := by
  obtain ⟨U₀, hU, hrange, hUdom, hdiff, han, hpos⟩ := hC.iv_dispersion
  obtain ⟨δ, hδ, c, C, L, hχ⟩ := chiNear_of_analytic χ hU
    (hUdom.trans interior_subset) hdiff han hpos
    (isCompact_rangePsi s hd hC.i_smooth hlow0 hlow) hrange
  refine ⟨_, c, C, L, hχ, δ / 2, by positivity, fun z x hx => ?_⟩
  refine mem_thickening_iff.mpr ⟨_, evKV_mem_range s hd hC.i_smooth hlow0 hlow z, ?_⟩
  rw [Real.dist_eq]; linarith

theorem measurable_Fint (h g : GammaV s d) : Measurable (Fint s h g (k := k)) :=
  Finset.measurable_sum _ fun t _ => (measurable_iota_state s g t).mul (measurable_wV s h t)

-- ---- \ref{thm:bellman-balancing} (score source condition, at visits) ----
--> assume $\griesz \in \operatorname{dom}(\Psi_{\mathcal{A}})$, the score source condition
/-- **The source condition in core terms**: some `g_ψ ∈ ∂F(γ_{\dotψ})` equals `L_\P φ^⋆`, with
`φ^⋆ ∈ Γ` the backward-recursion solution of `\mathcal Bφ^⋆ = \dotχ(γ_{\dotψ})`. -/
theorem source_condition (hA : VisitAssumptions M hd π) (hW : WirthHFC)
    (hC : VisitConditions s M hd π χ) (hπm : ∀ t, Measurable (π t)) {πlow : ℝ} (hlow0 : 0 < πlow)
    (hlow : ∀ t, ∀ x ∈ cube (d t), πlow ≤ π t x) :
    ∃ U₁ : Set ℝ, ∃ c C L : ℝ, ChiNear χ U₁ c C L ∧ ∃ φSV gψ : GammaV s d,
      IsSubgrad (dispF (KV s) χ (mV M.obsLaw)) (gammaPsiV s hd hC.i_smooth hlow0 hlow) gψ ∧
      (DualV s M.obsLaw (ae_obsLaw_inCube M hA)).L φSV = gψ ∧
      EqOnCube (phiS s hd M hC) (iota s φSV) := by
  have := isFiniteMeasure_mV M.obsLaw
  set γψ := gammaPsiV s hd hC.i_smooth hlow0 hlow
  obtain ⟨U₁, c, C, L, hχ, δ₀, hδ0, hreg⟩ := chiNear_psi s hd M hC hlow0 hlow
  obtain ⟨gψ, hsub, hform⟩ := exists_isSubgrad_dispF (KV s) hχ (mV M.obsLaw) hδ0 hreg
  choose gφ hgφ using fun t => (mixNorm_lt_top_iff s _).mp (phiS_inU s hd M hW hC t)
  set φSV : GammaV s d := WithLp.toLp 2 gφ
  have hφSV : EqOnCube (phiS s hd M hC) (iota s φSV) := fun t x hx => hgφ t x hx
  refine ⟨U₁, c, C, L, hχ, φSV, gψ, hsub, ?_, hφSV⟩
  -- the derivative is bounded on the (compact) range of `γ_{\dotψ}`
  obtain ⟨B, hB⟩ := (isCompact_rangePsi s hd hC.i_smooth hlow0 hlow).exists_bound_of_continuousOn
    (hχ.diff'.continuousOn.mono fun w hw => by
      obtain ⟨t, x, hx, rfl⟩ := mem_iUnion.mp hw
      have := hreg (padState t x, (t : ℕ)) (trueWeight hd π t x) (by
        have e := iota_gammaPsiV s hd hC.i_smooth hlow0 hlow t x hx
        rw [ev_KV_pad s _ t hx]
        show |trueWeight hd π t x - iota s _ t x| ≤ δ₀
        rw [← e, sub_self, abs_zero]; exact hδ0.le)
      exact this)
  refine ext_inner_left ℝ fun δ => ?_
  show ⟪δ, LV s M.obsLaw (ae_obsLaw_inCube M hA) φSV⟫_ℝ = _
  rw [inner_LV, real_inner_comm, hform δ]
  -- left side: the score identity
  have hL : ∫ o, Fint s φSV δ o ∂M.obsLaw = mInner M (iota s δ) (bPsi hd π χ) := by
    rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable
      (measurable_Fint s φSV δ).aestronglyMeasurable, ← score_identity s hd M hA hW hC hπm δ]
    congr 1; funext ω
    simp only [Fint, wV, lamTerm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hX : ∀ t', (M.obs ω).1 t' ∈ cube (d t') := fun t' => hA.states_cube t' ω
    have hn : nextVal (iota s φSV) (M.obs ω) t = nextVal (phiS s hd M hC) (M.obs ω) t := by
      unfold nextVal; split_ifs
      · exact (hφSV _ _ (hX _)).symm
      · rfl
    rw [hn, ← hφSV t _ (hX t)]
    ring
  -- right side: slots of `m`
  have hfm : Measurable fun z => deriv χ.real ((KV s).ev γψ z) * (KV s).ev δ z :=
    ((measurable_deriv _).comp ((KV s).meas γψ)).mul ((KV s).meas δ)
  have hfb : ∀ z, |deriv χ.real ((KV s).ev γψ z) * (KV s).ev δ z| ≤ B * ((KV (d := d) s).κ * ‖δ‖) :=
    fun z => by
      rw [abs_mul]
      have h1 : |deriv χ.real ((KV s).ev γψ z)| ≤ B := by
        have := hB _ (evKV_mem_range s hd hC.i_smooth hlow0 hlow z)
        rwa [Real.norm_eq_abs] at this
      exact mul_le_mul h1 ((KV s).abs_ev_le δ z) (abs_nonneg _) ((abs_nonneg _).trans h1)
  rw [integral_mV M.obsLaw hfm hfb, hL, mInner]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  have hmt : Measurable fun o : Obs k d => ind (regB o t) *
      (deriv χ.real ((KV s).ev γψ (stateZ t o)) * (KV s).ev δ (stateZ t o)) :=
    (measurable_ind_regB t).mul (hfm.comp (measurable_stateZ t))
  rw [VisitModel.obsLaw, integral_map M.measurable_obs.aemeasurable hmt.aestronglyMeasurable,
    ← integral_indicator (M.measurableSet_I t)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hX := hA.states_cube t ω
  show ind (regB (M.obs ω) t) * (deriv χ.real ((KV s).ev γψ (padState t (M.X t ω), (t : ℕ))) *
    (KV s).ev δ (padState t (M.X t ω), (t : ℕ))) = _
  have e : evalH s (γψ.ofLp t) (M.X t ω) = trueWeight hd π t (M.X t ω) :=
    (iota_gammaPsiV s hd hC.i_smooth hlow0 hlow t _ hX).symm
  rw [ev_KV_pad s _ t hX, ev_KV_pad s _ t hX, e, VisitModel.ind_regB_obs_I]
  by_cases hI : M.I t ω
  · simp [indicator, hI, bPsi, iota]; ring
  · simp [indicator, hI]

end VisitHilbert
end SurvivalDynamics

import CoreBalancingL2

/-!
# The sup-norm clause of `\ref{thm:bellman-balancing}`(3)

Printed at `9b90e58`:
`\|\hgamma - \griesz\|_{\infty,\operatorname{supp}(m)} = o_p(1)` whenever bounded `Γ`-balls are
precompact in sup norm on `supp(m)`.

`supp(m)` is Mathlib's `Measure.support`. The setting is the print's: `Z` a separable metric space
with its Borel σ-algebra (hereditarily Lindelöf by second countability, so `m(supp(m)ᶜ) = 0`). The print's route (`lem:bellman-offset`(3), Fatou with strict
convexity at the values of `γ_{\dotψ}`) is replaced by a shorter one through the `L_2(m)` limit
already proved: every sup-norm subsequential limit of `\tildeγ_n` is continuous on `supp(m)` and
`L_2(m)`-equal to `γ_{\dotψ}`, hence equal to it on `supp(m)`. In the RKHS instance
`‖\hatγ − \tildeγ‖_∞ ≤ κ‖\hatγ − \tildeγ‖_Γ`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace SurvivalDynamics

/-- If `X ≤ Y + c_n` with `c_n → 0` and `Y = o_p(1)`, then `X = o_p(1)` (`[0,∞]`-valued). -/
theorem vanishes_of_le_add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hle : ∀ n ω, X n ω ≤ Y n ω + c n) (hc : Tendsto c atTop (𝓝 0))
    (hY : VanishesInProb P Y) : VanishesInProb P X := by
  intro ε hε
  have hε2 : (0 : ℝ≥0) < ε / 2 := half_pos hε
  have hcε : ∀ᶠ n in atTop, c n < ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
    hc.eventually (gt_mem_nhds (by exact_mod_cast hε2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY (ε / 2) hε2)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hcε] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra h
  rw [not_le] at h
  have : X n ω < ((ε : ℝ≥0) : ℝ≥0∞) :=
    calc X n ω ≤ Y n ω + c n := hle n ω
      _ < ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.add_lt_add h hn
      _ = ((ε : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_halves]
  exact absurd hω (not_le.mpr this)

/-- A point of `supp(μ)` has every neighbourhood of positive measure. -/
theorem pos_of_mem_support {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
    {z : Z} (hz : z ∈ μ.support) {U : Set Z} (hU : U ∈ 𝓝 z) : 0 < μ U := by
  rw [Measure.mem_support_iff] at hz
  obtain ⟨u, hu, hsub⟩ := (hz.and_eventually (eventually_smallSets_subset.mpr hU)).exists
  exact hu.trans_le (measure_mono hsub)

/-- If `f_k → f` uniformly on `supp(μ)`, `f` and `g` are continuous on `supp(μ)`, and
`∫(f_k − g)²dμ → 0`, then `f = g` on `supp(μ)`. -/
theorem eqOn_support_of_L2 {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [HereditarilyLindelofSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {fs : ℕ → Z → ℝ} {f g : Z → ℝ}
    (hu : TendstoUniformlyOn fs f atTop μ.support)
    (hf : ContinuousOn f μ.support) (hg : ContinuousOn g μ.support)
    (hint : ∀ k, Integrable (fun z => (fs k z - g z) ^ 2) μ)
    (hL2 : Tendsto (fun k => ∫ z, (fs k z - g z) ^ 2 ∂μ) atTop (𝓝 0)) :
    EqOn f g μ.support := by
  intro z0 hz0
  by_contra hne
  set ε := |f z0 - g z0| / 3 with hε_def
  have hε : 0 < ε := by
    have := abs_pos.mpr (sub_ne_zero.mpr hne); simp only [hε_def]; positivity
  -- an open `V ∋ z0` with `|f − g| > 2ε` on `V ∩ supp(μ)`
  have hmem : {y : ℝ | 2 * ε < |y|} ∈ 𝓝 (f z0 - g z0) :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds (by
      show 2 * ε < |f z0 - g z0|; rw [hε_def]; linarith)
  obtain ⟨V, hVo, hzV, hV⟩ := mem_nhdsWithin.mp ((hf.sub hg) z0 hz0 hmem)
  have hVm : MeasurableSet V := hVo.measurableSet
  have hμV : 0 < μ V := pos_of_mem_support hz0 (hVo.mem_nhds hzV)
  have hev : ∀ᶠ k in atTop, ∀ z ∈ μ.support, dist (f z) (fs k z) < ε :=
    (Metric.tendstoUniformlyOn_iff.mp hu) ε hε
  -- for large `k`, `∫(f_k − g)² ≥ ε²μ(V)`
  have hlow : ∀ᶠ k in atTop,
      ∫ z, V.indicator (fun _ => ε ^ 2) z ∂μ ≤ ∫ z, (fs k z - g z) ^ 2 ∂μ := by
    filter_upwards [hev] with k hk
    refine integral_mono_ae ((integrable_const _).indicator hVm) (hint k) ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz
    by_cases hzV' : z ∈ V
    · rw [indicator_of_mem hzV']
      have h1 : 2 * ε < |f z - g z| := hV ⟨hzV', hz⟩
      have h2 : |f z - fs k z| < ε := by rw [← Real.dist_eq]; exact hk z hz
      have h3 : ε ≤ |fs k z - g z| := by
        have := abs_sub_le (f z) (fs k z) (g z)
        linarith
      rw [← sq_abs (fs k z - g z)]
      exact pow_le_pow_left₀ hε.le h3 2
    · rw [indicator_of_notMem hzV']; exact sq_nonneg _
  have hpos : 0 < ∫ z, V.indicator (fun _ => ε ^ 2) z ∂μ := by
    rw [integral_indicator_const _ hVm, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hμV.ne' (measure_ne_top μ V)) (by positivity)
  have := ge_of_tendsto hL2 hlow
  linarith

open MeasureTheory in
/-- **The population limit in sup norm**: `\sup_{supp(m)}|\tildeγ_n − γ_{\dotψ}| → 0` when bounded
`Γ`-balls are precompact in sup norm on `supp(m)`. -/
theorem tilde_sup_tendsto {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]
    {Z : Type*} [MetricSpace Z] [TopologicalSpace.SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ)
    (Dp : DualData 𝒜 𝒮) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hη0 : Tendsto η atTop (𝓝 0))
    (γt : ℕ → 𝒜) {γψ gψ : 𝒜} {φstar : 𝒮}
    (hmin : ∀ n γ, Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) (γt n) ≤
      Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) γ)
    (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad (dispF K χ μ) γψ gψ) (hsource : Dp.L φstar = gψ)
    (hrange : IsCompact (range fun z => K.ev γψ z)) (hsub : (range fun z => K.ev γψ z) ⊆ U₀)
    (hcontΓ : ∀ γ : 𝒜, ContinuousOn (K.ev γ) μ.support)
    (hpre : ∀ (γs : ℕ → 𝒜) (C : ℝ), (∀ k, ‖γs k‖ ≤ C) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ f : Z → ℝ, TendstoUniformlyOn (fun k => K.ev (γs (φ k))) f atTop μ.support) :
    Tendsto (fun n => ⨆ z ∈ μ.support, ENNReal.ofReal |K.ev (γt n) z - K.ev γψ z|) atTop (𝓝 0) := by
  obtain ⟨δ₀, hδ0, hreg⟩ := tube_of_compact_range K hχ.isOpen hrange hsub
  have hL2 := tilde_L2_tendsto K hχ Dp η hη hη0 γt hmin hbψ hgψ hsource hδ0 hreg
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, f, hu⟩ := hpre (fun k => γt (ns k)) _
    (fun k => tilde_norm_le Dp (hη (ns k)) (hmin (ns k)) hbψ hgψ hsource)
  have hnsφ : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hfc : ContinuousOn f μ.support :=
    hu.continuousOn (Frequently.of_forall fun k => hcontΓ _)
  have heq : EqOn f (K.ev γψ) μ.support :=
    eqOn_support_of_L2 hu hfc (hcontΓ γψ) (fun k => ev_sub_sq_integrable K _ _) (hL2.comp hnsφ)
  refine ⟨φ, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) r hr0] with k hk
  refine iSup₂_le fun z hz => le_trans (ENNReal.ofReal_le_ofReal ?_) hrε
  have := hk z hz
  rw [Real.dist_eq, heq hz, abs_sub_comm] at this
  exact this.le

-- ---- \ref{thm:bellman-balancing} (3), fourth clause, at 9b90e58 ----
--> and $\|\hgamma - \griesz\|_{\infty,\operatorname{supp}(m)} = o_p(1)$ whenever bounded $\Gamma$-balls are precompact in sup norm on $\operatorname{supp}(m)$.
/-- **`‖\hatγ − γ_{\dotψ}‖_{∞,supp(m)} = o_p(1)`** in the RKHS instance, under sup-norm
precompactness of bounded `Γ`-balls on `supp(m)`, from the first clause of (3). -/
theorem balancing_three_sup {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]
    {Z : Type*} [MetricSpace Z] [TopologicalSpace.SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ)
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {Ps : (n : ℕ) → Measure (Ωs n)}
    (Dp : DualData 𝒜 𝒮) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hη0 : Tendsto η atTop (𝓝 0))
    (γt : ℕ → 𝒜) (γhat : (n : ℕ) → Ωs n → 𝒜) {γψ gψ : 𝒜} {φstar : 𝒮}
    (hmin : ∀ n γ, Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) (γt n) ≤
      Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) γ)
    (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad (dispF K χ μ) γψ gψ) (hsource : Dp.L φstar = gψ)
    (hrange : IsCompact (range fun z => K.ev γψ z)) (hsub : (range fun z => K.ev γψ z) ⊆ U₀)
    (hcontΓ : ∀ γ : 𝒜, ContinuousOn (K.ev γ) μ.support)
    (hpre : ∀ (γs : ℕ → 𝒜) (C : ℝ), (∀ k, ‖γs k‖ ≤ C) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ f : Z → ℝ, TendstoUniformlyOn (fun k => K.ev (γs (φ k))) f atTop μ.support)
    (h3 : VanishesInProb Ps fun n ω => ENNReal.ofReal ‖γhat n ω - γt n‖) :
    VanishesInProb Ps fun n ω =>
      ⨆ z ∈ μ.support, ENNReal.ofReal |K.ev (γhat n ω) z - K.ev γψ z| := by
  have hpop := tilde_sup_tendsto K hχ Dp η hη hη0 γt hmin hbψ hgψ hsource hrange hsub
    hcontΓ hpre
  have hY : VanishesInProb Ps fun n ω => ENNReal.ofReal (K.κ * ‖γhat n ω - γt n‖) :=
    vanishes_of_le (X := fun n ω => K.κ * ‖γhat n ω - γt n‖) (c := fun _ => 0) K.kappa_pos.le
      (Eventually.of_forall fun n ω => by rw [add_zero]) tendsto_const_nhds h3
  refine vanishes_of_le_add (fun n ω => iSup₂_le fun z hz => ?_) hpop hY
  have h1 : |K.ev (γhat n ω) z - K.ev γψ z| ≤
      K.κ * ‖γhat n ω - γt n‖ + |K.ev (γt n) z - K.ev γψ z| := by
    have hk := K.abs_ev_le (γhat n ω - γt n) z
    rw [K.ev_sub] at hk
    have := abs_sub_le (K.ev (γhat n ω) z) (K.ev (γt n) z) (K.ev γψ z)
    linarith
  calc ENNReal.ofReal |K.ev (γhat n ω) z - K.ev γψ z|
      ≤ ENNReal.ofReal (K.κ * ‖γhat n ω - γt n‖ + |K.ev (γt n) z - K.ev γψ z|) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (K.κ * ‖γhat n ω - γt n‖) + ENNReal.ofReal |K.ev (γt n) z - K.ev γψ z| :=
        ENNReal.ofReal_add (mul_nonneg K.kappa_pos.le (norm_nonneg _)) (abs_nonneg _)
    _ ≤ _ := add_le_add_right (le_iSup₂ (f := fun z (_ : z ∈ μ.support) =>
        ENNReal.ofReal |K.ev (γt n) z - K.ev γψ z|) z hz) _

end SurvivalDynamics

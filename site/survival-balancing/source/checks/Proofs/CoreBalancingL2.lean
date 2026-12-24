import CoreStrongConv
import CoreBalancingAsymp
import CoreRetargetOffset

/-!
# The `L_2(m)` clause of `\ref{thm:bellman-balancing}`(3)

Printed at `9b90e58`:
`\|\hgamma - \griesz\|_{L_2(m)} = o_p(1)`, under "$\tilde\gamma(\operatorname{supp}(m))$ eventually
inside a compact subset of $U_0$".

RKHS instance: `F = dispF K χ μ`, where `μ` is the on-risk measure `m` (so `D_F` is unweighted
relative to `m`).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace SurvivalDynamics

/-- If `X ≤ AY + c_n` eventually, with `A ≥ 0`, `c_n → 0` and `Y = o_p(1)`, then `X = o_p(1)`. -/
theorem vanishes_of_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → ℝ} {c : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hle : ∀ᶠ n in atTop, ∀ ω, X n ω ≤ A * Y n ω + c n) (hc : Tendsto c atTop (𝓝 0))
    (hY : VanishesInProb P fun n ω => ENNReal.ofReal (Y n ω)) :
    VanishesInProb P fun n ω => ENNReal.ofReal (X n ω) := by
  intro ε hε
  have hε' : (0 : ℝ) < ε := hε
  set ε' : ℝ≥0 := ⟨(ε : ℝ) / (2 * (A + 1)), by positivity⟩ with hε'_def
  have hε'0 : 0 < ε' := by
    show (0 : ℝ) < (ε : ℝ) / (2 * (A + 1)); positivity
  have hcε : ∀ᶠ n in atTop, c n < (ε : ℝ) / 2 := hc.eventually (gt_mem_nhds (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε' hε'0)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hle, hcε] with n hn hcn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hX : (ε : ℝ) ≤ X n ω := by
    by_contra h
    rw [not_le] at h
    have := (ENNReal.ofReal_lt_ofReal_iff hε').mpr h
    rw [ENNReal.ofReal_coe_nnreal] at this
    exact absurd hω (not_le.mpr this)
  have hY' : (ε : ℝ) / (2 * (A + 1)) ≤ Y n ω := by
    by_contra h
    rw [not_le] at h
    have h1 : A * Y n ω ≤ A * ((ε : ℝ) / (2 * (A + 1))) := mul_le_mul_of_nonneg_left h.le hA
    have h2 : A * ((ε : ℝ) / (2 * (A + 1))) < (ε : ℝ) / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have := hn ω
    linarith
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hY'

section Population

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]

/-- `population_bounds` at the printed instance (bias `2η`, ridge `η`):
`‖\tildeγ‖ ≤ √(‖γ_{\dotψ}‖² + 4ρ(φ^⋆)²)`. -/
theorem tilde_norm_le {F : 𝒜 → ℝ≥0∞} (Dp : DualData 𝒜 𝒮) {η : ℝ} (hη : 0 < η)
    {γt γψ gψ : 𝒜} {φstar : 𝒮}
    (hmin : ∀ γ, Dp.primal (withRidge F η) (2 * η) γt ≤ Dp.primal (withRidge F η) (2 * η) γ)
    (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad F γψ gψ) (hsource : Dp.L φstar = gψ) :
    ‖γt‖ ≤ Real.sqrt (‖γψ‖ ^ 2 + 2 * 2 * Dp.ρ φstar ^ 2) := by
  obtain ⟨-, -, -, h⟩ := population_bounds (Dp := Dp) (F := F)
    (by positivity : 0 < 2 * η) hη (by linarith) hmin hgψ.1 hbψ hgψ hsource
  have e : 2 * η / η = 2 := by rw [mul_div_assoc, div_self hη.ne', mul_one]
  rw [e] at h
  have := Real.abs_le_sqrt h
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- `bellman_offset_three_print` at `η_Γ = η`, `Ψ = ½‖·‖²`:
`D_F(\tildeγ, γ_{\dotψ}) ≤ η(½‖γ_{\dotψ}‖² + 2ρ(φ^⋆)²)`. -/
theorem tilde_DF_le {F : 𝒜 → ℝ≥0∞} (Dp : DualData 𝒜 𝒮) {η : ℝ} (hη : 0 < η)
    {γt γψ gψ : 𝒜} {φstar : 𝒮}
    (hmin : ∀ γ, Dp.primal (withRidge F η) (2 * η) γt ≤ Dp.primal (withRidge F η) (2 * η) γ)
    (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad F γψ gψ) (hsource : Dp.L φstar = gψ) :
    bregman (fun γ => (F γ).toReal) gψ γt γψ ≤ η * (1 / 2 * ‖γψ‖ ^ 2 + 2 * Dp.ρ φstar ^ 2) := by
  have hmin' : Dp.primal (fun γ => F γ + ENNReal.ofReal η * ENNReal.ofReal (1 / 2 * ‖γ‖ ^ 2))
      (2 * η) γt ≤
      Dp.primal (fun γ => F γ + ENNReal.ofReal η * ENNReal.ofReal (1 / 2 * ‖γ‖ ^ 2)) (2 * η) γψ := by
    rw [← withRidge_eq _ hη.le]; exact hmin γψ
  have h := bellman_offset_three_print (Dp := Dp) (F := F)
    (Ψ := fun γ => ENNReal.ofReal (1 / 2 * ‖γ‖ ^ 2)) hη hη hmin' hgψ.1
    ENNReal.ofReal_ne_top hbψ hgψ hsource
  simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖γt‖ ^ 2),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * ‖γψ‖ ^ 2)] at h
  have h1 : 0 ≤ η * (1 / 2 * ‖γt‖ ^ 2) := by positivity
  have h2 : 0 ≤ (Dp.bias γt).toReal ^ 2 / (8 * η) := by positivity
  nlinarith

omit [CompleteSpace 𝒜] in
/-- `F(\tildeγ) < ∞`: `F(\tildeγ) ≤ \mathrm{primal}(\tildeγ) ≤ \mathrm{primal}(γ_{\dotψ}) < ∞`. -/
theorem dispF_tilde_ne_top {F : 𝒜 → ℝ≥0∞} (Dp : DualData 𝒜 𝒮) {η : ℝ}
    {γt γψ gψ : 𝒜}
    (hmin : ∀ γ, Dp.primal (withRidge F η) (2 * η) γt ≤ Dp.primal (withRidge F η) (2 * η) γ)
    (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad F γψ gψ) : F γt ≠ ⊤ := by
  have h1 : Dp.primal (withRidge F η) (2 * η) γψ ≠ ⊤ := by
    simp only [DualData.primal, hbψ, withRidge]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hgψ.1, ENNReal.ofReal_ne_top⟩, ?_⟩
    simp
  obtain ⟨hΦ, -⟩ := Dp.primal_ne_top (ne_top_of_le_ne_top h1 (hmin γψ))
  exact ne_top_of_le_ne_top hΦ le_self_add

end Population

-- ---- \ref{thm:bellman-balancing} (3), second clause, at 9b90e58 ----
--> (3) $\|\hgamma - \tilde\gamma\|_\Gamma = o_p(1)$, $\|\hgamma - \griesz\|_{L_2(m)} = o_p(1)$,
--> and $\tilde\gamma(\operatorname{supp}(m))$ eventually inside a compact subset of $U_0$
/-- **`‖\hatγ − γ_{\dotψ}‖_{L_2(m)} = o_p(1)`** in the RKHS instance, from the first clause of (3)
(`‖\hatγ − \tildeγ‖_Γ = o_p(1)`, the conclusion of `bellman_balancing_print`) and the offset bound
`D_F(\tildeγ_n, γ_{\dotψ}) ≤ η_n(½‖γ_{\dotψ}‖² + 2ρ(φ^⋆)²)` (`bellman_offset_three_print`). -/
theorem balancing_three_L2 {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ)
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {Ps : (n : ℕ) → Measure (Ωs n)}
    (Dp : DualData 𝒜 𝒮) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hη0 : Tendsto η atTop (𝓝 0))
    (γt : ℕ → 𝒜) (γhat : (n : ℕ) → Ωs n → 𝒜) {γψ gψ : 𝒜} {φstar : 𝒮}
    (hmin : ∀ n γ, Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) (γt n) ≤
      Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) γ)
    (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad (dispF K χ μ) γψ gψ) (hsource : Dp.L φstar = gψ)
    {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hreg : ∀ z x, |x - K.ev γψ z| ≤ δ₀ → x ∈ U₀)
    {S : Set ℝ} (hS : IsCompact S) (hSU : S ⊆ U₀) (hγtS : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, K.ev (γt n) z ∈ S)
    (h3 : VanishesInProb Ps fun n ω => ENNReal.ofReal ‖γhat n ω - γt n‖) :
    VanishesInProb Ps fun n ω =>
      ENNReal.ofReal (Real.sqrt (∫ z, (K.ev (γhat n ω) z - K.ev γψ z) ^ 2 ∂μ)) := by
  set ρ2 := Dp.ρ φstar ^ 2
  set Rt := Real.sqrt (‖γψ‖ ^ 2 + 2 * 2 * ρ2)
  set Dc := max δ₀ (K.κ * (Rt + ‖γψ‖))
  have hDc : 0 < Dc := lt_of_lt_of_le hδ0 (le_max_left _ _)
  have hcχ := hχ.cpos
  set B0 := 1 / 2 * ‖γψ‖ ^ 2 + 2 * ρ2
  have hB0 : 0 ≤ B0 := by simp only [B0, ρ2]; positivity
  set Cc := 4 * Dc / (cχ * δ₀) * B0
  have hCc : 0 ≤ Cc := by simp only [Cc]; positivity
  set mZ := (μ Set.univ).toReal
  set A := Real.sqrt (2 * K.κ ^ 2 * mZ)
  -- per-`n` bounds on `\tildeγ_n`
  have hnorm : ∀ n, ‖γt n‖ ≤ Rt := fun n => tilde_norm_le Dp (hη n) (hmin n) hbψ hgψ hsource
  have hDF : ∀ n, bregman (fun γ => (dispF K χ μ γ).toReal) gψ (γt n) γψ ≤ η n * B0 := fun n =>
    tilde_DF_le Dp (hη n) (hmin n) hbψ hgψ hsource
  -- the pointwise-in-`ω` bound
  have hle : ∀ᶠ n in atTop, ∀ ω,
      Real.sqrt (∫ z, (K.ev (γhat n ω) z - K.ev γψ z) ^ 2 ∂μ) ≤
        A * ‖γhat n ω - γt n‖ + Real.sqrt (Cc * η n) := by
    filter_upwards [hγtS] with n hn ω
    set Dn := max δ₀ (K.κ * (‖γt n‖ + ‖γψ‖))
    have hDn0 : 0 < Dn := lt_of_lt_of_le hδ0 (le_max_left _ _)
    have hDn : Dn ≤ Dc := max_le_max le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add_left (hnorm n) _) K.kappa_pos.le)
    have hcore : ∫ z, (K.ev (γhat n ω) z - K.ev γψ z) ^ 2 ∂μ ≤
        2 * K.κ ^ 2 * mZ * ‖γhat n ω - γt n‖ ^ 2 +
          2 / (cχ * δ₀ / (2 * Dn)) * bregman (fun γ => (dispF K χ μ γ).toReal) gψ (γt n) γψ :=
      sq_L2_hat_le (μ := μ) K hχ (γhat := γhat n ω) hδ0 hreg hgψ hS hSU hn
    have hDF0 : 0 ≤ bregman (fun γ => (dispF K χ μ γ).toReal) gψ (γt n) γψ := by
      have h := sq_L2_le_bregmanF (μ := μ) K hχ hδ0 hreg hgψ hS hSU hn
      have : 0 ≤ cχ * δ₀ / (2 * Dn) * ∫ z, (K.ev (γt n) z - K.ev γψ z) ^ 2 ∂μ :=
        mul_nonneg (by positivity) (integral_nonneg fun z => sq_nonneg _)
      exact this.trans h
    have hcoef : 2 / (cχ * δ₀ / (2 * Dn)) = 4 * Dn / (cχ * δ₀) := by
      field_simp; ring
    have hDFb : 2 / (cχ * δ₀ / (2 * Dn)) * bregman (fun γ => (dispF K χ μ γ).toReal) gψ (γt n) γψ
        ≤ Cc * η n := by
      rw [hcoef]
      calc 4 * Dn / (cχ * δ₀) * bregman (fun γ => (dispF K χ μ γ).toReal) gψ (γt n) γψ
          ≤ 4 * Dc / (cχ * δ₀) * (η n * B0) :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity)) (hDF n) hDF0
              (by positivity)
        _ = Cc * η n := by simp only [Cc]; ring
    have hA2 : A ^ 2 = 2 * K.κ ^ 2 * mZ := Real.sq_sqrt (by positivity)
    have hc2 : Real.sqrt (Cc * η n) ^ 2 = Cc * η n :=
      Real.sq_sqrt (mul_nonneg hCc (hη n).le)
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hc0 : 0 ≤ Real.sqrt (Cc * η n) := Real.sqrt_nonneg _
    have hy0 : 0 ≤ ‖γhat n ω - γt n‖ := norm_nonneg _
    have hsq : ∫ z, (K.ev (γhat n ω) z - K.ev γψ z) ^ 2 ∂μ ≤
        (A * ‖γhat n ω - γt n‖ + Real.sqrt (Cc * η n)) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hA0 hy0) hc0]
    calc Real.sqrt (∫ z, (K.ev (γhat n ω) z - K.ev γψ z) ^ 2 ∂μ)
        ≤ Real.sqrt ((A * ‖γhat n ω - γt n‖ + Real.sqrt (Cc * η n)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = A * ‖γhat n ω - γt n‖ + Real.sqrt (Cc * η n) :=
          Real.sqrt_sq (add_nonneg (mul_nonneg hA0 hy0) hc0)
  have hc : Tendsto (fun n => Real.sqrt (Cc * η n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Cc * η n) atTop (𝓝 0) := by
      simpa using hη0.const_mul Cc
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    exact this
  exact vanishes_of_le (Real.sqrt_nonneg _) hle hc h3

/-- The printed hypothesis "`U₀` an open neighborhood of the compact range of `γ_{\dotψ}`" gives a
`δ₀`-tube around that range inside `U₀`. -/
theorem tube_of_compact_range {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    {Z : Type*} [MeasurableSpace Z] (K : FeatureMap 𝒜 Z) {γψ : 𝒜} {U₀ : Set ℝ}
    (hU : IsOpen U₀) (hrange : IsCompact (range fun z => K.ev γψ z))
    (hsub : (range fun z => K.ev γψ z) ⊆ U₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z x, |x - K.ev γψ z| ≤ δ₀ → x ∈ U₀ := by
  obtain ⟨δ₀, hδ0, hδ⟩ := hrange.exists_cthickening_subset_open hU hsub
  refine ⟨δ₀, hδ0, fun z x hx => hδ ?_⟩
  exact Metric.mem_cthickening_of_dist_le x (K.ev γψ z) δ₀ _ (mem_range_self z)
    (by rw [Real.dist_eq]; exact hx)

-- ---- \ref{thm:bellman-balancing} (3), second clause, at 9b90e58 ----
--> on an open neighborhood $U_0 \subseteq \mathrm{int}(\mathcal{I})$ of the compact range of $\griesz$,
--> and $\tilde\gamma(\operatorname{supp}(m))$ eventually inside a compact subset of $U_0$
--> (3) $\|\hgamma - \tilde\gamma\|_\Gamma = o_p(1)$, $\|\hgamma - \griesz\|_{L_2(m)} = o_p(1)$,
/-- `balancing_three_L2` with the printed hypotheses on `U₀` (open, containing the compact range of
`γ_{\dotψ}`) in place of an explicit tube. -/
theorem balancing_three_L2_print {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ)
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {Ps : (n : ℕ) → Measure (Ωs n)}
    (Dp : DualData 𝒜 𝒮) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hη0 : Tendsto η atTop (𝓝 0))
    (γt : ℕ → 𝒜) (γhat : (n : ℕ) → Ωs n → 𝒜) {γψ gψ : 𝒜} {φstar : 𝒮}
    (hmin : ∀ n γ, Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) (γt n) ≤
      Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) γ)
    (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad (dispF K χ μ) γψ gψ) (hsource : Dp.L φstar = gψ)
    (hrange : IsCompact (range fun z => K.ev γψ z)) (hsub : (range fun z => K.ev γψ z) ⊆ U₀)
    {S : Set ℝ} (hS : IsCompact S) (hSU : S ⊆ U₀) (hγtS : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, K.ev (γt n) z ∈ S)
    (h3 : VanishesInProb Ps fun n ω => ENNReal.ofReal ‖γhat n ω - γt n‖) :
    VanishesInProb Ps fun n ω =>
      ENNReal.ofReal (Real.sqrt (∫ z, (K.ev (γhat n ω) z - K.ev γψ z) ^ 2 ∂μ)) := by
  obtain ⟨δ₀, hδ0, hreg⟩ := tube_of_compact_range K hχ.isOpen hrange hsub
  exact balancing_three_L2 K hχ Dp η hη hη0 γt γhat hmin hbψ hgψ hsource hδ0 hreg hS hSU hγtS h3

open MeasureTheory in
/-- **The population limit `‖\tildeγ_n − γ_{\dotψ}‖²_{L_2(m)} → 0`**, at rate `O(η_n)`. No range
assumption on `\tildeγ_n`: `F(\tildeγ_n) < ∞` follows from minimality (`dispF_tilde_ne_top`). -/
theorem tilde_L2_tendsto {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ)
    (Dp : DualData 𝒜 𝒮) (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hη0 : Tendsto η atTop (𝓝 0))
    (γt : ℕ → 𝒜) {γψ gψ : 𝒜} {φstar : 𝒮}
    (hmin : ∀ n γ, Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) (γt n) ≤
      Dp.primal (withRidge (dispF K χ μ) (η n)) (2 * η n) γ)
    (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad (dispF K χ μ) γψ gψ) (hsource : Dp.L φstar = gψ)
    {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hreg : ∀ z x, |x - K.ev γψ z| ≤ δ₀ → x ∈ U₀) :
    Tendsto (fun n => ∫ z, (K.ev (γt n) z - K.ev γψ z) ^ 2 ∂μ) atTop (𝓝 0) := by
  set Rt := Real.sqrt (‖γψ‖ ^ 2 + 2 * 2 * Dp.ρ φstar ^ 2)
  set Dc := max δ₀ (K.κ * (Rt + ‖γψ‖))
  have hDc : 0 < Dc := lt_of_lt_of_le hδ0 (le_max_left _ _)
  have hcχ := hχ.cpos
  set c := cχ * δ₀ / (2 * Dc)
  have hc : 0 < c := by positivity
  set B0 := 1 / 2 * ‖γψ‖ ^ 2 + 2 * Dp.ρ φstar ^ 2
  have hlim : Tendsto (fun n => η n * B0 / c) atTop (𝓝 0) := by
    simpa using (hη0.mul_const B0).div_const c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => integral_nonneg fun z => sq_nonneg _) (fun n => ?_)
  have hnorm : ‖γt n‖ ≤ Rt := tilde_norm_le Dp (hη n) (hmin n) hbψ hgψ hsource
  have hDF : bregman (fun γ => (dispF K χ μ γ).toReal) gψ (γt n) γψ ≤ η n * B0 :=
    tilde_DF_le Dp (hη n) (hmin n) hbψ hgψ hsource
  set Dn := max δ₀ (K.κ * (‖γt n‖ + ‖γψ‖))
  have hDn0 : 0 < Dn := lt_of_lt_of_le hδ0 (le_max_left _ _)
  have hmain : cχ * δ₀ / (2 * Dn) * ∫ z, (K.ev (γt n) z - K.ev γψ z) ^ 2 ∂μ ≤
      bregman (fun γ => (dispF K χ μ γ).toReal) gψ (γt n) γψ :=
    sq_L2_le_bregmanF_fin (μ := μ) K hχ hδ0 hreg hgψ (dispF_tilde_ne_top Dp (hmin n) hbψ hgψ)
  have hDn : Dn ≤ Dc := max_le_max le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add_left hnorm _) K.kappa_pos.le)
  have hcc : c ≤ cχ * δ₀ / (2 * Dn) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hI0 : 0 ≤ ∫ z, (K.ev (γt n) z - K.ev γψ z) ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
  rw [le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_right hcc hI0]

end SurvivalDynamics

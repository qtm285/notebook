import CoreBalancing

/-!
# The population anchor (E4a)

`\ref{prop:bellman-visits}` proof, L5102–5103: along a population minimizing sequence of `L_\P^⋆`,
`D_{Φ^*}(L_\P φ, u^⋆) → 0`, `ρ(φ) → R`, and `b_\P(\tilde γ)ρ(φ) − ℓ_{\tildeγ,\P}(φ) → 0`. Rescaling
then gives a deterministic anchor `q` with `ρ(q) ≤ R`, `‖L_\P q − u^⋆‖_{P,w,*}` small, and
`b_\P(\tildeγ)R − ℓ_{\tildeγ,\P}(q)` small.

* `lowerN`, `dualN_le`: the `W`-free form of `CoreRidgeA1.dual_le_breg`, step 2. The inequality is the
  same, with `N(δ)² = Q(δ) + η‖δ‖²` and no Hilbert representation of `Q`:
  `⟪δ, w⟫ ≤ \sqrt{2(1+α)D'}·N(δ)` for every `D' ∈ [D_{Φ^*}(u^⋆ + w, u^⋆), r₀]`, `D' > 0`.
  `lowerN` is `dual_le_breg`'s `lowerD` with `wForm` replaced by `Q δ + η‖δ‖²` (its only use of `W`).
  `CoreRidgeA1.dual_le_breg` itself is unchanged.
-/

open Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]

/-- `lowerD` of `dual_le_breg` without `W`: on the tube,
`⟪δ, w⟫ − \frac{1+α}{2}(Q(δ) + η‖δ‖²) ≤ D_{Φ^*}(u^⋆ + w, u^⋆)`. -/
theorem lowerN {F : 𝒜 → ℝ≥0∞} (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F) {η : ℝ}
    (hη : 0 < η) {γt g : 𝒜} (hg : IsSubgrad F γt g) {supn Q : 𝒜 → ℝ} {κ ε₀ α : ℝ}
    (hSQ : SupQuad supn Q κ) (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α) (hT : TaylorTwoPoint F γt supn Q ε₀ α)
    (w : 𝒜) (δ : 𝒜) (hδ : supn δ ≤ ε₀) :
    ⟪δ, w⟫ - (1 + α) / 2 * (Q δ + η * ‖δ‖ ^ 2) ≤
      bregConjAt (withRidge F η) γt (g + η • γt) (g + η • γt + w) := by
  set us := g + η • γt
  set Dv := bregConjAt (withRidge F η) γt us (us + w)
  have H := withRidge_reg hconv hlsc ⟨γt, hg.1⟩ hη
  have hsub := withRidge_subgrad hη hg
  have hsub' : IsSubgrad (withRidge F η) γt us := hsub
  have c1 : conjR (withRidge F η) us = ⟪γt, us⟫ - (withRidge F η γt).toReal := by
    simp only [conjR, conjE_eq_of_isSubgrad hsub', EReal.toReal_coe]
  rw [withRidge_real hη hg.1] at c1
  have hF := hT.finite δ hδ
  have hl := H.le_conjR (ENNReal.add_ne_top.mpr ⟨hF, ENNReal.ofReal_ne_top⟩) (us + w)
  have hu := hT.upper δ 0 g hδ (by rw [hSQ.supn_zero]; exact hε₀.le) (by simpa using hg)
  rw [add_zero, sub_zero] at hu
  rw [withRidge_real hη hF] at hl
  have hQ0 := hSQ.Q_nonneg δ
  have eD : Dv = conjR (withRidge F η) (us + w) - conjR (withRidge F η) us - ⟪γt, w⟫ := by
    simp only [Dv, bregConjAt, add_sub_cancel_left]
  have e1 : ⟪γt + δ, us + w⟫ = ⟪γt, us⟫ + ⟪γt, w⟫ + ⟪δ, us⟫ + ⟪δ, w⟫ := by
    simp only [inner_add_left, inner_add_right]; ring
  have e2 : ⟪δ, us⟫ = ⟪g, δ⟫ + η * ⟪γt, δ⟫ := by
    simp only [us, inner_add_right, inner_smul_right]
    rw [real_inner_comm g δ, real_inner_comm γt δ]
  have e3 : η / 2 * ‖γt + δ‖ ^ 2 = η / 2 * ‖γt‖ ^ 2 + η * ⟪γt, δ⟫ + η / 2 * ‖δ‖ ^ 2 := by
    rw [@norm_add_sq_real]; ring
  have hηδ : η / 2 * ‖δ‖ ^ 2 ≤ (1 + α) / 2 * (η * ‖δ‖ ^ 2) := by
    have : 0 ≤ η * ‖δ‖ ^ 2 := by positivity
    nlinarith
  have e4 : (1 + α) / 2 * (Q δ + η * ‖δ‖ ^ 2) = (1 + α) / 2 * Q δ + (1 + α) / 2 * (η * ‖δ‖ ^ 2) := by
    ring
  rw [e4, eD, c1]
  rw [e1, e2, e3] at hl
  linarith

/-- **The `W`-free dual bound** (`dual_le_breg`, step 2): for every `D'` with
`D_{Φ^*}(u^⋆ + w, u^⋆) ≤ D' ≤ r₀ = \frac{ε₀²}{4κ²}η` and `D' > 0`,
`⟪δ, w⟫ ≤ \sqrt{2(1+α)D'}·\sqrt{Q(δ) + η‖δ‖²}` for all `δ`. -/
theorem dualN_le {F : 𝒜 → ℝ≥0∞} (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F) {η : ℝ}
    (hη : 0 < η) {γt g : 𝒜} (hg : IsSubgrad F γt g) {supn Q : 𝒜 → ℝ} {κ ε₀ α : ℝ}
    (hSQ : SupQuad supn Q κ) (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α) (hT : TaylorTwoPoint F γt supn Q ε₀ α)
    (w : 𝒜) {D' : ℝ} (hD'0 : 0 < D')
    (hD : bregConjAt (withRidge F η) γt (g + η • γt) (g + η • γt + w) ≤ D')
    (hDr : D' ≤ ε₀ ^ 2 / (4 * κ ^ 2) * η) (δ : 𝒜) :
    ⟪δ, w⟫ ≤ Real.sqrt (2 * (1 + α) * D') * Real.sqrt (Q δ + η * ‖δ‖ ^ 2) := by
  have hκ := hSQ.kappa_pos
  have hQ0 := hSQ.Q_nonneg δ
  set N2 := Q δ + η * ‖δ‖ ^ 2
  have hN2 : η * ‖δ‖ ^ 2 ≤ N2 := by simp only [N2]; linarith
  rcases eq_or_lt_of_le (show 0 ≤ N2 by positivity) with h0 | hpos
  · have : ‖δ‖ ^ 2 = 0 := by
      have : η * ‖δ‖ ^ 2 ≤ 0 := h0 ▸ hN2
      nlinarith [sq_nonneg ‖δ‖]
    have hδ0 : δ = 0 := by
      rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.mp this
    rw [hδ0, inner_zero_left]; positivity
  set c := 1 + α
  have hc : 1 ≤ c := by simp only [c]; linarith
  set s := Real.sqrt (2 * D' / (c * N2))
  have hs2 : s ^ 2 = 2 * D' / (c * N2) := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  -- `s·δ` is in the tube
  have htube : supn (s • δ) ≤ ε₀ := by
    rw [hSQ.supn_smul, abs_of_pos hs0]
    have h1 : s * supn δ ≤ s * (κ * ‖δ‖) := mul_le_mul_of_nonneg_left (hSQ.supn_le δ) hs0.le
    refine h1.trans ?_
    have hsq : (s * (κ * ‖δ‖)) ^ 2 ≤ ε₀ ^ 2 := by
      have e : (s * (κ * ‖δ‖)) ^ 2 = 2 * D' * κ ^ 2 * ‖δ‖ ^ 2 / (c * N2) := by
        rw [mul_pow, hs2, mul_pow]; field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have h3 : 2 * D' * κ ^ 2 ≤ ε₀ ^ 2 / 2 * η := by
        have := mul_le_mul_of_nonneg_left hDr (by positivity : (0 : ℝ) ≤ 2 * κ ^ 2)
        have e' : 2 * κ ^ 2 * (ε₀ ^ 2 / (4 * κ ^ 2) * η) = ε₀ ^ 2 / 2 * η := by field_simp; ring
        calc 2 * D' * κ ^ 2 = 2 * κ ^ 2 * D' := by ring
          _ ≤ _ := this
          _ = _ := e'
      have h4 : 0 ≤ ‖δ‖ ^ 2 := sq_nonneg _
      have h5 : 2 * D' * κ ^ 2 * ‖δ‖ ^ 2 ≤ ε₀ ^ 2 / 2 * (η * ‖δ‖ ^ 2) :=
        calc 2 * D' * κ ^ 2 * ‖δ‖ ^ 2 ≤ (ε₀ ^ 2 / 2 * η) * ‖δ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h3 h4
          _ = _ := by ring
      have h6 : ε₀ ^ 2 / 2 * (η * ‖δ‖ ^ 2) ≤ ε₀ ^ 2 / 2 * N2 :=
        mul_le_mul_of_nonneg_left hN2 (by positivity)
      have h7 : ε₀ ^ 2 / 2 * N2 ≤ ε₀ ^ 2 * (c * N2) := by
        nlinarith [mul_pos (pow_pos hε₀ 2) hpos]
      linarith
    exact (abs_le_of_sq_le_sq' hsq hε₀.le).2
  have hl := lowerN hconv hlsc hη hg hSQ hε₀ hα0 hT w (s • δ) htube
  rw [inner_smul_left, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at hl
  have hQs : Q (s • δ) = s ^ 2 * Q δ := hSQ.Q_smul s δ
  rw [hQs] at hl
  -- `s⟪δ,w⟫ ≤ D' + \frac c2 s² N² = 2D'`
  have hcs : c / 2 * (s ^ 2 * N2) = D' := by rw [hs2]; field_simp
  have hmain : s * ⟪δ, w⟫ ≤ 2 * D' := by
    have : (1 + α) / 2 * (s ^ 2 * Q δ + η * (s * ‖δ‖) ^ 2) = c / 2 * (s ^ 2 * N2) := by
      simp only [c, N2]; ring
    rw [this, hcs] at hl; linarith
  have hfin : 2 * D' / s = Real.sqrt (2 * c * D') * Real.sqrt N2 := by
    rw [← Real.sqrt_mul (by positivity), eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity)]
    field_simp
    rw [hs2]; field_simp
  calc ⟪δ, w⟫ ≤ 2 * D' / s := by rw [le_div_iff₀ hs0]; linarith
    _ = _ := hfin

variable {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]

/-- `‖δ‖ ≤ N(δ)/\sqrt η`. -/
theorem norm_le_N {Q : 𝒜 → ℝ} {η : ℝ} (hη : 0 < η) (δ : 𝒜) (hQ : 0 ≤ Q δ) :
    ‖δ‖ ≤ Real.sqrt (Q δ + η * ‖δ‖ ^ 2) / Real.sqrt η := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hη)]
  calc ‖δ‖ * Real.sqrt η = Real.sqrt (η * ‖δ‖ ^ 2) := by
        rw [Real.sqrt_mul hη.le, Real.sqrt_sq (norm_nonneg _), mul_comm]
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

-- ---- \ref{thm:bellman-balancing} (A3), population anchor; proof of \ref{prop:bellman-visits} ----
-- > There is a deterministic anchor $q \in \mathcal{S}$ with $\rho(q) \le R$, $\|L_{\P}q - u^\star\|_{P,w,*} = o(\sqrt{\eta_\Gamma})$,
/-- **The population anchor** at one `n`: for every `τ > 0` there is `q` with `ρ(q) ≤ R = b/(2η)`,
`‖L_\P q − u^⋆‖_{P,w,*} ≤ τ` and `bR − ℓ_{\tildeγ,\P}(q) ≤ τ`.

`hlift` is the print's `c(φ)𝟙`: a `ρ`-null `c` with `‖L_\P(φ − c)‖ ≤ C_L ρ(φ)`. The anchor is
`q = tφ + (1 − t)c`, `t = \min(1, R/ρ(φ))`, which covers `R = 0` and `R > 0` uniformly. -/
theorem exists_anchor (Dp : DualData 𝒜 𝒮) {F : 𝒜 → ℝ≥0∞} (hconv : StrongConvE 0 F)
    (hlsc : LowerSemicontinuous F) {η : ℝ} (hη : 0 < η) {γt g : 𝒜} (hg : IsSubgrad F γt g)
    {supn Q : 𝒜 → ℝ} {κ ε₀ α : ℝ} (hSQ : SupQuad supn Q κ) (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α)
    (hT : TaylorTwoPoint F γt supn Q ε₀ α)
    (Hp : DualityHyp Dp η (withRidge F η) (2 * η)) (hγt : Hp.γhat = γt) (hb : Dp.bias γt ≠ ⊤)
    {CL : ℝ} (hlift : ∀ φ, ∃ c, Dp.ρ c = 0 ∧ ‖Dp.L (φ - c)‖ ≤ CL * Dp.ρ φ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q, Dp.ρ q ≤ (Dp.bias γt).toReal / (2 * η) ∧
      (∀ δ, ⟪δ, Dp.L q - (g + η • γt)⟫ ≤ τ * Real.sqrt (Q δ + η * ‖δ‖ ^ 2)) ∧
      (Dp.bias γt).toReal * ((Dp.bias γt).toReal / (2 * η)) - Dp.ell γt q ≤ τ := by
  set b := (Dp.bias γt).toReal with hb_def
  set R := b / (2 * η) with hR_def
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hR0 : 0 ≤ R := by positivity
  set us := g + η • γt
  set Φ := withRidge F η
  have H := withRidge_reg hconv hlsc ⟨γt, hg.1⟩ hη
  have hsub : IsSubgrad Φ γt us := withRidge_subgrad hη hg
  have h2η : 0 < 2 * η := by positivity
  have off := bellman_offset_one (Dh := Dp) (Dp := Dp) rfl H (a := b) h2η hsub
  have hTn : ∀ φ, Tn Dp Dp γt φ = 0 := fun φ => by simp [Tn]
  -- the infimum of `D + G` is `0`
  have hprim := (Dp.primal_toReal h2η hsub.1 hb).2
  have hsd := Hp.strong_duality
  rw [hγt, hprim] at hsd
  set C := |CL|
  set r₀ := ε₀ ^ 2 / (4 * κ ^ 2) * η
  have hr₀ : 0 < r₀ := by have := hSQ.kappa_pos; positivity
  -- choose `ε`
  have hf1 : Tendsto (fun ε : ℝ => Real.sqrt (2 * (1 + α) * ε) + C * Real.sqrt (ε / η) / Real.sqrt η)
      (𝓝 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => Real.sqrt (2 * (1 + α) * ε) + C * Real.sqrt (ε / η) / Real.sqrt η :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).add
        ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.div_const _))).div_const _)
    simpa using this.tendsto 0
  have hf2 : Tendsto (fun ε : ℝ => 2 * R * Real.sqrt (η * ε) + ε) (𝓝 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => 2 * R * Real.sqrt (η * ε) + ε :=
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))).add
        continuous_id
    simpa using this.tendsto 0
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((Real.sqrt (2 * (1 + α) * ε) + C * Real.sqrt (ε / η) / Real.sqrt η < τ ∧
        2 * R * Real.sqrt (η * ε) + ε < τ) ∧ ε ≤ r₀) ∧ 0 < ε :=
    ((((hf1.eventually (gt_mem_nhds hτ)).and (hf2.eventually (gt_mem_nhds hτ))).and
      (eventually_le_nhds hr₀)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨⟨h1, h2⟩, h3⟩, hε⟩ := ev.exists
  -- a near-minimizer of the dual
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := exists_lt_of_csInf_lt (range_nonempty _)
    (lt_add_of_pos_right (sInf (range (Dp.dual Φ (2 * η)))) hε)
  have hgap := off.1 φ
  rw [hTn, sub_zero] at hgap
  have hD0 := breg_nonneg H hsub (Dp.L φ)
  have hG := (off.2 hb rfl φ).1
  have hGoff0 : 0 ≤ Goff Dp (2 * η) b γt φ := le_trans (by positivity) hG
  have hsum : bregConjAt Φ γt us (Dp.L φ) + Goff Dp (2 * η) b γt φ < ε := by linarith
  have hD : bregConjAt Φ γt us (Dp.L φ) < ε := by linarith
  have hGε : Goff Dp (2 * η) b γt φ < ε := by linarith
  -- `|ρ(φ) − R| ≤ \sqrt{ε/η}`
  set ρφ := Dp.ρ φ
  have hρR : |ρφ - R| ≤ Real.sqrt (ε / η) := by
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hη]
    have : 2 * η / 2 * (ρφ - b / (2 * η)) ^ 2 = (ρφ - R) ^ 2 * η := by simp only [R]; ring
    linarith
  -- the lift and the anchor
  obtain ⟨c, hc0, hcL⟩ := hlift φ
  set t : ℝ := if ρφ ≤ R then 1 else R / ρφ
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by
    simp only [t]; split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · push Not at h
      exact ⟨div_nonneg hR0 (hR0.trans h.le), (div_le_one (hR0.trans_lt h)).mpr h.le⟩
  have htρ : t * ρφ ≤ R := by
    simp only [t]; split_ifs with h
    · simpa using h
    · push Not at h; rw [div_mul_cancel₀ _ (hR0.trans_lt h).ne']
  have h1t : (1 - t) * ρφ ≤ Real.sqrt (ε / η) := by
    simp only [t]; split_ifs with h
    · simp only [sub_self, zero_mul]; positivity
    · push Not at h
      have hρ0 : 0 < ρφ := hR0.trans_lt h
      have : (1 - R / ρφ) * ρφ = ρφ - R := by field_simp
      rw [this]; exact (le_abs_self _).trans hρR
  set q := t • φ + (1 - t) • c
  refine ⟨q, ?_, ?_, ?_⟩
  · -- `ρ(q) ≤ R`
    calc Dp.ρ q ≤ Dp.ρ (t • φ) + Dp.ρ ((1 - t) • c) := map_add_le_add _ _ _
      _ = t * ρφ := by
          rw [map_smul_eq_mul, map_smul_eq_mul, hc0, mul_zero, add_zero, Real.norm_eq_abs,
            abs_of_nonneg ht01.1]
      _ ≤ R := htρ
  · -- the dual norm of `L q − u^⋆`
    intro δ
    have hQ0 := hSQ.Q_nonneg δ
    set N := Real.sqrt (Q δ + η * ‖δ‖ ^ 2)
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hLq : Dp.L q - us = (Dp.L φ - us) - (1 - t) • Dp.L (φ - c) := by
      simp only [q, map_add, map_smul, map_sub, smul_sub, sub_smul, one_smul]; abel
    have hdual := dualN_le hconv hlsc hη hg hSQ hε₀ hα0 hT (Dp.L φ - us) hε
      (by rw [add_sub_cancel]; exact hD.le) h3 δ
    have hδn := norm_le_N hη δ hQ0
    have hv : -((1 - t) * ⟪δ, Dp.L (φ - c)⟫) ≤ C * Real.sqrt (ε / η) / Real.sqrt η * N := by
      have hab : |⟪δ, Dp.L (φ - c)⟫| ≤ ‖δ‖ * ‖Dp.L (φ - c)‖ := abs_real_inner_le_norm _ _
      have hLc : ‖Dp.L (φ - c)‖ ≤ C * ρφ := hcL.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (apply_nonneg _ _))
      calc -((1 - t) * ⟪δ, Dp.L (φ - c)⟫) ≤ (1 - t) * |⟪δ, Dp.L (φ - c)⟫| := by
            have := mul_le_mul_of_nonneg_left (neg_abs_le ⟪δ, Dp.L (φ - c)⟫)
              (sub_nonneg.mpr ht01.2)
            linarith
        _ ≤ (1 - t) * (‖δ‖ * (C * ρφ)) := mul_le_mul_of_nonneg_left
            (hab.trans (mul_le_mul_of_nonneg_left hLc (norm_nonneg _))) (sub_nonneg.mpr ht01.2)
        _ = C * ((1 - t) * ρφ) * ‖δ‖ := by ring
        _ ≤ C * Real.sqrt (ε / η) * (N / Real.sqrt η) := mul_le_mul
            (mul_le_mul_of_nonneg_left h1t (abs_nonneg _)) hδn (norm_nonneg _) (by positivity)
        _ = _ := by ring
    rw [hLq, inner_sub_right, inner_smul_right]
    calc ⟪δ, Dp.L φ - us⟫ - (1 - t) * ⟪δ, Dp.L (φ - c)⟫
        ≤ Real.sqrt (2 * (1 + α) * ε) * N + C * Real.sqrt (ε / η) / Real.sqrt η * N := by linarith
      _ = (Real.sqrt (2 * (1 + α) * ε) + C * Real.sqrt (ε / η) / Real.sqrt η) * N := by ring
      _ ≤ τ * N := mul_le_mul_of_nonneg_right h1.le hN0
  · -- `bR − ℓ(q) ≤ τ`
    have hℓc : Dp.ell γt c = 0 := by rw [← hγt]; exact Hp.calibrates c hc0
    have hℓq : Dp.ell γt q = t * Dp.ell γt φ := by
      simp only [q, DualData.ell_add, DualData.ell_smul, hℓc, mul_zero, add_zero]
    have hGdef : Goff Dp (2 * η) b γt φ = η * ρφ ^ 2 + η * R ^ 2 - Dp.ell γt φ := by
      simp only [Goff, R]; field_simp; ring
    have hbR : b * R = 2 * η * R ^ 2 := by simp only [R]; field_simp
    rw [hℓq, hbR]
    by_cases h : ρφ ≤ R
    · have ht1 : t = 1 := by simp only [t, h, ↓reduceIte]
      rw [ht1, one_mul]
      have hRρ : R - ρφ ≤ Real.sqrt (ε / η) := by
        have := neg_abs_le (ρφ - R); linarith [abs_sub_comm ρφ R, le_abs_self (R - ρφ),
          abs_sub_comm R ρφ]
      have hsq : η * Real.sqrt (ε / η) = Real.sqrt (η * ε) := by
        calc η * Real.sqrt (ε / η) = Real.sqrt (η ^ 2) * Real.sqrt (ε / η) := by
              rw [Real.sqrt_sq hη.le]
          _ = Real.sqrt (η ^ 2 * (ε / η)) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = _ := by congr 1; field_simp
      have hρ0 : 0 ≤ ρφ := apply_nonneg _ _
      have : η * (R ^ 2 - ρφ ^ 2) ≤ 2 * R * Real.sqrt (η * ε) := by
        have e : η * (R ^ 2 - ρφ ^ 2) = (R + ρφ) * (η * (R - ρφ)) := by ring
        rw [e, ← hsq]
        have hRmρ : 0 ≤ R - ρφ := by linarith
        calc (R + ρφ) * (η * (R - ρφ)) ≤ (2 * R) * (η * Real.sqrt (ε / η)) :=
              mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hRρ hη.le)
                (by positivity) (by positivity)
          _ = 2 * R * (η * Real.sqrt (ε / η)) := by ring
      linarith
    · push Not at h
      have hρ0 : 0 < ρφ := hR0.trans_lt h
      have ht : t = R / ρφ := by simp only [t, show ¬ ρφ ≤ R from not_le.mpr h, ↓reduceIte]
      rw [ht]
      have hℓ : Dp.ell γt φ = η * ρφ ^ 2 + η * R ^ 2 - Goff Dp (2 * η) b γt φ := by linarith
      rw [hℓ]
      have key : 2 * η * R ^ 2 - R / ρφ * (η * ρφ ^ 2 + η * R ^ 2 - Goff Dp (2 * η) b γt φ) =
          -(η * R * (ρφ - R) ^ 2 / ρφ) + R / ρφ * Goff Dp (2 * η) b γt φ := by
        field_simp; ring
      rw [key]
      have hk1 : 0 ≤ η * R * (ρφ - R) ^ 2 / ρφ := by positivity
      have hk2 : R / ρφ * Goff Dp (2 * η) b γt φ ≤ Goff Dp (2 * η) b γt φ :=
        mul_le_of_le_one_left hGoff0 ((div_le_one hρ0).mpr h.le)
      have : ε ≤ 2 * R * Real.sqrt (η * ε) + ε := by
        have : 0 ≤ 2 * R * Real.sqrt (η * ε) := by positivity
        linarith
      linarith

end SurvivalDynamics

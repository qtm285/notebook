import CoreSandwich

/-!
# `\ref{lem:bellman-ridge-deficit}`, the (A1) sentence: provable form (M1a)

As printed at `1e6277d`, (A1) carries the anchor term `‖L_\P q - u^⋆‖²_{P,w,*}` inside the
braces. This form follows from the printed proof (finding: `notes/ridge-A1-finding.md`; fixed in the
print at `1e6277d`).

**Setting** (Hilbert instance).
* `J : \mathcal A → H = L_2(m)` is the inclusion, and `W` is the curvature weight `w₀`:
  self-adjoint, `0 ≤ W ≤ C_χ`.
* `Q(δ) = ⟪W Jδ, Jδ⟫` and `N(δ)² = Q(δ) + η‖δ‖²`. This is `‖δ‖²_{P,w}` with `c_{\mathcal A} = 1`.
* The weighted ridge operator is `C_w = J^*WJ + ηI`. The dual norm of `w` is
  `M_w = ⟪w, C_w^{-1}w⟫^{1/2}`: `⟪δ, w⟫ ≤ M_w N(δ)` for all `δ`, with equality at `δ = C_w^{-1}w`.

**Steps.**
1. On `\mathcal D_n` (`D_{Φ^*}(L_\P φ, u^⋆) ≤ r₀`), the maximizer `C_w^{-1}w/(1+α)` lies in the
   `ε₀`-tube. The proof is a scaling argument.
2. That gives `M_w² ≤ 2(1+α)D_{Φ^*}(L_\P φ, u^⋆)` for `w = L_\P φ - u^⋆`, from the Taylor upper
   bound. This is the print's evaluation at `v₀`.
3. Assembly with `ridge_deficit` and `ridge_dual_bound`.
-/

open Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

variable {𝒜 H : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A self-adjoint nonnegative weight on `H`. -/
structure WeightOp (W : H →L[ℝ] H) : Prop where
  symm : ∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫
  nonneg : ∀ x, 0 ≤ ⟪W x, x⟫

/-- The weighted form `B_w(v, δ) = ⟪W Jv, Jδ⟫ + η⟪v, δ⟫`. -/
def wForm (J : 𝒜 →L[ℝ] H) (W : H →L[ℝ] H) (η : ℝ) (v δ : 𝒜) : ℝ := ⟪W (J v), J δ⟫ + η * ⟪v, δ⟫

/-- `C_w = J^*WJ + ηI`. -/
def wOp (J : 𝒜 →L[ℝ] H) (W : H →L[ℝ] H) (η : ℝ) : 𝒜 →L[ℝ] 𝒜 :=
  (ContinuousLinearMap.adjoint J).comp (W.comp J) + η • ContinuousLinearMap.id ℝ 𝒜

theorem inner_wOp (J : 𝒜 →L[ℝ] H) (W : H →L[ℝ] H) (η : ℝ) (v δ : 𝒜) :
    ⟪wOp J W η v, δ⟫ = wForm J W η v δ := by
  simp only [wOp, wForm, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    inner_smul_left, RCLike.conj_to_real]

theorem wOp_coercive (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) {η : ℝ} (hη : 0 < η) :
    IsCoercive ((innerSL ℝ).comp (wOp J W η)) := by
  refine ⟨η, hη, fun u => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_wOp, wForm,
    real_inner_self_eq_norm_sq]
  nlinarith [hW.nonneg (J u)]

/-- `C_w^{-1}`. -/
def wInv (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) {η : ℝ} (hη : 0 < η) : 𝒜 ≃L[ℝ] 𝒜 :=
  ((wOp_coercive J hW hη).continuousLinearEquivOfBilin).symm

theorem wForm_wInv (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) {η : ℝ} (hη : 0 < η)
    (w δ : 𝒜) : wForm J W η (wInv J hW hη w) δ = ⟪w, δ⟫ := by
  have := (wOp_coercive J hW hη).continuousLinearEquivOfBilin_apply (wInv J hW hη w) δ
  simp only [wInv, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_wOp] at this
  exact this.symm

theorem wForm_symm (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) (η : ℝ) (v δ : 𝒜) :
    wForm J W η v δ = wForm J W η δ v := by
  simp only [wForm]; rw [hW.symm, real_inner_comm (J v), real_inner_comm v]

theorem wForm_nonneg (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) {η : ℝ} (hη : 0 < η)
    (v : 𝒜) : 0 ≤ wForm J W η v v := by
  simp only [wForm, real_inner_self_eq_norm_sq]; nlinarith [hW.nonneg (J v), sq_nonneg ‖v‖]

theorem wForm_bilin (J : 𝒜 →L[ℝ] H) (W : H →L[ℝ] H) (η : ℝ) (a b c : 𝒜) (s t : ℝ) :
    wForm J W η (s • a + t • b) c = s * wForm J W η a c + t * wForm J W η b c := by
  simp only [wForm, map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring

theorem wForm_smul (J : 𝒜 →L[ℝ] H) (W : H →L[ℝ] H) (η : ℝ) (s t : ℝ) (v w : 𝒜) :
    wForm J W η (s • v) (t • w) = s * t * wForm J W η v w := by
  simp only [wForm, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

/-- Cauchy–Schwarz for the weighted form. -/
theorem wForm_cs (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) {η : ℝ} (hη : 0 < η)
    (v δ : 𝒜) : wForm J W η v δ ≤ Real.sqrt (wForm J W η v v) * Real.sqrt (wForm J W η δ δ) := by
  set a := wForm J W η v v
  set b := wForm J W η v δ
  set c := wForm J W η δ δ
  have ha := wForm_nonneg J hW hη v
  have hc := wForm_nonneg J hW hη δ
  -- `0 ≤ B(v - tδ, v - tδ) = a - 2tb + t²c` for all `t`, hence `b² ≤ ac`.
  have quad : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c := by
    intro t
    have h := wForm_nonneg J hW hη (v - t • δ)
    have e : v - t • δ = (1 : ℝ) • v + (-t) • δ := by simp [sub_eq_add_neg]
    rw [e, wForm_bilin, wForm_symm J hW η v, wForm_symm J hW η δ, wForm_bilin, wForm_bilin] at h
    rw [wForm_symm J hW η δ v] at h
    simp only [a, b, c] at *
    nlinarith
  have hb2 : b ^ 2 ≤ a * c := by
    rcases hc.lt_or_eq with hcpos | hc0
    · have := quad (b / c)
      have e : a - 2 * (b / c) * b + (b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
      rw [e] at this
      have : b ^ 2 / c ≤ a := by linarith
      rw [div_le_iff₀ hcpos] at this; linarith
    · -- `c = 0`: then `b = 0`.
      have hc0' : c = 0 := hc0.symm
      by_contra hne
      have hb : b ≠ 0 := by
        intro hb0; apply hne; rw [hb0, hc0']; simp
      have hq := quad ((a + 1) / (2 * b))
      rw [hc0'] at hq
      have e : a - 2 * ((a + 1) / (2 * b)) * b + ((a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith
  calc b ≤ |b| := le_abs_self b
    _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hb2
    _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha c

/-- `M_w = ⟪w, C_w^{-1}w⟫^{1/2}` bounds `⟪δ, w⟫` by `M_w N(δ)`. -/
theorem dual_wNorm (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) {η : ℝ} (hη : 0 < η)
    (w δ : 𝒜) :
    ⟪δ, w⟫ ≤ Real.sqrt ⟪w, wInv J hW hη w⟫ * Real.sqrt (wForm J W η δ δ) := by
  have h1 := wForm_wInv J hW hη w δ
  have h2 : wForm J W η (wInv J hW hη w) (wInv J hW hη w) = ⟪w, wInv J hW hη w⟫ :=
    wForm_wInv J hW hη w _
  rw [real_inner_comm, ← h1]
  have := wForm_cs J hW hη (wInv J hW hη w) δ
  rwa [h2] at this


/-- **Step 2.** On `D_{Φ^*}(u^⋆ + w, u^⋆) ≤ r₀ = \frac{ε₀²}{4κ²}η`, `M_w² ≤ 2(1+α)D_{Φ^*}(u^⋆+w, u^⋆)`,
and `D ≥ 0`. -/
theorem dual_le_breg (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) {F : 𝒜 → ℝ≥0∞}
    (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F) {η : ℝ} (hη : 0 < η) {γt g : 𝒜}
    (hg : IsSubgrad F γt g) {supn Q : 𝒜 → ℝ} {κ ε₀ α : ℝ} (hSQ : SupQuad supn Q κ)
    (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α) (hT : TaylorTwoPoint F γt supn Q ε₀ α)
    (hQ : ∀ δ, Q δ = ⟪W (J δ), J δ⟫) (w : 𝒜)
    (hD : bregConjAt (withRidge F η) γt (g + η • γt) (g + η • γt + w) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * η) :
    0 ≤ bregConjAt (withRidge F η) γt (g + η • γt) (g + η • γt + w) ∧
    ⟪w, wInv J hW hη w⟫ ≤ 2 * (1 + α) * bregConjAt (withRidge F η) γt (g + η • γt) (g + η • γt + w) := by
  set us := g + η • γt
  set Dv := bregConjAt (withRidge F η) γt us (us + w)
  have hκ := hSQ.kappa_pos
  have H := withRidge_reg hconv hlsc ⟨γt, hg.1⟩ hη
  have hsub := withRidge_subgrad hη hg
  have hsub' : IsSubgrad (withRidge F η) γt us := hsub
  have c1 : conjR (withRidge F η) us = ⟪γt, us⟫ - (withRidge F η γt).toReal := by
    simp only [conjR, conjE_eq_of_isSubgrad hsub', EReal.toReal_coe]
  rw [withRidge_real hη hg.1] at c1
  -- `D ≥ ⟪δ, w⟫ - \frac{1+α}{2}N(δ)²` on the tube.
  have lowerD : ∀ δ, supn δ ≤ ε₀ → ⟪δ, w⟫ - (1 + α) / 2 * wForm J W η δ δ ≤ Dv := by
    intro δ hδ
    have hF := hT.finite δ hδ
    have hl := H.le_conjR (ENNReal.add_ne_top.mpr ⟨hF, ENNReal.ofReal_ne_top⟩) (us + w)
    have hu := hT.upper δ 0 g hδ (by rw [hSQ.supn_zero]; exact hε₀.le) (by simpa using hg)
    rw [add_zero, sub_zero] at hu
    rw [withRidge_real hη hF] at hl
    have hN : wForm J W η δ δ = Q δ + η * ‖δ‖ ^ 2 := by
      simp only [wForm, hQ, real_inner_self_eq_norm_sq]
    have hQ0 := hSQ.Q_nonneg δ
    -- explicit pieces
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
    rw [hN, e4, eD, c1]
    rw [e1, e2, e3] at hl
    linarith
  have hD0 : 0 ≤ Dv := by
    have := lowerD 0 (by rw [hSQ.supn_zero]; exact hε₀.le)
    simp only [inner_zero_left, wForm, map_zero, inner_zero_right, mul_zero, add_zero,
      sub_zero] at this
    linarith
  refine ⟨hD0, ?_⟩
  set v := wInv J hW hη w
  have hvw : ⟪v, w⟫ = ⟪w, v⟫ := real_inner_comm _ _
  have hNv : wForm J W η v v = ⟪w, v⟫ := wForm_wInv J hW hη w v
  set M2 := ⟪w, v⟫
  have hM2 : 0 ≤ M2 := by rw [← hNv]; exact wForm_nonneg J hW hη v
  -- `f(sv) = sM² - \frac{1+α}{2}s²M²`.
  have fsv : ∀ s : ℝ, ⟪s • v, w⟫ - (1 + α) / 2 * wForm J W η (s • v) (s • v) =
      s * M2 - (1 + α) / 2 * s ^ 2 * M2 := by
    intro s
    have e : wForm J W η (s • v) (s • v) = s ^ 2 * wForm J W η v v := by
      rw [wForm_smul]; ring
    rw [inner_smul_left, RCLike.conj_to_real, hvw, e, hNv]; ring
  have hα1 : 0 < 1 + α := by linarith
  by_cases htube : supn ((1 + α)⁻¹ • v) ≤ ε₀
  · have := lowerD _ htube
    rw [fsv] at this
    have e : (1 + α)⁻¹ * M2 - (1 + α) / 2 * ((1 + α)⁻¹) ^ 2 * M2 = M2 / (2 * (1 + α)) := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)] at this
    linarith
  · exfalso
    have hbig : ε₀ < supn ((1 + α)⁻¹ • v) := not_le.mp htube
    rw [hSQ.supn_smul, abs_of_pos (inv_pos.mpr hα1)] at hbig
    have hsv : 0 < supn v := by
      by_contra h; push Not at h
      have : (1 + α)⁻¹ * supn v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    set s := ε₀ / supn v
    have hs0 : 0 < s := div_pos hε₀ hsv
    have hs1 : (1 + α) * s < 1 := by
      simp only [s]
      rw [mul_div_assoc', div_lt_one hsv]
      rw [inv_mul_eq_div, lt_div_iff₀ hα1] at hbig
      linarith
    have hsvt : supn (s • v) ≤ ε₀ := by
      rw [hSQ.supn_smul, abs_of_pos hs0]; simp only [s]; rw [div_mul_cancel₀ _ hsv.ne']
    have hf := lowerD _ hsvt
    rw [fsv] at hf
    -- `D ≥ sM²/2`.
    have hhalf : s * M2 / 2 ≤ Dv := by
      have h1 := mul_le_mul_of_nonneg_left hs1.le (mul_nonneg hs0.le hM2)
      have e : (1 + α) / 2 * s ^ 2 * M2 = s * M2 * ((1 + α) * s) / 2 := by ring
      have : s * M2 / 2 ≤ s * M2 - (1 + α) / 2 * s ^ 2 * M2 := by rw [e]; linarith
      linarith
    -- `ε₀ = s‖v‖_∞ ≤ sκ‖v‖ ≤ sκ M/√η`, so `M² ≥ ε₀²η/(sκ)²`.
    have hsupv := hSQ.supn_le v
    have hηv : η * ‖v‖ ^ 2 ≤ M2 := by
      rw [← hNv]; simp only [wForm, real_inner_self_eq_norm_sq]; nlinarith [hW.nonneg (J v)]
    have he : ε₀ = s * supn v := by simp only [s]; rw [div_mul_cancel₀ _ hsv.ne']
    have h1 : ε₀ ^ 2 * η ≤ s ^ 2 * κ ^ 2 * M2 := by
      have : ε₀ ≤ s * (κ * ‖v‖) := by rw [he]; exact mul_le_mul_of_nonneg_left hsupv hs0.le
      have h2 : ε₀ ^ 2 ≤ s ^ 2 * κ ^ 2 * ‖v‖ ^ 2 := by
        have := pow_le_pow_left₀ hε₀.le this 2; nlinarith
      have h3 : s ^ 2 * κ ^ 2 * (η * ‖v‖ ^ 2) ≤ s ^ 2 * κ ^ 2 * M2 :=
        mul_le_mul_of_nonneg_left hηv (by positivity)
      nlinarith
    -- Then `D ≥ sM²/2 ≥ ε₀²η/(2sκ²) > ε₀²η/(4κ²) ≥ D`.
    have hlt : ε₀ ^ 2 / (4 * κ ^ 2) * η < s * M2 / 2 := by
      have hs1' : s < 1 := by nlinarith
      have h5 : s ^ 2 * κ ^ 2 * M2 ≤ s * κ ^ 2 * M2 :=
        calc s ^ 2 * κ ^ 2 * M2 = s * (s * κ ^ 2 * M2) := by ring
          _ ≤ 1 * (s * κ ^ 2 * M2) :=
            mul_le_mul_of_nonneg_right hs1'.le (mul_nonneg (mul_nonneg hs0.le (sq_nonneg κ)) hM2)
          _ = s * κ ^ 2 * M2 := one_mul _
      have : ε₀ ^ 2 * η / (2 * κ ^ 2) ≤ s * M2 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h4 : ε₀ ^ 2 / (4 * κ ^ 2) * η < ε₀ ^ 2 * η / (2 * κ ^ 2) := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        have : 0 < ε₀ ^ 2 * η * (2 * κ ^ 2) := by positivity
        nlinarith
      linarith
    linarith

-- ---- \ref{lem:bellman-ridge-deficit} ((A1) sentence) ----
-- > If $e_{\eta_\Gamma}(b)^2\le\vartheta\|b\|_m^2+\epsilon_{\eta_\Gamma}^2\rho(h)^2$ with $\vartheta<1$, then \emph{(A1)} holds for every anchor satisfying \emph{(A3)}'s deterministic bounds.
/-- **`\ref{lem:bellman-ridge-deficit}`, (A1) sentence**, as printed at `1e6277d`. `M_a` bounds
`‖L_\P q - u^⋆‖_{P,w,*}`; with `M_a` equal to that norm, the conclusion is the printed (A1).

* `b = \mathcal B(φ - q) ∈ H` with `L_\P(φ - q) = J^*b = w + a`.
* `w = L_\P φ - u^⋆`, and `a = u^⋆ - L_\P q` is the anchor error, with `‖a‖_{P,w,*} ≤ M_a`.
* `R = ε²ρ(φ - q)²`.
* `φ ∈ \mathcal D_n` enters through `D_{Φ^*}(L_\P φ, u^⋆) ≤ r₀`.

Conclusion: `‖\mathcal B(φ-q)‖² ≤ C_{\mathcal B}\{D + ε²ρ(φ-q)² + M_a²\}`, with
`C_{\mathcal B} = (1 + 4\max\{C_χ,1\}(1+α))/(1-θ)`. -/
theorem ridge_A1 (J : 𝒜 →L[ℝ] H) {W : H →L[ℝ] H} (hW : WeightOp W) {Cχ : ℝ}
    (hWup : ∀ x, ⟪W x, x⟫ ≤ Cχ * ‖x‖ ^ 2) {F : 𝒜 → ℝ≥0∞} (hconv : StrongConvE 0 F)
    (hlsc : LowerSemicontinuous F) {η : ℝ} (hη : 0 < η) {γt g : 𝒜} (hg : IsSubgrad F γt g)
    {supn Q : 𝒜 → ℝ} {κ ε₀ α : ℝ} (hSQ : SupQuad supn Q κ) (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α)
    (hT : TaylorTwoPoint F γt supn Q ε₀ α) (hQ : ∀ δ, Q δ = ⟪W (J δ), J δ⟫)
    {θ R : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hR : 0 ≤ R) (b : H) (w a : 𝒜)
    (hscore : ContinuousLinearMap.adjoint J b = w + a)
    (he : sInf (range fun v : 𝒜 => ‖b - J v‖ ^ 2 + η * ‖v‖ ^ 2) ≤ θ * ‖b‖ ^ 2 + R)
    {Ma : ℝ} (hMa0 : 0 ≤ Ma)
    (hMa : ∀ δ, ⟪δ, a⟫ ≤ Ma * Real.sqrt (⟪W (J δ), J δ⟫ + η * ‖δ‖ ^ 2))
    (hD : bregConjAt (withRidge F η) γt (g + η • γt) (g + η • γt + w) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * η) :
    ‖b‖ ^ 2 ≤ (1 + 4 * max Cχ 1 * (1 + α)) / (1 - θ) *
      (bregConjAt (withRidge F η) γt (g + η • γt) (g + η • γt + w) + R + Ma ^ 2) := by
  set D := bregConjAt (withRidge F η) γt (g + η • γt) (g + η • γt + w)
  obtain ⟨hD0, hMw⟩ := dual_le_breg J hW hconv hlsc hη hg hSQ hε₀ hα0 hT hQ w hD
  set u := ContinuousLinearMap.adjoint J b
  -- `e(b)² = ‖b‖² - ⟪u, C^{-1}u⟫`.
  have hdef := ridge_deficit J hη b
  have hinf : sInf (range fun v : 𝒜 => ‖b - J v‖ ^ 2 + η * ‖v‖ ^ 2) =
      ‖b‖ ^ 2 - ⟪u, ridgeInv J hη u⟫ := hdef.csInf_eq
  rw [hinf] at he
  -- `‖u‖_{P,w,*} ≤ M_w + M_a`.
  set Mw := Real.sqrt ⟪w, wInv J hW hη w⟫
  have hMw0 : 0 ≤ Mw := Real.sqrt_nonneg _
  have hdual : ∀ δ : 𝒜, ⟪δ, u⟫ ≤ (Mw + Ma) * Real.sqrt (⟪W (J δ), J δ⟫ + η * ‖δ‖ ^ 2) := by
    intro δ
    have h1 := dual_wNorm J hW hη w δ
    have e1 : wForm J W η δ δ = ⟪W (J δ), J δ⟫ + η * ‖δ‖ ^ 2 := by
      simp only [wForm, real_inner_self_eq_norm_sq]
    rw [e1] at h1
    have h2 := hMa δ
    rw [show u = w + a from hscore, inner_add_right]
    nlinarith
  have hbd := ridge_dual_bound J hη W hWup u (add_nonneg hMw0 hMa0) hdual
  set mx := max Cχ 1
  have hmx : 1 ≤ mx := le_max_right _ _
  have hsq : (Mw + Ma) ^ 2 ≤ 2 * (Mw ^ 2 + Ma ^ 2) := by nlinarith [sq_nonneg (Mw - Ma)]
  have hMw2 : Mw ^ 2 = ⟪w, wInv J hW hη w⟫ :=
    Real.sq_sqrt (by have := wForm_nonneg J hW hη (wInv J hW hη w); rwa [wForm_wInv] at this)
  have key : (1 - θ) * ‖b‖ ^ 2 ≤ R + 4 * mx * (1 + α) * D + 2 * mx * Ma ^ 2 := by
    have h1 : ⟪u, ridgeInv J hη u⟫ ≤ mx * (2 * (2 * (1 + α) * D + Ma ^ 2)) := by
      calc ⟪u, ridgeInv J hη u⟫ ≤ mx * (Mw + Ma) ^ 2 := hbd
        _ ≤ mx * (2 * (Mw ^ 2 + Ma ^ 2)) := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ ≤ mx * (2 * (2 * (1 + α) * D + Ma ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [hMw2]; linarith
    nlinarith
  have hθ' : 0 < 1 - θ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ']
  have hcoef : 0 ≤ 4 * mx * (1 + α) := by positivity
  have h1 : 0 ≤ 4 * mx * (1 + α) * R := mul_nonneg hcoef hR
  have h3 : 2 * mx * Ma ^ 2 ≤ 4 * mx * (1 + α) * Ma ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  have e : (1 + 4 * mx * (1 + α)) * (D + R + Ma ^ 2) =
      D + R + Ma ^ 2 + 4 * mx * (1 + α) * D + 4 * mx * (1 + α) * R + 4 * mx * (1 + α) * Ma ^ 2 := by
    ring
  have e' : ‖b‖ ^ 2 * (1 - θ) = (1 - θ) * ‖b‖ ^ 2 := by ring
  rw [e, e']
  have := sq_nonneg Ma
  linarith

end SurvivalDynamics

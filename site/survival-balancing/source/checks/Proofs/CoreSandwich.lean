import CoreRidge

/-!
# `\ref{lem:bellman-sandwich}`: conjugate localization (M1a)

Narrower: Hilbert/RKHS instance used by the theorems (`c_{\mathcal A} = 1`,
`J_{\mathcal A} = (η_{\mathcal A}/2)‖·‖²`).

**Abstract setting.**
* `\hat Φ = F + (η/2)‖·‖²`, with `F` the dispersion term `\hP_{RB}[R_s χ(γ)]`, convex and closed.
* `g = ∇F(\tilde γ)` is a subgradient of `F` at `\tilde γ`, and `\hat u^⋆ = g + η\tilde γ`.
* `supn` is `‖·‖_∞`, with `‖δ‖_∞ ≤ κ‖δ‖_{\mathcal A}`.
* `Q(δ) = \hP_{RB}[R_s w_0 δ²]`.

**The Taylor step.** On `‖δ‖_∞ ≤ ε₀`,
`\frac{1-α}{2}Q(δ) ≤ D_F(\tilde γ + δ, \tilde γ) ≤ \frac{1+α}{2}Q(δ)`.
In the print this sandwich comes from Taylor's theorem on `χ`. Here it is a named hypothesis of
the abstract lemma (`TaylorSandwich`), and it is discharged in the RKHS layer from the
`\ref{thm:bellman-balancing}` assumptions on `χ` (`C²`, `c_χ ≤ \ddot χ`, `L_χ`-Lipschitz `\ddot χ`
on `U₀`).

**Norms.** `‖v‖_{n,w,*} ≤ M` is written `∀ δ, ⟪δ, v⟫ ≤ M (Q(δ) + η‖δ‖²)^{1/2}`.
-/

open Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]

/-- `\hat Φ = F + (η/2)‖·‖²`. -/
def withRidge (F : 𝒜 → ℝ≥0∞) (η : ℝ) (γ : 𝒜) : ℝ≥0∞ := F γ + ENNReal.ofReal (η / 2 * ‖γ‖ ^ 2)

theorem norm_comb_sq (a b : 𝒜) (θ : ℝ) :
    ‖θ • a + (1 - θ) • b‖ ^ 2 + θ * (1 - θ) * ‖a - b‖ ^ 2 = θ * ‖a‖ ^ 2 + (1 - θ) * ‖b‖ ^ 2 := by
  rw [@norm_add_sq_real, @norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, RCLike.conj_to_real, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- `F` convex and closed, `η > 0`: `F + (η/2)‖·‖²` is proper, closed, `η`-strongly convex. -/
theorem withRidge_reg {F : 𝒜 → ℝ≥0∞} (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F)
    (hprop : ∃ γ, F γ ≠ ⊤) {η : ℝ} (hη : 0 < η) : ConvReg η (withRidge F η) where
  pos := hη
  strong := by
    intro a b θ h0 h1
    have h1' : 0 ≤ 1 - θ := by linarith
    have H := hconv a b θ h0 h1
    simp only [zero_div, zero_mul, ENNReal.ofReal_zero, add_zero] at H
    have hq := norm_comb_sq a b θ
    simp only [withRidge]
    calc F (θ • a + (1 - θ) • b) + ENNReal.ofReal (η / 2 * ‖θ • a + (1 - θ) • b‖ ^ 2) +
          ENNReal.ofReal (η / 2 * θ * (1 - θ) * ‖a - b‖ ^ 2)
        = F (θ • a + (1 - θ) • b) + (ENNReal.ofReal (η / 2 * ‖θ • a + (1 - θ) • b‖ ^ 2) +
          ENNReal.ofReal (η / 2 * θ * (1 - θ) * ‖a - b‖ ^ 2)) := by ring
      _ = F (θ • a + (1 - θ) • b) + (ENNReal.ofReal θ * ENNReal.ofReal (η / 2 * ‖a‖ ^ 2) +
          ENNReal.ofReal (1 - θ) * ENNReal.ofReal (η / 2 * ‖b‖ ^ 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul h0,
          ← ENNReal.ofReal_mul h1', ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        linear_combination (η / 2) * hq
      _ ≤ (ENNReal.ofReal θ * F a + ENNReal.ofReal (1 - θ) * F b) +
          (ENNReal.ofReal θ * ENNReal.ofReal (η / 2 * ‖a‖ ^ 2) +
            ENNReal.ofReal (1 - θ) * ENNReal.ofReal (η / 2 * ‖b‖ ^ 2)) := by gcongr
      _ = _ := by rw [mul_add, mul_add]; ring
  closed := by
    refine hlsc.add (Continuous.lowerSemicontinuous ?_)
    exact ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))
  proper := by
    obtain ⟨γ, hγ⟩ := hprop
    exact ⟨γ, ENNReal.add_ne_top.mpr ⟨hγ, ENNReal.ofReal_ne_top⟩⟩

/-- The local Taylor sandwich of the dispersion term around `\tilde γ` (lower half suffices for
Part 1). -/
structure TaylorSandwich (F : 𝒜 → ℝ≥0∞) (γt g : 𝒜) (supn Q : 𝒜 → ℝ) (ε₀ α : ℝ) : Prop where
  finite : ∀ δ, supn δ ≤ ε₀ → F (γt + δ) ≠ ⊤
  lower : ∀ δ, supn δ ≤ ε₀ →
    (1 - α) / 2 * Q δ ≤ (F (γt + δ)).toReal - (F γt).toReal - ⟪g, δ⟫
  upper : ∀ δ, supn δ ≤ ε₀ →
    (F (γt + δ)).toReal - (F γt).toReal - ⟪g, δ⟫ ≤ (1 + α) / 2 * Q δ

/-- Structure of the sup norm and of the curvature form. -/
structure SupQuad (supn Q : 𝒜 → ℝ) (κ : ℝ) : Prop where
  kappa_pos : 0 < κ
  supn_smul : ∀ (t : ℝ) δ, supn (t • δ) = |t| * supn δ
  supn_le : ∀ δ, supn δ ≤ κ * ‖δ‖
  Q_nonneg : ∀ δ, 0 ≤ Q δ
  Q_smul : ∀ (t : ℝ) δ, Q (t • δ) = t ^ 2 * Q δ

theorem SupQuad.supn_zero {supn Q : 𝒜 → ℝ} {κ : ℝ} (h : SupQuad supn Q κ) : supn 0 = 0 := by
  have := h.supn_smul 0 0
  simpa using this

theorem SupQuad.Q_neg {supn Q : 𝒜 → ℝ} {κ : ℝ} (h : SupQuad supn Q κ) (δ : 𝒜) : Q (-δ) = Q δ := by
  rw [show -δ = (-1 : ℝ) • δ by simp, h.Q_smul]; ring

-- ---- \ref{lem:bellman-sandwich} ----
--> \item \emph{(Anchor upper bound.)} For every $u \in \Gamma^*$ with
--> $\|u - \hat u^\star\|_{n,w,*} < \frac{(1-\alpha)\epsilon_0\sqrt{c_\Gamma\eta_\Gamma}}{2\kappa}$,
--> the primal displacement $\delta_u := \nabla\hat\Phi^\conj(u) - \tilde\gamma$ satisfies
--> $\|\delta_u\|_\infty \le \epsilon_0$ and
--> D_{\hat\Phi^\conj}(u, \hat u^\star)
-->   \le \frac{1}{2(1 - \alpha)}\,\|u - \hat u^\star\|_{n,w,*}^2
--> (and identically for $D_{\Phi^\conj}(u, u^\star)$ with $\|u - u^\star\|_{P,w,*}$).
/-- **`\ref{lem:bellman-sandwich}`(1)**, Hilbert instance. One statement covers the sample and the
population cases: instantiate `(F, Q)` with the sample or the population dispersion. -/
theorem bellman_sandwich_one {F : 𝒜 → ℝ≥0∞} (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F)
    {η : ℝ} (hη : 0 < η) {γt g : 𝒜} (hg : IsSubgrad F γt g) {supn Q : 𝒜 → ℝ} {κ ε₀ α : ℝ}
    (hSQ : SupQuad supn Q κ) (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hT : TaylorSandwich F γt g supn Q ε₀ α) (u : 𝒜) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ δ, ⟪δ, u - (g + η • γt)⟫ ≤ M * Real.sqrt (Q δ + η * ‖δ‖ ^ 2))
    (hsmall : M < (1 - α) * ε₀ * Real.sqrt η / (2 * κ)) :
    let H := withRidge_reg hconv hlsc ⟨γt, hg.1⟩ hη
    supn (H.grad u - γt) ≤ ε₀ ∧
    bregConjAt (withRidge F η) γt (g + η • γt) u ≤ M ^ 2 / (2 * (1 - α)) := by
  intro H
  set Φ := withRidge F η
  set us := g + η • γt
  have hα' : 0 < 1 - α := by linarith
  have hκ := hSQ.kappa_pos
  have hΦt : Φ γt ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hg.1, ENNReal.ofReal_ne_top⟩
  have Φreal : ∀ γ, F γ ≠ ⊤ → (Φ γ).toReal = (F γ).toReal + η / 2 * ‖γ‖ ^ 2 := fun γ h => by
    simp only [Φ, withRidge]
    rw [ENNReal.toReal_add h ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
  -- `G(δ) = \hat Φ(\tilde γ + δ) - \hat Φ(\tilde γ) - ⟪u, δ⟫`.
  set G : 𝒜 → ℝ := fun δ => (Φ (γt + δ)).toReal - (Φ γt).toReal - ⟪u, δ⟫ with hG
  have hus : ∀ δ, ⟪us, δ⟫ = ⟪g, δ⟫ + η * ⟪γt, δ⟫ := fun δ => by
    simp only [us, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hsplit : ∀ δ, ⟪u, δ⟫ = ⟪us, δ⟫ + ⟪δ, u - us⟫ := fun δ => by
    rw [inner_sub_right, real_inner_comm δ u, real_inner_comm δ us]; ring
  have sqexp : ∀ δ, ‖γt + δ‖ ^ 2 = ‖γt‖ ^ 2 + 2 * ⟪γt, δ⟫ + ‖δ‖ ^ 2 := fun δ => by
    rw [@norm_add_sq_real]
  -- On the `ε₀`-tube, `G(δ) ≥ \frac{1-α}{2}N(δ)² - M N(δ)`.
  have Glow : ∀ δ, supn δ ≤ ε₀ →
      (1 - α) / 2 * (Q δ + η * ‖δ‖ ^ 2) - M * Real.sqrt (Q δ + η * ‖δ‖ ^ 2) ≤ G δ := by
    intro δ hδ
    have hF := hT.finite δ hδ
    have hl := hT.lower δ hδ
    have hm := hM δ
    simp only [hG]
    rw [Φreal _ hF, Φreal _ hg.1, hsplit, hus, sqexp]
    have : (1 - α) / 2 * (η * ‖δ‖ ^ 2) ≤ η / 2 * ‖δ‖ ^ 2 := by
      have : 0 ≤ η * ‖δ‖ ^ 2 := by positivity
      nlinarith
    nlinarith
  set δu := H.grad u - γt
  have egrad : γt + δu = H.grad u := by simp [δu]
  have hgradfin : F (γt + δu) ≠ ⊤ := by
    rw [egrad]; exact (ENNReal.add_ne_top.mp (H.grad_spec u).1).1
  -- `δ_u` minimizes `G`; `G(0) = 0`.
  have Gmin : ∀ δ, F (γt + δ) ≠ ⊤ → G δu ≤ G δ := by
    intro δ hδ
    have hfin : Φ (γt + δ) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hδ, ENNReal.ofReal_ne_top⟩
    have := H.grad_min u (γt + δ) hfin
    rw [← egrad, inner_add_left, inner_add_left] at this
    rw [real_inner_comm u δu, real_inner_comm u δ] at this
    simp only [hG]
    linarith
  have hG0 : G 0 = 0 := by simp [hG]
  have hGu : G δu ≤ 0 := hG0 ▸ Gmin 0 (by simpa using hg.1)
  -- `D_{\hat Φ^*}(u, \hat u^⋆) = -G(δ_u)`.
  have hD : bregConjAt Φ γt us u = -G δu := by
    have hsub : IsSubgrad Φ γt us := by
      refine ⟨hΦt, fun γ' hγ' => ?_⟩
      obtain ⟨hF', -⟩ := ENNReal.add_ne_top.mp hγ'
      rw [Φreal _ hF', Φreal _ hg.1]
      have h1 := hg.2 γ' hF'
      have hsq : 0 ≤ η / 2 * ‖γ' - γt‖ ^ 2 := by positivity
      have e : ‖γ'‖ ^ 2 = ‖γt‖ ^ 2 + 2 * ⟪γt, γ' - γt⟫ + ‖γ' - γt‖ ^ 2 := by
        have := sqexp (γ' - γt)
        rwa [add_sub_cancel] at this
      rw [hus]
      nlinarith
    have c1 : conjR Φ us = ⟪γt, us⟫ - (Φ γt).toReal := by
      simp only [conjR, conjE_eq_of_isSubgrad hsub, EReal.toReal_coe]
    have c2 := H.conjR_eq u
    simp only [bregConjAt, c1, c2, hG]
    rw [← egrad, inner_add_left, inner_sub_right, real_inner_comm δu u]
    ring
  -- Scaling contradiction: `‖δ_u‖_∞ ≤ ε₀`.
  have hloc : supn δu ≤ ε₀ := by
    by_contra hcon
    have hbig : ε₀ < supn δu := not_le.mp hcon
    have hs0 : 0 < supn δu := hε₀.trans hbig
    set t := ε₀ / supn δu
    have ht0 : 0 < t := div_pos hε₀ hs0
    have ht1 : t < 1 := (div_lt_one hs0).mpr hbig
    set δ' := t • δu
    have hsδ' : supn δ' = ε₀ := by
      simp only [δ', hSQ.supn_smul, abs_of_pos ht0, t]; field_simp
    -- Convexity along the ray: `G(tδ_u) ≤ t G(δ_u) ≤ 0`.
    have hgfΦ : Φ (γt + δu) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hgradfin, ENNReal.ofReal_ne_top⟩
    obtain ⟨-, hcv⟩ := H.strong.real hη.le hgfΦ hΦt ht0.le ht1.le
    have emix : t • (γt + δu) + (1 - t) • γt = γt + δ' := by
      simp only [δ', smul_add, sub_smul, one_smul]; abel
    rw [emix] at hcv
    have hGδ' : G δ' ≤ 0 := by
      have hq : 0 ≤ η / 2 * t * (1 - t) * ‖γt + δu - γt‖ ^ 2 := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      have : G δ' ≤ t * G δu := by
        simp only [hG, δ', inner_smul_right]
        nlinarith
      nlinarith
    have hlow := Glow δ' hsδ'.le
    set N := Real.sqrt (Q δ' + η * ‖δ'‖ ^ 2)
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hNsq : N ^ 2 = Q δ' + η * ‖δ'‖ ^ 2 :=
      Real.sq_sqrt (add_nonneg (hSQ.Q_nonneg _) (by positivity))
    rw [← hNsq] at hlow
    have hNle : N ≤ 2 * M / (1 - α) := by
      rw [le_div_iff₀ hα']
      nlinarith
    -- `ε₀ = ‖δ'‖_∞ ≤ κ‖δ'‖ ≤ κN/√η`.
    have hnorm : Real.sqrt η * ‖δ'‖ ≤ N := by
      rw [← Real.sqrt_sq (norm_nonneg δ'), ← Real.sqrt_mul hη.le]
      exact Real.sqrt_le_sqrt (by nlinarith [hSQ.Q_nonneg δ'])
    have hsqη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have h1 : ε₀ * Real.sqrt η ≤ κ * N := by
      have := hSQ.supn_le δ'
      rw [hsδ'] at this
      nlinarith
    have h2 : ε₀ * Real.sqrt η ≤ κ * (2 * M / (1 - α)) := h1.trans (by gcongr)
    have : (1 - α) * ε₀ * Real.sqrt η / (2 * κ) ≤ M := by
      rw [div_le_iff₀ (by positivity)]
      rw [mul_div_assoc', le_div_iff₀ hα'] at h2
      nlinarith
    linarith
  refine ⟨hloc, ?_⟩
  -- `D = -G(δ_u) ≤ MN - \frac{1-α}{2}N² ≤ M²/(2(1-α))`.
  rw [hD]
  have hlow := Glow δu hloc
  set N := Real.sqrt (Q δu + η * ‖δu‖ ^ 2)
  have hNsq : N ^ 2 = Q δu + η * ‖δu‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (hSQ.Q_nonneg _) (by positivity))
  rw [← hNsq] at hlow
  have amgm : M * N ≤ (1 - α) / 2 * N ^ 2 + M ^ 2 / (2 * (1 - α)) := by
    have h0 : 0 ≤ ((1 - α) * N - M) ^ 2 / (2 * (1 - α)) := by positivity
    have e : ((1 - α) * N - M) ^ 2 / (2 * (1 - α)) =
        (1 - α) / 2 * N ^ 2 - M * N + M ^ 2 / (2 * (1 - α)) := by field_simp; ring
    linarith
  linarith


/-! ## Part 2 -/

/-- The two-point local Taylor sandwich: on the `ε₀`-tube around `\tilde γ`, for any subgradient
`ĝ` of `F` at `\tilde γ + δ₂`,
`\frac{1-α}{2}Q(δ₁-δ₂) ≤ F(\tilde γ+δ₁) - F(\tilde γ+δ₂) - ⟪ĝ, δ₁-δ₂⟫ ≤ \frac{1+α}{2}Q(δ₁-δ₂)`.
This is what `\ddot χ ∈ [(1-α)w₀, (1+α)w₀]` on the tube gives, and it is discharged in the RKHS
layer. -/
structure TaylorTwoPoint (F : 𝒜 → ℝ≥0∞) (γt : 𝒜) (supn Q : 𝒜 → ℝ) (ε₀ α : ℝ) : Prop where
  finite : ∀ δ, supn δ ≤ ε₀ → F (γt + δ) ≠ ⊤
  lower : ∀ δ₁ δ₂ ĝ, supn δ₁ ≤ ε₀ → supn δ₂ ≤ ε₀ → IsSubgrad F (γt + δ₂) ĝ →
    (1 - α) / 2 * Q (δ₁ - δ₂) ≤ (F (γt + δ₁)).toReal - (F (γt + δ₂)).toReal - ⟪ĝ, δ₁ - δ₂⟫
  upper : ∀ δ₁ δ₂ ĝ, supn δ₁ ≤ ε₀ → supn δ₂ ≤ ε₀ → IsSubgrad F (γt + δ₂) ĝ →
    (F (γt + δ₁)).toReal - (F (γt + δ₂)).toReal - ⟪ĝ, δ₁ - δ₂⟫ ≤ (1 + α) / 2 * Q (δ₁ - δ₂)

theorem withRidge_real {F : 𝒜 → ℝ≥0∞} {η : ℝ} (hη : 0 < η) {γ : 𝒜} (h : F γ ≠ ⊤) :
    (withRidge F η γ).toReal = (F γ).toReal + η / 2 * ‖γ‖ ^ 2 := by
  simp only [withRidge]
  rw [ENNReal.toReal_add h ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]

/-- `g + η\tilde γ` is a subgradient of `F + (η/2)‖·‖²` at `\tilde γ` when `g ∈ ∂F(\tilde γ)`. -/
theorem withRidge_subgrad {F : 𝒜 → ℝ≥0∞} {η : ℝ} (hη : 0 < η) {γt g : 𝒜}
    (hg : IsSubgrad F γt g) : IsSubgrad (withRidge F η) γt (g + η • γt) := by
  refine ⟨ENNReal.add_ne_top.mpr ⟨hg.1, ENNReal.ofReal_ne_top⟩, fun γ' hγ' => ?_⟩
  obtain ⟨hF', -⟩ := ENNReal.add_ne_top.mp hγ'
  rw [withRidge_real hη hF', withRidge_real hη hg.1]
  have h1 := hg.2 γ' hF'
  have hsq : 0 ≤ η / 2 * ‖γ' - γt‖ ^ 2 := by positivity
  have e : ‖γ'‖ ^ 2 = ‖γt‖ ^ 2 + 2 * ⟪γt, γ' - γt⟫ + ‖γ' - γt‖ ^ 2 := by
    have : γ' = γt + (γ' - γt) := by abel
    conv_lhs => rw [this]
    rw [@norm_add_sq_real]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  nlinarith

/-- `D_{Φ^*}(v, u) = Φ(\tilde γ) - Φ(∇Φ^*(v)) + ⟪∇Φ^*(v) - \tilde γ, v⟫` for `u ∈ ∂Φ(\tilde γ)`. -/
theorem bregConjAt_eq {c : ℝ} {Φ : 𝒜 → ℝ≥0∞} (H : ConvReg c Φ) {γt us : 𝒜}
    (hsub : IsSubgrad Φ γt us) (v : 𝒜) :
    bregConjAt Φ γt us v = (Φ γt).toReal - (Φ (H.grad v)).toReal + ⟪H.grad v - γt, v⟫ := by
  have c1 : conjR Φ us = ⟪γt, us⟫ - (Φ γt).toReal := by
    simp only [conjR, conjE_eq_of_isSubgrad hsub, EReal.toReal_coe]
  simp only [bregConjAt, c1, H.conjR_eq v, inner_sub_left, inner_sub_right]
  ring

/-- At `x = ∇Φ^*(v)` for `Φ = F + (η/2)‖·‖²`, `v - ηx ∈ ∂F(x)`. -/
theorem subgrad_of_grad {F : 𝒜 → ℝ≥0∞} (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F)
    (hprop : ∃ γ, F γ ≠ ⊤) {η : ℝ} (hη : 0 < η) (v : 𝒜) :
    let H := withRidge_reg hconv hlsc hprop hη
    IsSubgrad F (H.grad v) (v - η • H.grad v) := by
  intro H
  set x := H.grad v
  have hx : F x ≠ ⊤ := (ENNReal.add_ne_top.mp (H.grad_spec v).1).1
  refine ⟨hx, fun γ' hγ' => ?_⟩
  -- For `s ∈ (0,1]`, minimality along the segment and convexity of `F`.
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 →
      (F x).toReal + ⟪v - η • x, γ' - x⟫ - s * (η / 2 * ‖γ' - x‖ ^ 2) ≤ (F γ').toReal := by
    intro s hs0 hs1
    obtain ⟨hm, hcv⟩ := hconv.real le_rfl hγ' hx hs0.le hs1
    set xs := s • γ' + (1 - s) • x
    have exs : xs = x + s • (γ' - x) := by simp only [xs, smul_sub, sub_smul, one_smul]; abel
    have hΦm : withRidge F η xs ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hm, ENNReal.ofReal_ne_top⟩
    have hmin := H.grad_min v xs hΦm
    rw [withRidge_real hη hm, withRidge_real hη hx] at hmin
    rw [exs] at hmin
    simp only [zero_div, zero_mul, add_zero] at hcv
    have hn : ‖x + s • (γ' - x)‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * ⟪x, γ' - x⟫ + s ^ 2 * ‖γ' - x‖ ^ 2 := by
      rw [@norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hn, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hmin
    rw [exs] at hcv
    have hi : ⟪v - η • x, γ' - x⟫ = ⟪γ' - x, v⟫ - η * ⟪x, γ' - x⟫ := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    rw [hi]
    -- `s(F(γ') - F(x)) ≥ s⟪γ'-x, v - ηx⟫ - s²(η/2)‖γ'-x‖²`; divide by `s`.
    have : s * ((F x).toReal + (⟪γ' - x, v⟫ - η * ⟪x, γ' - x⟫) - s * (η / 2 * ‖γ' - x‖ ^ 2)) ≤
        s * (F γ').toReal := by nlinarith
    exact le_of_mul_le_mul_left this hs0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set q := η / 2 * ‖γ' - x‖ ^ 2
  have hq0 : 0 ≤ q := by positivity
  set s := min 1 (ε / (q + 1))
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hk := key s hs0 (min_le_left _ _)
  have : s * q ≤ ε := by
    calc s * q ≤ ε / (q + 1) * q := by gcongr; exact min_le_right _ _
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

--> \item \emph{(Boundary transfer via convexity of $D_{J_\Gamma}$.)}
--> On the event of condition~\emph{(A2)}, for every $\phi \in \mathcal{S}$ on the shell
--> $D_{\Phi^\conj}(L_{\P}\phi, u^\star) = r_0 := \frac{c_\Gamma\epsilon_0^2}{4\kappa^2}\eta_\Gamma$,
--> with $t_0 := \frac{1-\alpha}{4(1+\alpha)} \in [1/12, 1/4]$ and
--> $\Delta_n(\phi) := (L_{\hP} - L_{\P})\phi - (\hat u^\star - u^\star)$,
--> D_{\hat\Phi^\conj}\bigl(L_{\hP}\phi, \hat u^\star\bigr)
-->   \ge \frac{15 t_0}{16}\,r_0
-->       - t_0\sqrt{\frac{2 r_0}{1 - \alpha}}\,\|\Delta_n(\phi)\|_{P,w,*}.
set_option maxHeartbeats 1000000 in
/-- **`\ref{lem:bellman-sandwich}`(2)**, Hilbert instance.
* Population: `F`, `Q` (`\P_{RB}[R_s w₀ δ²]`), `g = ∇F(\tilde γ)`, `u^⋆ = g + η\tilde γ`.
* Sample: `\hat F`, `\hat Q`, `\hat g`, `\hat u^⋆ = \hat g + η\tilde γ`.
* `v = L_\P φ` and `\hat v = \widehat L φ`; `M ≥ ‖Δ_n(φ)‖_{P,w,*}`.
* (A2) is `|\hat Q(δ) - Q(δ)| ≤ \frac12 Q(δ) + \frac{η}{4}‖δ‖²` for all `δ`. -/
theorem bellman_sandwich_two {F Fh : 𝒜 → ℝ≥0∞} (hconv : StrongConvE 0 F)
    (hlsc : LowerSemicontinuous F) (hconvh : StrongConvE 0 Fh) (hlsch : LowerSemicontinuous Fh)
    {η : ℝ} (hη : 0 < η) {γt g gh : 𝒜} (hg : IsSubgrad F γt g) (hgh : IsSubgrad Fh γt gh)
    {supn Q Qh : 𝒜 → ℝ} {κ ε₀ α : ℝ} (hSQ : SupQuad supn Q κ) (hSQh : SupQuad supn Qh κ)
    (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hT : TaylorTwoPoint F γt supn Q ε₀ α) (hTh : TaylorTwoPoint Fh γt supn Qh ε₀ α)
    (hA2 : ∀ δ, |Qh δ - Q δ| ≤ 1 / 2 * Q δ + η / 4 * ‖δ‖ ^ 2)
    (v vh : 𝒜) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ δ, ⟪δ, (vh - v) - ((gh + η • γt) - (g + η • γt))⟫ ≤
      M * Real.sqrt (Q δ + η * ‖δ‖ ^ 2))
    (hshell : bregConjAt (withRidge F η) γt (g + η • γt) v = ε₀ ^ 2 / (4 * κ ^ 2) * η) :
    let t₀ := (1 - α) / (4 * (1 + α))
    let r₀ := ε₀ ^ 2 / (4 * κ ^ 2) * η
    15 * t₀ / 16 * r₀ - t₀ * Real.sqrt (2 * r₀ / (1 - α)) * M ≤
      bregConjAt (withRidge Fh η) γt (gh + η • γt) vh := by
  intro t₀ r₀
  have ht0def : t₀ = (1 - α) / (4 * (1 + α)) := rfl
  have hr0def : r₀ = ε₀ ^ 2 / (4 * κ ^ 2) * η := rfl
  set H := withRidge_reg hconv hlsc ⟨γt, hg.1⟩ hη
  set us := g + η • γt
  set ush := gh + η • γt
  have hκ := hSQ.kappa_pos
  have hα' : 0 < 1 - α := by linarith
  have ht0 : 0 < t₀ := by positivity
  have ht0' : t₀ ≤ 1 / 4 := by
    simp only [t₀]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hr0 : 0 ≤ r₀ := by positivity
  -- `δ^⋆ = ∇Φ^*(v) - \tilde γ`, and `r₀ = Φ(\tilde γ) - Φ(\tilde γ+δ^⋆) + ⟪δ^⋆, v⟫`.
  set x := H.grad v
  set δs := x - γt
  have ex : γt + δs = x := by simp [δs]
  have hxF : F x ≠ ⊤ := (ENNReal.add_ne_top.mp (H.grad_spec v).1).1
  have hr := bregConjAt_eq H (withRidge_subgrad hη hg) v
  rw [hshell] at hr
  rw [withRidge_real hη hg.1, withRidge_real hη hxF] at hr
  -- `‖δ^⋆‖² ≤ 2r₀/η`, so `δ^⋆` is in the tube.
  have hgrow := (H.grad_spec v).2 γt (withRidge_subgrad hη hg).1
  rw [withRidge_real hη hxF, withRidge_real hη hg.1] at hgrow
  have hnδ : η / 2 * ‖δs‖ ^ 2 ≤ r₀ := by
    rw [norm_sub_rev] at hgrow
    have e : ⟪x - γt, v⟫ = ⟪x, v⟫ - ⟪γt, v⟫ := inner_sub_left _ _ _
    simp only [δs] at hr ⊢
    rw [e] at hr
    linarith
  have hδtube : supn δs ≤ ε₀ := by
    have h1 := hSQ.supn_le δs
    have h2 : ‖δs‖ ^ 2 ≤ ε₀ ^ 2 / (2 * κ ^ 2) := by
      have : ‖δs‖ ^ 2 ≤ 2 * r₀ / η := by rw [le_div_iff₀ hη]; linarith
      calc ‖δs‖ ^ 2 ≤ 2 * r₀ / η := this
        _ = ε₀ ^ 2 / (2 * κ ^ 2) := by simp only [r₀]; field_simp; ring
    have h3 : (κ * ‖δs‖) ^ 2 ≤ ε₀ ^ 2 := by
      rw [mul_pow]
      calc κ ^ 2 * ‖δs‖ ^ 2 ≤ κ ^ 2 * (ε₀ ^ 2 / (2 * κ ^ 2)) := by gcongr
        _ ≤ ε₀ ^ 2 := by field_simp; nlinarith [sq_nonneg ε₀]
    have : κ * ‖δs‖ ≤ ε₀ := by nlinarith [norm_nonneg δs, sq_nonneg (κ * ‖δs‖ - ε₀)]
    linarith
  -- `\frac{1-α}{2}N(δ^⋆)² ≤ r₀`, using `v - ηx ∈ ∂F(x)` and the two-point Taylor bound.
  have hsubx : IsSubgrad F (γt + δs) (v - η • x) := by rw [ex]; exact subgrad_of_grad hconv hlsc ⟨γt, hg.1⟩ hη v
  have hTl := hT.lower 0 δs (v - η • x) (by rw [hSQ.supn_zero]; exact hε₀.le) hδtube hsubx
  rw [add_zero, zero_sub, hSQ.Q_neg, ex] at hTl
  have hxsq : ‖x‖ ^ 2 = ‖γt‖ ^ 2 + 2 * ⟪γt, δs⟫ + ‖δs‖ ^ 2 := by
    rw [← ex, @norm_add_sq_real]
  have hN : (1 - α) / 2 * (Q δs + η * ‖δs‖ ^ 2) ≤ r₀ := by
    have e1 : ⟪v - η • x, -δs⟫ = -⟪δs, v⟫ + η * ⟪x, δs⟫ := by
      rw [inner_neg_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      ring
    have e2 : ⟪x, δs⟫ = ⟪γt, δs⟫ + ‖δs‖ ^ 2 := by
      rw [← ex, inner_add_left, real_inner_self_eq_norm_sq]
    rw [e1, e2] at hTl
    have : (1 - α) / 2 * (η * ‖δs‖ ^ 2) ≤ η / 2 * ‖δs‖ ^ 2 := by
      have : 0 ≤ η * ‖δs‖ ^ 2 := by positivity
      nlinarith
    nlinarith
  set N := Real.sqrt (Q δs + η * ‖δs‖ ^ 2)
  have hNsq : N ^ 2 = Q δs + η * ‖δs‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (hSQ.Q_nonneg _) (by positivity))
  have hNle : N ≤ Real.sqrt (2 * r₀ / (1 - α)) := by
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hα']; linarith)
  -- `⟪δ^⋆, v - u^⋆⟫ ≥ r₀ + \frac{1-α}{2}Q(δ^⋆) + \frac{η}{2}‖δ^⋆‖²`.
  have hTl0 := hT.lower δs 0 g hδtube (by rw [hSQ.supn_zero]; exact hε₀.le) (by simpa using hg)
  rw [add_zero, sub_zero, ex] at hTl0
  have hpair : r₀ + (1 - α) / 2 * Q δs + η / 2 * ‖δs‖ ^ 2 ≤ ⟪δs, v - us⟫ := by
    have e : ⟪δs, v - us⟫ = ⟪δs, v⟫ - ⟪g, δs⟫ - η * ⟪γt, δs⟫ := by
      simp only [us, inner_sub_right, inner_add_right, inner_smul_right]
      rw [real_inner_comm g δs, real_inner_comm γt δs]; ring
    have eδ : ⟪H.grad v - γt, v⟫ = ⟪δs, v⟫ := rfl
    have hr' : ⟪δs, v⟫ = r₀ - (F γt).toReal + (F x).toReal + η * ⟪γt, δs⟫ + η / 2 * ‖δs‖ ^ 2 := by
      have h := hr
      rw [eδ, hxsq] at h
      rw [hr0def]
      linear_combination (-1 : ℝ) * h
    rw [e]
    linarith [hr', hTl0]
  -- The sample conjugate at `\hat v`, tested at `t₀ δ^⋆`.
  have hstube : supn (t₀ • δs) ≤ ε₀ := by
    rw [hSQh.supn_smul, abs_of_pos ht0]
    rcases le_or_gt 0 (supn δs) with h | h
    · calc t₀ * supn δs ≤ 1 * supn δs := mul_le_mul_of_nonneg_right (by linarith) h
        _ ≤ ε₀ := by linarith
    · have : t₀ * supn δs ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le h.le
      linarith
  have hFh := hTh.finite _ hstube
  have hsubh := withRidge_subgrad hη hgh
  have Hh := withRidge_reg hconvh hlsch ⟨γt, hgh.1⟩ hη
  have hlow : ⟪γt + t₀ • δs, vh⟫ - (withRidge Fh η (γt + t₀ • δs)).toReal ≤
      conjR (withRidge Fh η) vh :=
    Hh.le_conjR (ENNReal.add_ne_top.mpr ⟨hFh, ENNReal.ofReal_ne_top⟩) vh
  have hsubh' : IsSubgrad (withRidge Fh η) γt ush := hsubh
  have c1 : conjR (withRidge Fh η) ush = ⟪γt, ush⟫ - (withRidge Fh η γt).toReal := by
    simp only [conjR, conjE_eq_of_isSubgrad hsubh', EReal.toReal_coe]
  have hTu := hTh.upper (t₀ • δs) 0 gh hstube (by rw [hSQh.supn_zero]; exact hε₀.le)
    (by simpa using hgh)
  rw [add_zero, sub_zero, hSQh.Q_smul, inner_smul_right] at hTu
  rw [withRidge_real hη hFh] at hlow
  rw [withRidge_real hη hgh.1] at c1
  have hsq2 : ‖γt + t₀ • δs‖ ^ 2 = ‖γt‖ ^ 2 + 2 * t₀ * ⟪γt, δs⟫ + t₀ ^ 2 * ‖δs‖ ^ 2 := by
    rw [@norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hsq2, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hlow
  -- Step 1: the sample Bregman is at least `t₀⟪δ^⋆, \hat v - \hat u^⋆⟫ - (1+α)/2 t₀² \hat Q - (η/2)t₀²‖δ^⋆‖²`.
  have eush : ⟪δs, vh - ush⟫ = ⟪δs, vh⟫ - ⟪gh, δs⟫ - η * ⟪γt, δs⟫ := by
    simp only [ush, inner_sub_right, inner_add_right, inner_smul_right]
    rw [real_inner_comm gh δs, real_inner_comm γt δs]; ring
  have eγ : ⟪γt, vh - ush⟫ = ⟪γt, vh⟫ - ⟪γt, ush⟫ := inner_sub_right _ _ _
  have step1 : t₀ * ⟪δs, vh - ush⟫ - (1 + α) / 2 * (t₀ ^ 2 * Qh δs) - η / 2 * (t₀ ^ 2 * ‖δs‖ ^ 2) ≤
      bregConjAt (withRidge Fh η) γt ush vh := by
    simp only [bregConjAt]
    rw [c1, eγ, eush]
    linarith [hlow, hTu]
  -- Step 2: `⟪δ^⋆, \hat v - \hat u^⋆⟫ = ⟪δ^⋆, v - u^⋆⟫ + ⟪δ^⋆, Δ⟫ ≥ ⟪δ^⋆, v - u^⋆⟫ - MN`.
  have hΔ : ⟪δs, vh - ush⟫ = ⟪δs, v - us⟫ + ⟪δs, (vh - v) - (ush - us)⟫ := by
    rw [← inner_add_right]; congr 1; abel
  have hMneg := hM (-δs)
  rw [hSQ.Q_neg, norm_neg, inner_neg_left] at hMneg
  have step2 : ⟪δs, v - us⟫ - M * N ≤ ⟪δs, vh - ush⟫ := by rw [hΔ]; linarith
  -- Step 3: combine with `hpair`, (A2) and the coefficient bounds.
  have hQh : Qh δs ≤ 3 / 2 * Q δs + η / 4 * ‖δs‖ ^ 2 := by
    have := (abs_le.mp (hA2 δs)).2; linarith
  have hQ0 := hSQ.Q_nonneg δs
  have hδ0 : 0 ≤ ‖δs‖ ^ 2 := sq_nonneg _
  have hMN : M * N ≤ M * Real.sqrt (2 * r₀ / (1 - α)) := mul_le_mul_of_nonneg_left hNle hM0
  have hta : t₀ * (1 + α) = (1 - α) / 4 := by rw [ht0def]; field_simp
  have hα1' : 0 ≤ 1 - α := hα'.le
  have hηn : 0 ≤ η * ‖δs‖ ^ 2 := mul_nonneg hη.le hδ0
  -- `(1+α)/2 t₀² \hat Q ≤ t₀ (1-α)/2 Q + t₀ (η/8)‖δ^⋆‖²`.
  have hQterm : (1 + α) / 2 * (t₀ ^ 2 * Qh δs) ≤
      t₀ * ((1 - α) / 2) * Q δs + t₀ * (η / 8) * ‖δs‖ ^ 2 := by
    have h1 : (1 + α) / 2 * (t₀ ^ 2 * Qh δs) ≤
        (1 + α) / 2 * (t₀ ^ 2 * (3 / 2 * Q δs + η / 4 * ‖δs‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQh (sq_nonneg _)) (by linarith)
    have h2 : (1 + α) / 2 * (t₀ ^ 2 * (3 / 2 * Q δs + η / 4 * ‖δs‖ ^ 2)) =
        t₀ * (t₀ * (1 + α)) * (3 / 4 * Q δs) + t₀ * (t₀ * (1 + α)) * (η / 8 * ‖δs‖ ^ 2) := by ring
    rw [h2, hta] at h1
    have a1 : (1 - α) / 4 * (3 / 4 * Q δs) ≤ (1 - α) / 2 * Q δs := by
      have : (1 - α) / 4 * (3 / 4) ≤ (1 - α) / 2 := by linarith
      calc (1 - α) / 4 * (3 / 4 * Q δs) = (1 - α) / 4 * (3 / 4) * Q δs := by ring
        _ ≤ (1 - α) / 2 * Q δs := mul_le_mul_of_nonneg_right this hQ0
    have a2 : (1 - α) / 4 * (η / 8 * ‖δs‖ ^ 2) ≤ η / 8 * ‖δs‖ ^ 2 := by
      have hc : (1 - α) / 4 ≤ 1 := by linarith
      calc (1 - α) / 4 * (η / 8 * ‖δs‖ ^ 2) ≤ 1 * (η / 8 * ‖δs‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = η / 8 * ‖δs‖ ^ 2 := one_mul _
    have b1 := mul_le_mul_of_nonneg_left a1 ht0.le
    have b2 := mul_le_mul_of_nonneg_left a2 ht0.le
    have e3 : t₀ * ((1 - α) / 4) * (3 / 4 * Q δs) = t₀ * ((1 - α) / 4 * (3 / 4 * Q δs)) := by ring
    have e4 : t₀ * ((1 - α) / 4) * (η / 8 * ‖δs‖ ^ 2) = t₀ * ((1 - α) / 4 * (η / 8 * ‖δs‖ ^ 2)) := by
      ring
    have e5 : t₀ * ((1 - α) / 2 * Q δs) = t₀ * ((1 - α) / 2) * Q δs := by ring
    have e6 : t₀ * (η / 8 * ‖δs‖ ^ 2) = t₀ * (η / 8) * ‖δs‖ ^ 2 := by ring
    linarith
  have hηterm : η / 2 * (t₀ ^ 2 * ‖δs‖ ^ 2) ≤ t₀ * (η / 8) * ‖δs‖ ^ 2 := by
    have inner : t₀ * (η / 2 * ‖δs‖ ^ 2) ≤ η / 8 * ‖δs‖ ^ 2 :=
      calc t₀ * (η / 2 * ‖δs‖ ^ 2) ≤ 1 / 4 * (η / 2 * ‖δs‖ ^ 2) :=
            mul_le_mul_of_nonneg_right ht0' (by positivity)
        _ = η / 8 * ‖δs‖ ^ 2 := by ring
    calc η / 2 * (t₀ ^ 2 * ‖δs‖ ^ 2) = t₀ * (t₀ * (η / 2 * ‖δs‖ ^ 2)) := by ring
      _ ≤ t₀ * (η / 8 * ‖δs‖ ^ 2) := mul_le_mul_of_nonneg_left inner ht0.le
      _ = t₀ * (η / 8) * ‖δs‖ ^ 2 := by ring
  have hpair' := mul_le_mul_of_nonneg_left hpair ht0.le
  have hstep2' := mul_le_mul_of_nonneg_left step2 ht0.le
  have hMN' := mul_le_mul_of_nonneg_left hMN ht0.le
  have hr16 : 15 * t₀ / 16 * r₀ ≤ t₀ * r₀ :=
    mul_le_mul_of_nonneg_right (by linarith) hr0
  calc 15 * t₀ / 16 * r₀ - t₀ * Real.sqrt (2 * r₀ / (1 - α)) * M
      ≤ t₀ * r₀ - t₀ * (M * N) := by linarith
    _ ≤ t₀ * ⟪δs, vh - ush⟫ - (1 + α) / 2 * (t₀ ^ 2 * Qh δs) - η / 2 * (t₀ ^ 2 * ‖δs‖ ^ 2) := by
        have e1 : t₀ * (r₀ + (1 - α) / 2 * Q δs + η / 2 * ‖δs‖ ^ 2) =
            t₀ * r₀ + t₀ * ((1 - α) / 2) * Q δs + t₀ * (η / 2) * ‖δs‖ ^ 2 := by ring
        have e2 : t₀ * (⟪δs, v - us⟫ - M * N) = t₀ * ⟪δs, v - us⟫ - t₀ * (M * N) := by ring
        rw [e1] at hpair'
        rw [e2] at hstep2'
        have : 0 ≤ t₀ * (η / 4) * ‖δs‖ ^ 2 := by positivity
        linarith
    _ ≤ bregConjAt (withRidge Fh η) γt ush vh := step1

end SurvivalDynamics

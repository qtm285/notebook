import CoreBalancing

/-!
# `\ref{thm:bellman-balancing}`: the asymptotic statement (M1a)

Narrower: Hilbert/RKHS instance used by the theorems.
* `J_{\mathcal A} = (η/2)‖·‖²`, `η_{\mathcal A} = η`, `c_{\mathcal A} = 1`, `Ψ_{\mathcal A} = ½‖·‖²`.
* The population problem `(D_\P, F, Q)` is fixed. The sample problem `(\widehat D, \hat F, \hat Q)` is a
  function of the sample `ω ∈ Ω_n`, drawn from `P_n`.

**Conclusions** (1), (2) and the first two of (3) are proved here:
* every minimizing sequence eventually lies in `\mathcal D_n`, with `limsup D_{\hat Φ^*} = o_p(η)`;
* `\hat b(\hat γ) = o_p(n^{-1/2})`;
* `‖\hat γ - \tilde γ‖_{\mathcal A} = o_p(1)`;
* `‖\hat γ - γ_ψ‖_{\mathcal A} = O_p(1)`.

The `L_2(m)` and `sup_{supp m}` clauses of (3) need the population convergence `\tilde γ → γ_ψ` in
`L_2(m)`. That requires local strong convexity of `χ` along the segment from `\tilde γ` to `γ_ψ`,
and is left for the RKHS layer of M1e. It is not part of this file.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
variable {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]

/-- **Choice of a single smallness level.** For every `ε > 0` there is `c ∈ (0, 1]` such that all
levels `x₁, x₃₄, x₂, x₅ ∈ [0, c]` meet the three smallness conditions of `BalancingEvent` (after
scaling by `√η` or `η`), and `(x₁+x₃₄)²/(1-α) + x₂ + x₅ ≤ ε`. -/
theorem exists_small_level {α ε₀ κ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε₀ : 0 < ε₀) (hκ : 0 < κ)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x₁ x₃₄ x₂ x₅ : ℝ, 0 ≤ x₁ → x₁ ≤ c → 0 ≤ x₃₄ → x₃₄ ≤ c →
      0 ≤ x₂ → x₂ ≤ c → 0 ≤ x₅ → x₅ ≤ c →
      Real.sqrt 2 * (x₁ + x₃₄) < (1 - α) * ε₀ / (2 * κ) ∧
      x₁ ^ 2 / (2 * (1 - α)) < ε₀ ^ 2 / (4 * κ ^ 2) ∧
      (x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅ <
        min (15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2)) -
          (1 - α) / (4 * (1 + α)) * (ε₀ / (κ * Real.sqrt (2 * (1 - α)))) * x₃₄) (1 / 2) ∧
      (x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅ ≤ ε := by
  have hα' : 0 < 1 - α := by linarith
  set A1 := (1 - α) * ε₀ / (2 * κ)
  set A2 := ε₀ ^ 2 / (4 * κ ^ 2)
  set t₀ := (1 - α) / (4 * (1 + α))
  set B := 15 * t₀ / 16 * A2
  set T := t₀ * (ε₀ / (κ * Real.sqrt (2 * (1 - α))))
  set L := 4 / (1 - α) + 2
  have hA1 : 0 < A1 := by positivity
  have hA2 : 0 < A2 := by positivity
  have ht₀ : 0 < t₀ := by positivity
  have hB : 0 < B := by positivity
  have hT : 0 ≤ T := by positivity
  have hL : 0 < L := by positivity
  set c := min (min (min 1 (A1 / 4)) (A2 * (1 - α))) (min (min (B / (2 * (L + 2 * T)))
    (1 / (4 * L))) (ε / L))
  have hc0 : 0 < c := by
    simp only [c]
    refine lt_min (lt_min (lt_min one_pos (by positivity)) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  have hc1 : c ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcA1 : c ≤ A1 / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcA2 : c ≤ A2 * (1 - α) := (min_le_left _ _).trans (min_le_right _ _)
  have hcB : c ≤ B / (2 * (L + 2 * T)) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcL : c ≤ 1 / (4 * L) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcε : c ≤ ε / L := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, hc1, fun x₁ x₃₄ x₂ x₅ h1 h1' h3 h3' h2 h2' h5 h5' => ?_⟩
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- the common upper bound `(x₁+x₃₄)²/(1-α) + x₂ + x₅ ≤ cL`
  have hsum : (x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅ ≤ c * L := by
    have hx : (x₁ + x₃₄) ^ 2 ≤ 4 * c := by nlinarith
    have : (x₁ + x₃₄) ^ 2 / (1 - α) ≤ 4 * c / (1 - α) := by gcongr
    have e : c * L = 4 * c / (1 - α) + 2 * c := by simp only [L]; field_simp
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : x₁ + x₃₄ ≤ A1 / 2 := by linarith
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    calc Real.sqrt 2 * (x₁ + x₃₄) ≤ Real.sqrt 2 * (A1 / 2) := mul_le_mul_of_nonneg_left this hs0
      _ < 2 * (A1 / 2) := by gcongr
      _ = A1 := by ring
  · have hx1 : x₁ ^ 2 ≤ x₁ := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    have : x₁ ≤ A2 * (1 - α) := h1'.trans hcA2
    nlinarith
  · refine lt_min ?_ ?_
    · have h34 : T * x₃₄ ≤ T * c := mul_le_mul_of_nonneg_left h3' hT
      have : c * L + T * c ≤ B / 2 := by
        have := hcB
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith
      have e : (1 - α) / (4 * (1 + α)) * (ε₀ / (κ * Real.sqrt (2 * (1 - α)))) * x₃₄ = T * x₃₄ := by
        simp only [T, t₀]
      rw [e]
      have : 15 * t₀ / 16 * A2 = B := rfl
      simp only [A2, t₀] at this ⊢
      linarith
    · have : c * L ≤ 1 / 4 := by
        have := hcL; rw [le_div_iff₀ (by positivity)] at this; linarith
      linarith
  · have : c * L ≤ ε := by have := hcε; rw [le_div_iff₀ hL] at this; linarith
    linarith


/-- `withRidge F η = F + η Ψ` with `Ψ = ½‖·‖²`. -/
theorem withRidge_eq (F : 𝒜 → ℝ≥0∞) {η : ℝ} (hη : 0 ≤ η) :
    withRidge F η = fun γ => F γ + ENNReal.ofReal η * ENNReal.ofReal (1 / 2 * ‖γ‖ ^ 2) := by
  funext γ
  simp only [withRidge]
  rw [← ENNReal.ofReal_mul hη]; congr 2; ring

/-- **Population side** (`\ref{lem:bellman-offset}`(3), "Hence"). Let `\tilde γ` minimize the
population primal `Φ + b²/(2η)` with ridge `Φ = F + (η_J/2)‖·‖²`, `0 < η_J ≤ η`, and let `γ_ψ`
balance exactly with the score source condition. Then `a_{pop} ≤ 2ηS_ψ`, `R = a_{pop}/η ≤ 2S_ψ` and
`‖\tilde γ‖² ≤ ‖γ_ψ‖² + 2(η/η_J)ρ(φ^⋆)²`, where `S_ψ = (½‖γ_ψ‖² + ρ(φ^⋆)²)^{1/2}`. -/
theorem population_bounds {Dp : DualData 𝒜 𝒮} {F : 𝒜 → ℝ≥0∞} {η ηJ : ℝ} (hη : 0 < η) (hηJ : 0 < ηJ)
    (hJη : ηJ ≤ η) {γt γψ gψ : 𝒜}
    {φstar : 𝒮} (hmin : ∀ γ, Dp.primal (withRidge F ηJ) η γt ≤ Dp.primal (withRidge F ηJ) η γ)
    (hFψ : F γψ ≠ ⊤) (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad F γψ gψ) (hsource : Dp.L φstar = gψ) :
    Dp.bias γt ≠ ⊤ ∧
    (Dp.bias γt).toReal ≤ 2 * η * Real.sqrt (1 / 2 * ‖γψ‖ ^ 2 + Dp.ρ φstar ^ 2) ∧
    (Dp.bias γt).toReal / η ≤ 2 * Real.sqrt (1 / 2 * ‖γψ‖ ^ 2 + Dp.ρ φstar ^ 2) ∧
    ‖γt‖ ^ 2 ≤ ‖γψ‖ ^ 2 + 2 * (η / ηJ) * Dp.ρ φstar ^ 2 := by
  have e := withRidge_eq F hηJ.le
  have hmin' : Dp.primal (fun γ => F γ + ENNReal.ofReal ηJ * ENNReal.ofReal (1 / 2 * ‖γ‖ ^ 2)) η γt ≤
      Dp.primal (fun γ => F γ + ENNReal.ofReal ηJ * ENNReal.ofReal (1 / 2 * ‖γ‖ ^ 2)) η γψ := by
    rw [← e]; exact hmin γψ
  obtain ⟨hFt, -, hbt, h⟩ :=
    bellman_offset_three hηJ hη hmin' hFψ ENNReal.ofReal_ne_top hbψ hgψ hsource
  have hD : 0 ≤ bregman (fun γ => (F γ).toReal) gψ γt γψ := by
    have := hgψ.2 γt hFt
    simp only [bregman]; linarith
  have e1 : (ENNReal.ofReal (1 / 2 * ‖γψ‖ ^ 2)).toReal = 1 / 2 * ‖γψ‖ ^ 2 :=
    ENNReal.toReal_ofReal (by positivity)
  have e2 : (ENNReal.ofReal (1 / 2 * ‖γt‖ ^ 2)).toReal = 1 / 2 * ‖γt‖ ^ 2 :=
    ENNReal.toReal_ofReal (by positivity)
  rw [e1, e2] at h
  set a := (Dp.bias γt).toReal
  set S := 1 / 2 * ‖γψ‖ ^ 2 + Dp.ρ φstar ^ 2
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hρ0 : 0 ≤ Dp.ρ φstar ^ 2 := sq_nonneg _
  have hS : 0 ≤ S := by positivity
  have hsq : a ^ 2 ≤ (2 * η) ^ 2 * S := by
    have h4 : a ^ 2 / (4 * η) ≤ ηJ * (1 / 2 * ‖γψ‖ ^ 2) + η * Dp.ρ φstar ^ 2 := by
      have : 0 ≤ ηJ * (1 / 2 * ‖γt‖ ^ 2) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h4
    have hψ0 : 0 ≤ 1 / 2 * ‖γψ‖ ^ 2 := by positivity
    calc a ^ 2 ≤ (ηJ * (1 / 2 * ‖γψ‖ ^ 2) + η * Dp.ρ φstar ^ 2) * (4 * η) := h4
      _ ≤ (η * (1 / 2 * ‖γψ‖ ^ 2) + η * Dp.ρ φstar ^ 2) * (4 * η) := by
          have := mul_le_mul_of_nonneg_right hJη hψ0
          have h4η : 0 ≤ 4 * η := by positivity
          nlinarith
      _ = (2 * η) ^ 2 * S := by simp only [S]; ring
  have hroot : a ≤ 2 * η * Real.sqrt S := by
    rw [← Real.sqrt_sq ha, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * η), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨hbt, hroot, ?_, ?_⟩
  · rw [div_le_iff₀ hη]; linarith
  · have h5 : ηJ * (1 / 2 * ‖γt‖ ^ 2) ≤ ηJ * (1 / 2 * ‖γψ‖ ^ 2) + η * Dp.ρ φstar ^ 2 := by
      have : 0 ≤ a ^ 2 / (4 * η) := by positivity
      linarith
    have h6 : ‖γt‖ ^ 2 ≤ ‖γψ‖ ^ 2 + 2 * (η * Dp.ρ φstar ^ 2) / ηJ := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hηJ]; nlinarith
    calc ‖γt‖ ^ 2 ≤ ‖γψ‖ ^ 2 + 2 * (η * Dp.ρ φstar ^ 2) / ηJ := h6
      _ = ‖γψ‖ ^ 2 + 2 * (η / ηJ) * Dp.ρ φstar ^ 2 := by ring

/-- `\sqrt{2r₀/(1-α)} = \frac{ε₀}{κ\sqrt{2(1-α)}}\sqrt η` for `r₀ = \frac{ε₀²}{4κ²}η`. -/
theorem sqrt_r0 {ε₀ κ α η : ℝ} (hε₀ : 0 < ε₀) (hκ : 0 < κ) (hα : α < 1) (_hη : 0 ≤ η) :
    Real.sqrt (2 * (ε₀ ^ 2 / (4 * κ ^ 2) * η) / (1 - α)) =
      ε₀ / (κ * Real.sqrt (2 * (1 - α))) * Real.sqrt η := by
  have hα' : 0 < 1 - α := by linarith
  have hs : 0 < Real.sqrt (2 * (1 - α)) := Real.sqrt_pos.mpr (by positivity)
  rw [show 2 * (ε₀ ^ 2 / (4 * κ ^ 2) * η) / (1 - α) =
      (ε₀ / (κ * Real.sqrt (2 * (1 - α)))) ^ 2 * η by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **On the good event, the deterministic hypotheses hold.** If the rescaled levels
`x₁ = e₁/√η`, `x₃₄ = (e₃+e₄)/√η`, `x₂ = e₂/η` and `x₅ = e₅/η` lie in `[0, c]`, with `c` from
`exists_small_level` for the target `ε`, then `BalancingEvent` holds and `sm ≤ εη`. -/
theorem event_of_good {Dh Dp : DualData 𝒜 𝒮} {F Fh : 𝒜 → ℝ≥0∞} {η ηJ : ℝ} {γt g gh : 𝒜}
    {supn Q Qh : 𝒜 → ℝ} {κ ε₀ α M : ℝ} {q : 𝒮} {e₁ e₂ e₃ e₄ e₅ c ε : ℝ}
    (hρ : Dh.ρ = Dp.ρ) (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F)
    (hconvh : StrongConvE 0 Fh) (hlsch : LowerSemicontinuous Fh) (hη : 0 < η) (hηJ : 0 < ηJ) (hJη : ηJ ≤ η)
    (hsub : IsSubgrad F γt g) (hsubh : IsSubgrad Fh γt gh) (hSQ : SupQuad supn Q κ)
    (hSQh : SupQuad supn Qh κ) (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hT : TaylorTwoPoint F γt supn Q ε₀ α) (hTh : TaylorTwoPoint Fh γt supn Qh ε₀ α)
    (hA2 : ∀ δ, |Qh δ - Q δ| ≤ 1 / 2 * Q δ + ηJ / 4 * ‖δ‖ ^ 2)
    (hbfin : Dp.bias γt ≠ ⊤) (hMgt : (Dp.bias γt).toReal / η + 1 < M)
    (hq : Dp.ρ q ≤ (Dp.bias γt).toReal / η)
    (he : 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃ ∧ 0 ≤ e₄ ∧ 0 ≤ e₅)
    (h3a : ∀ δ, ⟪δ, Dp.L q - (g + ηJ • γt)⟫ ≤ e₁ * Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2))
    (h3b : (Dp.bias γt).toReal * ((Dp.bias γt).toReal / η) - Dp.ell γt q ≤ e₂)
    (h3c : ∀ δ, ⟪δ, (Dh.L q - Dp.L q) - ((gh + ηJ • γt) - (g + ηJ • γt))⟫ ≤
      e₃ * Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2))
    (h3d : ∀ φ, bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L φ) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * ηJ →
      Dp.ρ φ ≤ M → ∀ δ, ⟪δ, Dh.L (φ - q) - Dp.L (φ - q)⟫ ≤ e₄ * Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2))
    (h3e : ∀ φ, bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L φ) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * ηJ →
      Dp.ρ φ ≤ M → |Tn Dh Dp γt (φ - q)| ≤ e₅)
    (hc : ∀ x₁ x₃₄ x₂ x₅ : ℝ, 0 ≤ x₁ → x₁ ≤ c → 0 ≤ x₃₄ → x₃₄ ≤ c →
      0 ≤ x₂ → x₂ ≤ c → 0 ≤ x₅ → x₅ ≤ c →
      Real.sqrt 2 * (x₁ + x₃₄) < (1 - α) * ε₀ / (2 * κ) ∧
      x₁ ^ 2 / (2 * (1 - α)) < ε₀ ^ 2 / (4 * κ ^ 2) ∧
      (x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅ <
        min (15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2)) -
          (1 - α) / (4 * (1 + α)) * (ε₀ / (κ * Real.sqrt (2 * (1 - α)))) * x₃₄) (1 / 2) ∧
      (x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅ ≤ ε)
    (hx₁ : e₁ / Real.sqrt ηJ ≤ c) (hx₃₄ : (e₃ + e₄) / Real.sqrt ηJ ≤ c) (hx₂ : e₂ / ηJ ≤ c)
    (hx₅ : e₅ / ηJ ≤ c) :
    BalancingEvent Dh Dp F Fh η ηJ γt g gh supn Q Qh κ ε₀ α M q e₁ e₂ e₃ e₄ e₅ ∧
      (e₁ + e₃) ^ 2 / (1 - α) + e₂ + e₅ ≤ ε * ηJ := by
  obtain ⟨he1, he2, he3, he4, he5⟩ := he
  have hκ := hSQ.kappa_pos
  have hα' : 0 < 1 - α := by linarith
  have hs : 0 < Real.sqrt ηJ := Real.sqrt_pos.mpr hηJ
  have hsη : Real.sqrt ηJ * Real.sqrt ηJ = ηJ := Real.mul_self_sqrt hηJ.le
  set x₁ := e₁ / Real.sqrt ηJ
  set x₃₄ := (e₃ + e₄) / Real.sqrt ηJ
  set x₂ := e₂ / ηJ
  set x₅ := e₅ / ηJ
  have ex₁ : e₁ = x₁ * Real.sqrt ηJ := by simp only [x₁]; field_simp
  have ex₃₄ : e₃ + e₄ = x₃₄ * Real.sqrt ηJ := by simp only [x₃₄]; field_simp
  have ex₂ : e₂ = x₂ * ηJ := by simp only [x₂]; field_simp
  have ex₅ : e₅ = x₅ * ηJ := by simp only [x₅]; field_simp
  obtain ⟨c1, c2, c3, c4⟩ := hc x₁ x₃₄ x₂ x₅ (by positivity) hx₁ (by positivity) hx₃₄ (by positivity)
    hx₂ (by positivity) hx₅
  have h13 : e₁ + e₃ ≤ (x₁ + x₃₄) * Real.sqrt ηJ := by
    have : (x₁ + x₃₄) * Real.sqrt ηJ = e₁ + (e₃ + e₄) := by rw [add_mul, ← ex₁, ← ex₃₄]
    linarith
  have h13sq : (e₁ + e₃) ^ 2 ≤ (x₁ + x₃₄) ^ 2 * ηJ := by
    have := pow_le_pow_left₀ (by linarith) h13 2
    rwa [mul_pow, Real.sq_sqrt hηJ.le] at this
  have hsm : (e₁ + e₃) ^ 2 / (1 - α) + e₂ + e₅ ≤ ((x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅) * ηJ := by
    have : (e₁ + e₃) ^ 2 / (1 - α) ≤ (x₁ + x₃₄) ^ 2 * ηJ / (1 - α) := by gcongr
    rw [ex₂, ex₅]
    have e : ((x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅) * ηJ =
        (x₁ + x₃₄) ^ 2 * ηJ / (1 - α) + x₂ * ηJ + x₅ * ηJ := by ring
    rw [e]; linarith
  refine ⟨⟨hρ, hconv, hlsc, hconvh, hlsch, hη, hηJ, hsub, hsubh, hSQ, hSQh, hε₀, hα0, hα1, hT, hTh,
    hA2, hbfin, hMgt, hq, ⟨he1, he2, he3, he4, he5⟩, h3a, h3b, h3c, h3d, h3e, ?_, ?_, ?_⟩, ?_⟩
  · -- small1
    have : Real.sqrt 2 * (e₁ + e₃) ≤ Real.sqrt 2 * ((x₁ + x₃₄) * Real.sqrt ηJ) :=
      mul_le_mul_of_nonneg_left h13 (Real.sqrt_nonneg _)
    have h2 : Real.sqrt 2 * (x₁ + x₃₄) * Real.sqrt ηJ < (1 - α) * ε₀ / (2 * κ) * Real.sqrt ηJ :=
      mul_lt_mul_of_pos_right c1 hs
    have e : (1 - α) * ε₀ * Real.sqrt ηJ / (2 * κ) = (1 - α) * ε₀ / (2 * κ) * Real.sqrt ηJ := by ring
    rw [e]; nlinarith
  · -- small2
    have h2 : x₁ ^ 2 / (2 * (1 - α)) * ηJ < ε₀ ^ 2 / (4 * κ ^ 2) * ηJ := mul_lt_mul_of_pos_right c2 hηJ
    have e : e₁ ^ 2 / (2 * (1 - α)) = x₁ ^ 2 / (2 * (1 - α)) * ηJ := by
      rw [ex₁, mul_pow, Real.sq_sqrt hηJ.le]; ring
    rw [e]; exact h2
  · -- small3
    have hr := sqrt_r0 hε₀ hκ hα1 hηJ.le
    rw [hr]
    have e1 : (1 - α) / (4 * (1 + α)) * (ε₀ / (κ * Real.sqrt (2 * (1 - α))) * Real.sqrt ηJ) * (e₃ + e₄) =
        ((1 - α) / (4 * (1 + α)) * (ε₀ / (κ * Real.sqrt (2 * (1 - α)))) * x₃₄) * ηJ := by
      rw [ex₃₄]
      calc _ = ((1 - α) / (4 * (1 + α)) * (ε₀ / (κ * Real.sqrt (2 * (1 - α)))) * x₃₄) *
            (Real.sqrt ηJ * Real.sqrt ηJ) := by ring
        _ = _ := by rw [hsη]
    have e2 : 15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ) =
        15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2)) * ηJ := by ring
    rw [e1, e2, ← sub_mul]
    calc _ ≤ ((x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅) * ηJ := hsm
      _ < min (15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2)) -
            (1 - α) / (4 * (1 + α)) * (ε₀ / (κ * Real.sqrt (2 * (1 - α)))) * x₃₄) (1 / 2) * ηJ :=
          mul_lt_mul_of_pos_right c3 hηJ
      _ = min ((15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2)) -
            (1 - α) / (4 * (1 + α)) * (ε₀ / (κ * Real.sqrt (2 * (1 - α)))) * x₃₄) * ηJ) (1 / 2 * ηJ) :=
          min_mul_of_nonneg _ _ hηJ.le
      _ ≤ _ := min_le_min le_rfl (by linarith)
  · calc _ ≤ ((x₁ + x₃₄) ^ 2 / (1 - α) + x₂ + x₅) * ηJ := hsm
      _ ≤ ε * ηJ := mul_le_mul_of_nonneg_right c4 hηJ.le

-- Auxiliary normalization b²/(2η_b). The paper uses η_b = 2η below.
/-- **`\ref{thm:bellman-balancing}`**, Hilbert/RKHS instance: conclusions (1), (2), and from (3)
`‖\hat γ - \tilde γ‖_{\mathcal A} = o_p(1)` and `‖\hat γ - γ_ψ‖_{\mathcal A} = O_p(1)`.

Encoding of the hypotheses.
* "`χ` is `C²` …" enters through the Taylor hypotheses `hT`, `hTh`, the two-point sandwich on the
  `ε₀`-tube around `\tilde γ_n`. `CoreRKHS.taylorTwoPoint_rkhs` proves them from the printed
  conditions on `χ` in the RKHS instance.
* "`\tilde γ(supp m)` eventually inside a compact subset of `U₀`" is what makes the Taylor
  hypotheses available for every `n`.
* The `\ref{lem:bellman-duality}` hypotheses of the sample problem are `Hs`.
* (A2) is `hA2`.
* (A3) consists of the anchor `q_n` with `ρ(q_n) ≤ R_n`, the levels `e₁, …, e₅` bounding the
  printed quantities (`h3a`–`h3e`), and their printed rates (`r1`, `r2`, `r34`, `r5`).
* (A1) is not used by the printed proof of this theorem, which agrees with `CoreBalancing.main`.
  It is used in `\ref{lem:bellman-chevet}`.
* The `L_2(m)` and `sup_{supp m}` clauses of (3) are not stated here; see the file header. -/
theorem bellman_balancing
    {Ωs : ℕ → Type} [∀ n, MeasurableSpace (Ωs n)] (Ps : ∀ n, Measure (Ωs n))
    [∀ n, IsProbabilityMeasure (Ps n)]
    (Dp : DualData 𝒜 𝒮) (Dh : ∀ n, Ωs n → DualData 𝒜 𝒮)
    (F : 𝒜 → ℝ≥0∞) (Fh : ∀ n, Ωs n → 𝒜 → ℝ≥0∞) (η ηJ : ℕ → ℝ) (γt g : ℕ → 𝒜) (gh : ∀ n, Ωs n → 𝒜)
    (supn : 𝒜 → ℝ) (Q : ℕ → 𝒜 → ℝ) (Qh : ∀ n, Ωs n → 𝒜 → ℝ) (κ ε₀ α M : ℝ)
    (γψ gψ : 𝒜) (φstar : 𝒮) (q : ℕ → 𝒮)
    (e₁ e₂ : ℕ → ℝ) (e₃ e₄ e₅ : ∀ n, Ωs n → ℝ)
    (hρ : ∀ n ω, (Dh n ω).ρ = Dp.ρ) (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F)
    (hconvh : ∀ n ω, StrongConvE 0 (Fh n ω)) (hlsch : ∀ n ω, LowerSemicontinuous (Fh n ω))
    (hη : ∀ n, 0 < η n) (hηJ : ∀ n, 0 < ηJ n) (hJη : ∀ n, ηJ n ≤ η n)
    (θ : ℝ) (hθ : ∀ n, η n ≤ θ * ηJ n)
    --> Take $\eta = \eta_{\mathcal{A}} = o(n^{-1/2})$
    (hηn : Tendsto (fun n : ℕ => Real.sqrt n * η n) atTop (𝓝 0))
    (hsub : ∀ n, IsSubgrad F (γt n) (g n)) (hsubh : ∀ n ω, IsSubgrad (Fh n ω) (γt n) (gh n ω))
    (hSQ : ∀ n, SupQuad supn (Q n) κ) (hSQh : ∀ n ω, SupQuad supn (Qh n ω) κ)
    (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hT : ∀ n, TaylorTwoPoint F (γt n) supn (Q n) ε₀ α)
    (hTh : ∀ n ω, TaylorTwoPoint (Fh n ω) (γt n) supn (Qh n ω) ε₀ α)
    -- `\tilde γ_n` is the population minimizer.
    (hmin : ∀ n γ, Dp.primal (withRidge F (ηJ n)) (η n) (γt n) ≤ Dp.primal (withRidge F (ηJ n)) (η n) γ)
    --> assume $\griesz \in \operatorname{dom}(\Psi_{\mathcal{A}})$, the score source condition
    (hFψ : F γψ ≠ ⊤) (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad F γψ gψ) (hsource : Dp.L φstar = gψ)
    --> and $M > \sup_n R + 1$
    (hM : 2 * Real.sqrt (1 / 2 * ‖γψ‖ ^ 2 + Dp.ρ φstar ^ 2) + 1 < M)
    -- The sample problem satisfies `\ref{lem:bellman-duality}` on an event `Gd n` of probability
    -- tending to one; `γhat` is its minimizer there and arbitrary off it.
    (Gd : ∀ n, Set (Ωs n)) (hGd : Tendsto (fun n => Ps n (Gd n)ᶜ) atTop (𝓝 0))
    (Hs : ∀ n ω, ω ∈ Gd n → DualityHyp (Dh n ω) (ηJ n) (withRidge (Fh n ω) (ηJ n)) (η n))
    (γhat : ∀ n, Ωs n → 𝒜) (hγhat : ∀ n ω (h : ω ∈ Gd n), γhat n ω = (Hs n ω h).γhat)
    --> \item \emph{(A2) Empirical $L_2$ equivalence on $\mathcal{A}$:} With probability tending to $1$, …
    (hA2 : Tendsto (fun n => Ps n {ω | ¬ ∀ δ, |Qh n ω δ - Q n δ| ≤ 1 / 2 * Q n δ + ηJ n / 4 * ‖δ‖ ^ 2})
      atTop (𝓝 0))
    --> \item \emph{(A3) Population anchor and localized fluctuations:} There is a deterministic anchor
    --> $q \in \mathcal{S}$ with $\rho(q) \le R$, …
    (hq : ∀ n, Dp.ρ (q n) ≤ (Dp.bias (γt n)).toReal / η n)
    (he₁ : ∀ n, 0 ≤ e₁ n) (he₂ : ∀ n, 0 ≤ e₂ n)
    (he₃ : ∀ n ω, 0 ≤ e₃ n ω) (he₄ : ∀ n ω, 0 ≤ e₄ n ω) (he₅ : ∀ n ω, 0 ≤ e₅ n ω)
    (h3a : ∀ n δ, ⟪δ, Dp.L (q n) - (g n + ηJ n • γt n)⟫ ≤ e₁ n * Real.sqrt (Q n δ + ηJ n * ‖δ‖ ^ 2))
    (h3b : ∀ n, (Dp.bias (γt n)).toReal * ((Dp.bias (γt n)).toReal / η n) - Dp.ell (γt n) (q n) ≤ e₂ n)
    (h3c : ∀ n ω δ, ⟪δ, ((Dh n ω).L (q n) - Dp.L (q n)) - ((gh n ω + ηJ n • γt n) - (g n + ηJ n • γt n))⟫ ≤
      e₃ n ω * Real.sqrt (Q n δ + ηJ n * ‖δ‖ ^ 2))
    (h3d : ∀ n ω φ, bregConjAt (withRidge F (ηJ n)) (γt n) (g n + ηJ n • γt n) (Dp.L φ) ≤
      ε₀ ^ 2 / (4 * κ ^ 2) * ηJ n → Dp.ρ φ ≤ M →
      ∀ δ, ⟪δ, (Dh n ω).L (φ - q n) - Dp.L (φ - q n)⟫ ≤ e₄ n ω * Real.sqrt (Q n δ + ηJ n * ‖δ‖ ^ 2))
    (h3e : ∀ n ω φ, bregConjAt (withRidge F (ηJ n)) (γt n) (g n + ηJ n • γt n) (Dp.L φ) ≤
      ε₀ ^ 2 / (4 * κ ^ 2) * ηJ n → Dp.ρ φ ≤ M → |Tn (Dh n ω) Dp (γt n) (φ - q n)| ≤ e₅ n ω)
    --> $\|L_{\P}q - u^\star\|_{P,w,*} = o(\sqrt{\eta_{\mathcal{A}}})$, and $a_{\mathrm{pop}}R - \ell_{\tilde\gamma,\P}(q) = o(\eta_{\mathcal{A}})$
    (r1 : Tendsto (fun n => e₁ n / Real.sqrt (ηJ n)) atTop (𝓝 0))
    (r2 : Tendsto (fun n => e₂ n / ηJ n) atTop (𝓝 0))
    --> \|\Delta_n(q)\|_{P,w,*} + \sup_{\phi \in \mathcal{D}_n}\bigl\|(\widehat{L} - L_{\P})(\phi - q)\bigr\|_{P,w,*} = o_p\bigl(\sqrt{\eta_{\mathcal{A}}}\bigr),
    --> \qquad \sup_{\phi \in \mathcal{D}_n}|T_n(\phi - q)| = o_p(\eta_{\mathcal{A}}).
    (r34 : VanishesInProb Ps fun n ω => ENNReal.ofReal ((e₃ n ω + e₄ n ω) / Real.sqrt (ηJ n)))
    (r5 : VanishesInProb Ps fun n ω => ENNReal.ofReal (e₅ n ω / ηJ n)) :
    -- (1)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => Ps n {ω | ¬ ∀ φs : ℕ → 𝒮,
        Tendsto (fun j => (Dh n ω).dual (withRidge (Fh n ω) (ηJ n)) (η n) (φs j)) atTop
          (𝓝 (sInf (range ((Dh n ω).dual (withRidge (Fh n ω) (ηJ n)) (η n))))) →
        (∀ᶠ j in atTop, bregConjAt (withRidge F (ηJ n)) (γt n) (g n + ηJ n • γt n) (Dp.L (φs j)) ≤
            ε₀ ^ 2 / (4 * κ ^ 2) * ηJ n ∧ Dp.ρ (φs j) ≤ M) ∧
        ∀ᶠ j in atTop, bregConjAt (withRidge (Fh n ω) (ηJ n)) (γt n) (gh n ω + ηJ n • γt n)
          ((Dh n ω).L (φs j)) ≤ ε * ηJ n}) atTop (𝓝 0)) ∧
    -- (2)
    VanishesInProb Ps (fun n ω => ENNReal.ofReal (Real.sqrt n * ((Dh n ω).bias (γhat n ω)).toReal)) ∧
    -- (3), first clause
    VanishesInProb Ps (fun n ω => ENNReal.ofReal ‖γhat n ω - γt n‖) ∧
    -- (3), third clause
    BoundedInProb Ps (fun n ω => ENNReal.ofReal ‖γhat n ω - γψ‖) := by
  set S := Real.sqrt (1 / 2 * ‖γψ‖ ^ 2 + Dp.ρ φstar ^ 2)
  have hpop := fun n => population_bounds (hη n) (hηJ n) (hJη n) (hmin n) hFψ hbψ hgψ hsource
  -- The bad set at level `c`.
  set B : ℝ → ∀ n, Set (Ωs n) := fun c n =>
    {ω | ¬ ∀ δ, |Qh n ω δ - Q n δ| ≤ 1 / 2 * Q n δ + ηJ n / 4 * ‖δ‖ ^ 2} ∪
    {ω | ((c.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal ((e₃ n ω + e₄ n ω) / Real.sqrt (ηJ n))} ∪
    {ω | ((c.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (e₅ n ω / ηJ n)} ∪ (Gd n)ᶜ with hBdef
  have hB : ∀ c, 0 < c → Tendsto (fun n => Ps n (B c n)) atTop (𝓝 0) := by
    intro c hc
    have hcp : 0 < c.toNNReal := Real.toNNReal_pos.mpr hc
    have h := ((hA2.add (r34 _ hcp)).add (r5 _ hcp)).add hGd
    simp only [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => by positivity)
      (fun n => ?_)
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
  -- Off the bad set, for large `n`, the deterministic core applies with `sm ≤ εη`.
  have good : ∀ ε, 0 < ε → ∃ c, 0 < c ∧ ∃ N, ∀ n ≥ N, ∀ ω, ω ∉ B c n → ω ∈ Gd n ∧
      BalancingEvent (Dh n ω) Dp F (Fh n ω) (η n) (ηJ n) (γt n) (g n) (gh n ω) supn (Q n) (Qh n ω) κ ε₀ α M
        (q n) (e₁ n) (e₂ n) (e₃ n ω) (e₄ n ω) (e₅ n ω) ∧
      (e₁ n + e₃ n ω) ^ 2 / (1 - α) + e₂ n + e₅ n ω ≤ ε * ηJ n := by
    intro ε hε
    obtain ⟨c, hc0, -, hc⟩ := exists_small_level hα0 hα1 hε₀ (hSQ 0).kappa_pos hε
    refine ⟨c, hc0, ?_⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (r1.eventually (gt_mem_nhds hc0))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (r2.eventually (gt_mem_nhds hc0))
    refine ⟨max N₁ N₂, fun n hn ω hω => ?_⟩
    simp only [hBdef, mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_le, not_not] at hω
    obtain ⟨⟨⟨hA, h34⟩, h5⟩, hG⟩ := hω
    have hcR : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c := rfl
    rw [hcR, ENNReal.ofReal_lt_ofReal_iff hc0] at h34 h5
    obtain ⟨hbfin, -, hR, -⟩ := hpop n
    have hκ := (hSQ n).kappa_pos
    exact ⟨hG, event_of_good (hρ n ω) hconv hlsc (hconvh n ω) (hlsch n ω) (hη n) (hηJ n) (hJη n) (hsub n) (hsubh n ω)
      (hSQ n) (hSQh n ω) hε₀ hα0 hα1 (hT n) (hTh n ω) hA hbfin (by linarith) (hq n)
      ⟨he₁ n, he₂ n, he₃ n ω, he₄ n ω, he₅ n ω⟩ (h3a n) (h3b n) (h3c n ω) (h3d n ω) (h3e n ω)
      (fun x₁ x₃₄ x₂ x₅ a b c' d e f g' h => hc x₁ x₃₄ x₂ x₅ a b c' d e f g' h)
      (hN₁ n (le_of_max_le_left hn)).le h34.le (hN₂ n (le_of_max_le_right hn)).le h5.le⟩
  -- A set contained in the bad set eventually has probability tending to `0`.
  have via : ∀ (A : ∀ n, Set (Ωs n)) (c : ℝ), 0 < c → (∃ N, ∀ n ≥ N, A n ⊆ B c n) →
      Tendsto (fun n => Ps n (A n)) atTop (𝓝 0) := by
    intro A c hc ⟨N, hN⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB c hc)
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact measure_mono (hN n hn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1)
    intro ε hε
    obtain ⟨c, hc0, N, hN⟩ := good (ε / 2) (by positivity)
    refine via _ c hc0 ⟨N, fun n hn ω hω => ?_⟩
    by_contra hgood
    apply hω
    intro φs hφs
    obtain ⟨hG, E, hsm⟩ := hN n hn ω hgood
    obtain ⟨part1, -, -⟩ := E.main (Hs n ω hG)
    have hgap := E.small3
    set dual := (Dh n ω).dual (withRidge (Fh n ω) (ηJ n)) (η n)
    have hinf : sInf (range dual) ≤ dual (q n) := csInf_le (Hs n ω hG).bdd_dual ⟨q n, rfl⟩
    have hηn' := hη n
    have hηJn := hηJ n
    have hJηn := hJη n
    have ev1 : ∀ᶠ j in atTop, dual (φs j) < dual (q n) + (min (15 * ((1 - α) / (4 * (1 + α))) / 16 *
        (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ n) - (1 - α) / (4 * (1 + α)) *
          Real.sqrt (2 * (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ n) / (1 - α)) * (e₃ n ω + e₄ n ω)) (η n / 2) -
        ((e₁ n + e₃ n ω) ^ 2 / (1 - α) + e₂ n + e₅ n ω)) :=
      hφs.eventually (gt_mem_nhds (by linarith))
    have ev2 : ∀ᶠ j in atTop, dual (φs j) < sInf (range dual) + ε / 2 * ηJ n :=
      hφs.eventually (gt_mem_nhds (by nlinarith))
    refine ⟨ev1.mono fun j hj => (part1 (φs j) hj).1, ?_⟩
    filter_upwards [ev1, ev2] with j hj1 hj2
    have := (part1 (φs j) hj1).2
    linarith
  · -- (2)
    intro δ hδ
    obtain ⟨c, hc0, N, hN⟩ := good 1 one_pos
    have hlim : Tendsto (fun n : ℕ => Real.sqrt n * η n * (2 * S + Real.sqrt 2)) atTop (𝓝 0) := by
      simpa using hηn.mul_const (2 * S + Real.sqrt 2)
    obtain ⟨N', hN'⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ from hδ)))
    refine via _ c hc0 ⟨max N N', fun n hn ω hω => ?_⟩
    by_contra hgood
    simp only [mem_ofPred_eq] at hω
    refine absurd hω (not_le.mpr ?_)
    obtain ⟨hG, E, hsm⟩ := hN n (le_of_max_le_left hn) ω hgood
    obtain ⟨-, hbias, -⟩ := E.main (Hs n ω hG)
    rw [hγhat n ω hG]
    obtain ⟨-, ha, -, -⟩ := hpop n
    have hηn' := hη n
    have hηJn := hηJ n
    have hJηn := hJη n
    set b := ((Dh n ω).bias (Hs n ω hG).γhat).toReal
    set a := (Dp.bias (γt n)).toReal
    have hsq : (b - a) ^ 2 ≤ 2 * (η n) ^ 2 := by
      have := hbias.trans hsm
      rw [div_le_iff₀ (by positivity)] at this; nlinarith
    have hba : b ≤ a + Real.sqrt 2 * η n := by
      have : b - a ≤ Real.sqrt (2 * η n ^ 2) := Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hηn'.le] at this
      linarith
    have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have : Real.sqrt n * b < δ := by
      calc Real.sqrt n * b ≤ Real.sqrt n * (η n * (2 * S + Real.sqrt 2)) := by
            apply mul_le_mul_of_nonneg_left _ hsn; nlinarith
        _ = Real.sqrt n * η n * (2 * S + Real.sqrt 2) := by ring
        _ < δ := hN' n (le_of_max_le_right hn)
    rw [ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hsn ENNReal.toReal_nonneg) ENNReal.coe_ne_top]
    simpa using this
  · -- (3), first clause
    intro δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    obtain ⟨c, hc0, N, hN⟩ := good (δ ^ 2 / 4) (by positivity)
    refine via _ c hc0 ⟨N, fun n hn ω hω => ?_⟩
    by_contra hgood
    simp only [mem_ofPred_eq] at hω
    refine absurd hω (not_le.mpr ?_)
    obtain ⟨hG, E, hsm⟩ := hN n hn ω hgood
    obtain ⟨-, -, hnorm⟩ := E.main (Hs n ω hG)
    rw [hγhat n ω hG]
    have hηn' := hη n
    have hηJn := hηJ n
    have hJηn := hJη n
    have h2 : ‖(Hs n ω hG).γhat - γt n‖ ^ 2 < (δ : ℝ) ^ 2 := by
      calc _ ≤ 2 * ((e₁ n + e₃ n ω) ^ 2 / (1 - α) + e₂ n + e₅ n ω) / ηJ n := hnorm
        _ ≤ 2 * (δ ^ 2 / 4 * ηJ n) / ηJ n := by gcongr
        _ = (δ : ℝ) ^ 2 / 2 := by field_simp; ring
        _ < (δ : ℝ) ^ 2 := by nlinarith
    have : ‖(Hs n ω hG).γhat - γt n‖ < δ := by
      nlinarith [norm_nonneg ((Hs n ω hG).γhat - γt n)]
    rw [ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg _) ENNReal.coe_ne_top]
    simpa using this
  · -- (3), third clause
    intro ε hε
    obtain ⟨c, hc0, N, hN⟩ := good 1 one_pos
    set K := Real.sqrt 2 + Real.sqrt (‖γψ‖ ^ 2 + 2 * θ * Dp.ρ φstar ^ 2) + ‖γψ‖
    refine ⟨K.toNNReal, ?_⟩
    have hlim := via (fun n => {ω | ((K.toNNReal : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal ‖γhat n ω - γψ‖})
      c hc0 ⟨N, fun n hn ω hω => ?_⟩
    · exact hlim.eventually (eventually_le_nhds (by exact_mod_cast hε))
    by_contra hgood
    simp only [mem_ofPred_eq] at hω
    refine absurd hω (not_lt.mpr ?_)
    obtain ⟨hG, E, hsm⟩ := hN n hn ω hgood
    obtain ⟨-, -, hnorm⟩ := E.main (Hs n ω hG)
    rw [hγhat n ω hG]
    obtain ⟨-, -, -, hγt⟩ := hpop n
    have hηn' := hη n
    have hηJn := hηJ n
    have hJηn := hJη n
    have h1 : ‖(Hs n ω hG).γhat - γt n‖ ≤ Real.sqrt 2 := by
      have : ‖(Hs n ω hG).γhat - γt n‖ ^ 2 ≤ 2 := by
        calc _ ≤ 2 * ((e₁ n + e₃ n ω) ^ 2 / (1 - α) + e₂ n + e₅ n ω) / ηJ n := hnorm
          _ ≤ 2 * (1 * ηJ n) / ηJ n := by gcongr
          _ = 2 := by field_simp
      exact Real.le_sqrt_of_sq_le this
    have hrat : η n / ηJ n ≤ θ := by rw [div_le_iff₀ hηJn]; exact hθ n
    have h2 : ‖γt n‖ ≤ Real.sqrt (‖γψ‖ ^ 2 + 2 * θ * Dp.ρ φstar ^ 2) := by
      refine Real.le_sqrt_of_sq_le (hγt.trans ?_)
      have := mul_le_mul_of_nonneg_right hrat (sq_nonneg (Dp.ρ φstar))
      nlinarith
    have h3 : ‖(Hs n ω hG).γhat - γψ‖ ≤ K := by
      calc ‖(Hs n ω hG).γhat - γψ‖ ≤ ‖(Hs n ω hG).γhat - γt n‖ + ‖γt n‖ + ‖γψ‖ := by
            have := norm_sub_le ((Hs n ω hG).γhat - γt n) (γψ - γt n)
            have h4 : ‖γψ - γt n‖ ≤ ‖γψ‖ + ‖γt n‖ := norm_sub_le _ _
            rw [show (Hs n ω hG).γhat - γt n - (γψ - γt n) = (Hs n ω hG).γhat - γψ by abel] at this
            linarith
        _ ≤ K := by simp only [K]; linarith
    have hK : 0 ≤ K := by positivity
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    simpa [Real.coe_toNNReal _ hK] using h3

-- ---- \ref{thm:bellman-balancing} (Hilbert ridge and printed bias penalty) ----
-- > Take $\eta = \eta_\Gamma = o(n^{-1/2})$
/-- **`\ref{thm:bellman-balancing}` at `9b90e58`** (Hilbert/RKHS instance; NARROWER than the
print's reflexive Banach `Γ`): `bellman_balancing` at the printed instance. The bias penalty is
`ζ_η(b) = b²/(4η)` (core bias slot `2η`), and the ridge is `J_Γ = (η/2)‖·‖²` (`η_Γ = η`). The radius
is `R = b_P/(2η)` (`hq`, `h3b`). The (A2)/(A3) rates are in `η_Γ = η`. The core's `η_J ≤ η_b` and
`η_b ≤ θη_J` hold with `θ = 2`. The `L_2(m)` and sup-norm clauses of (3) need `χ`, `m` and the
`L_2(m)` norm, so they are in the RKHS instance (M1e). -/
theorem bellman_balancing_print
    {Ωs : ℕ → Type} [∀ n, MeasurableSpace (Ωs n)] (Ps : ∀ n, Measure (Ωs n))
    [∀ n, IsProbabilityMeasure (Ps n)]
    (Dp : DualData 𝒜 𝒮) (Dh : ∀ n, Ωs n → DualData 𝒜 𝒮)
    (F : 𝒜 → ℝ≥0∞) (Fh : ∀ n, Ωs n → 𝒜 → ℝ≥0∞) (η : ℕ → ℝ) (γt g : ℕ → 𝒜) (gh : ∀ n, Ωs n → 𝒜)
    (supn : 𝒜 → ℝ) (Q : ℕ → 𝒜 → ℝ) (Qh : ∀ n, Ωs n → 𝒜 → ℝ) (κ ε₀ α M : ℝ)
    (γψ gψ : 𝒜) (φstar : 𝒮) (q : ℕ → 𝒮)
    (e₁ e₂ : ℕ → ℝ) (e₃ e₄ e₅ : ∀ n, Ωs n → ℝ)
    (hρ : ∀ n ω, (Dh n ω).ρ = Dp.ρ) (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F)
    (hconvh : ∀ n ω, StrongConvE 0 (Fh n ω)) (hlsch : ∀ n ω, LowerSemicontinuous (Fh n ω))
    (hη : ∀ n, 0 < η n)
    -- The ridge tuning η is undersmoothed.
    (hηn : Tendsto (fun n : ℕ => Real.sqrt n * η n) atTop (𝓝 0))
    (hsub : ∀ n, IsSubgrad F (γt n) (g n)) (hsubh : ∀ n ω, IsSubgrad (Fh n ω) (γt n) (gh n ω))
    (hSQ : ∀ n, SupQuad supn (Q n) κ) (hSQh : ∀ n ω, SupQuad supn (Qh n ω) κ)
    (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hT : ∀ n, TaylorTwoPoint F (γt n) supn (Q n) ε₀ α)
    (hTh : ∀ n ω, TaylorTwoPoint (Fh n ω) (γt n) supn (Qh n ω) ε₀ α)
    -- `\tilde γ_n` is the population minimizer.
    (hmin : ∀ n γ, Dp.primal (withRidge F (η n)) (2 * η n) (γt n) ≤ Dp.primal (withRidge F (η n)) (2 * η n) γ)
    -- At the balancing population weight γψ, the source subgradient is Dp.L φstar.
    (hFψ : F γψ ≠ ⊤) (hbψ : Dp.bias γψ = 0) (hgψ : IsSubgrad F γψ gψ) (hsource : Dp.L φstar = gψ)
    -- The shell radius M exceeds the anchor radius by a fixed margin.
    (hM : 2 * Real.sqrt (1 / 2 * ‖γψ‖ ^ 2 + Dp.ρ φstar ^ 2) + 1 < M)
    (Gd : ∀ n, Set (Ωs n)) (hGd : Tendsto (fun n => Ps n (Gd n)ᶜ) atTop (𝓝 0))
    (Hs : ∀ n ω, ω ∈ Gd n → DualityHyp (Dh n ω) (η n) (withRidge (Fh n ω) (η n)) (2 * η n))
    (γhat : ∀ n, Ωs n → 𝒜) (hγhat : ∀ n ω (h : ω ∈ Gd n), γhat n ω = (Hs n ω h).γhat)
    -- A2 controls every empirical curvature perturbation on one event.
    (hA2 : Tendsto (fun n => Ps n {ω | ¬ ∀ δ, |Qh n ω δ - Q n δ| ≤ 1 / 2 * Q n δ + η n / 4 * ‖δ‖ ^ 2})
      atTop (𝓝 0))
    -- A3 supplies the deterministic anchor q.
    -- Its seminorm is at most R.
    (hq : ∀ n, Dp.ρ (q n) ≤ (Dp.bias (γt n)).toReal / (2 * η n))
    (he₁ : ∀ n, 0 ≤ e₁ n) (he₂ : ∀ n, 0 ≤ e₂ n)
    (he₃ : ∀ n ω, 0 ≤ e₃ n ω) (he₄ : ∀ n ω, 0 ≤ e₄ n ω) (he₅ : ∀ n ω, 0 ≤ e₅ n ω)
    (h3a : ∀ n δ, ⟪δ, Dp.L (q n) - (g n + η n • γt n)⟫ ≤ e₁ n * Real.sqrt (Q n δ + η n * ‖δ‖ ^ 2))
    (h3b : ∀ n, (Dp.bias (γt n)).toReal * ((Dp.bias (γt n)).toReal / (2 * η n)) - Dp.ell (γt n) (q n) ≤ e₂ n)
    (h3c : ∀ n ω δ, ⟪δ, ((Dh n ω).L (q n) - Dp.L (q n)) - ((gh n ω + η n • γt n) - (g n + η n • γt n))⟫ ≤
      e₃ n ω * Real.sqrt (Q n δ + η n * ‖δ‖ ^ 2))
    (h3d : ∀ n ω φ, bregConjAt (withRidge F (η n)) (γt n) (g n + η n • γt n) (Dp.L φ) ≤
      ε₀ ^ 2 / (4 * κ ^ 2) * η n → Dp.ρ φ ≤ M →
      ∀ δ, ⟪δ, (Dh n ω).L (φ - q n) - Dp.L (φ - q n)⟫ ≤ e₄ n ω * Real.sqrt (Q n δ + η n * ‖δ‖ ^ 2))
    (h3e : ∀ n ω φ, bregConjAt (withRidge F (η n)) (γt n) (g n + η n • γt n) (Dp.L φ) ≤
      ε₀ ^ 2 / (4 * κ ^ 2) * η n → Dp.ρ φ ≤ M → |Tn (Dh n ω) Dp (γt n) (φ - q n)| ≤ e₅ n ω)
    -- The population dual-norm and imbalance errors are e₁ and e₂.
    (r1 : Tendsto (fun n => e₁ n / Real.sqrt (η n)) atTop (𝓝 0))
    (r2 : Tendsto (fun n => e₂ n / η n) atTop (𝓝 0))
    -- The empirical anchor and localized operator errors are e₃ and e₄.
    -- The localized scalar residual is bounded by e₅.
    (r34 : VanishesInProb Ps fun n ω => ENNReal.ofReal ((e₃ n ω + e₄ n ω) / Real.sqrt (η n)))
    (r5 : VanishesInProb Ps fun n ω => ENNReal.ofReal (e₅ n ω / η n)) :
    -- (1)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => Ps n {ω | ¬ ∀ φs : ℕ → 𝒮,
        Tendsto (fun j => (Dh n ω).dual (withRidge (Fh n ω) (η n)) (2 * η n) (φs j)) atTop
          (𝓝 (sInf (range ((Dh n ω).dual (withRidge (Fh n ω) (η n)) (2 * η n))))) →
        (∀ᶠ j in atTop, bregConjAt (withRidge F (η n)) (γt n) (g n + η n • γt n) (Dp.L (φs j)) ≤
            ε₀ ^ 2 / (4 * κ ^ 2) * η n ∧ Dp.ρ (φs j) ≤ M) ∧
        ∀ᶠ j in atTop, bregConjAt (withRidge (Fh n ω) (η n)) (γt n) (gh n ω + η n • γt n)
          ((Dh n ω).L (φs j)) ≤ ε * η n}) atTop (𝓝 0)) ∧
    -- (2)
    VanishesInProb Ps (fun n ω => ENNReal.ofReal (Real.sqrt n * ((Dh n ω).bias (γhat n ω)).toReal)) ∧
    -- (3), first clause
    VanishesInProb Ps (fun n ω => ENNReal.ofReal ‖γhat n ω - γt n‖) ∧
    -- (3), third clause
    BoundedInProb Ps (fun n ω => ENNReal.ofReal ‖γhat n ω - γψ‖) := by
  have hηn2 : Tendsto (fun n : ℕ => Real.sqrt n * (2 * η n)) atTop (𝓝 0) := by
    have := hηn.const_mul 2
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  exact bellman_balancing Ps Dp Dh F Fh (fun n => 2 * η n) η γt g gh supn Q Qh κ ε₀ α M γψ gψ φstar q e₁ e₂ e₃ e₄ e₅ hρ hconv hlsc hconvh hlsch (fun n => by have := hη n; positivity) hη (fun n => by have := hη n; linarith) 2 (fun n => le_refl _) hηn2 hsub hsubh hSQ hSQh hε₀ hα0 hα1 hT hTh hmin hFψ hbψ hgψ hsource hM Gd hGd Hs γhat hγhat hA2 hq he₁ he₂ he₃ he₄ he₅ h3a h3b h3c h3d h3e r1 r2 r34 r5

end SurvivalDynamics

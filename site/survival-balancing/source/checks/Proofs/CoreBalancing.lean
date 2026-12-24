import CoreRidgeA1

/-!
# `\ref{thm:bellman-balancing}`: the deterministic core, on the event (M1a)

Narrower: Hilbert/RKHS instance used by the theorems (`J_{\mathcal A} = (η/2)‖·‖²`,
`η_{\mathcal A} = η`, `c_{\mathcal A} = 1`).

The print's proof of `\ref{thm:bellman-balancing}` is deterministic once one is on the event where
(A2) holds and the (A3) fluctuations are below given levels. This file proves that deterministic
statement with explicit error terms. The asymptotic theorem, with the `o_p` conclusions along `n`,
is `bellman_balancing` in `CoreBalancingAsymp`.

**Notation.**
* `Φ = F + (η/2)‖·‖²` (population) and `\hat Φ = \hat F + (η/2)‖·‖²` (sample).
* `u^⋆ = g + η\tilde γ` and `\hat u^⋆ = \hat g + η\tilde γ`, where `g ∈ ∂F(\tilde γ)` and
  `\hat g ∈ ∂\hat F(\tilde γ)`.
* `N(δ) = (Q(δ) + η‖δ‖²)^{1/2}` is `‖δ‖_{P,w}`.
* `\mathcal D_n = \{φ : D_{Φ^*}(L_\P φ, u^⋆) ≤ r₀, ρ(φ) ≤ M\}` with `r₀ = \frac{ε₀²}{4κ²}η`.
* The anchor `q` and the (A3) levels are:
  - `e₁ ≥ ‖L_\P q - u^⋆‖_{P,w,*}`;
  - `e₂ ≥ a_{pop}R - ℓ_{\tilde γ,\P}(q)`;
  - `e₃ ≥ ‖Δ_n(q)‖_{P,w,*}`;
  - `e₄ ≥ sup_{\mathcal D_n}‖(\widehat L - L_\P)(φ - q)‖_{P,w,*}`;
  - `e₅ ≥ sup_{\mathcal D_n}|T_n(φ - q)|`.
-/

open Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
variable {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]

namespace DualData

variable (D : DualData 𝒜 𝒮)

theorem ell_sub (γ : 𝒜) (φ ψ : 𝒮) : D.ell γ (φ - ψ) = D.ell γ φ - D.ell γ ψ := by
  simp only [ell, map_sub, inner_sub_right]; ring

theorem ell_add (γ : 𝒜) (φ ψ : 𝒮) : D.ell γ (φ + ψ) = D.ell γ φ + D.ell γ ψ := by
  simp only [ell, map_add, inner_add_right]; ring

end DualData

theorem Tn_sub (Dh Dp : DualData 𝒜 𝒮) (γt : 𝒜) (φ ψ : 𝒮) :
    Tn Dh Dp γt (φ - ψ) = Tn Dh Dp γt φ - Tn Dh Dp γt ψ := by
  simp only [Tn, DualData.ell_sub]; ring

/-- `L^conj` is convex in `φ`. -/
theorem dual_convex {c : ℝ} {Φ : 𝒜 → ℝ≥0∞} (H : ConvReg c Φ) (D : DualData 𝒜 𝒮) {η : ℝ}
    (hη : 0 ≤ η) (a b : 𝒮) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    D.dual Φ η ((1 - t) • a + t • b) ≤ (1 - t) * D.dual Φ η a + t * D.dual Φ η b := by
  have ht' : 0 ≤ 1 - t := by linarith
  have hc := H.convexOn_conjR.2 (mem_univ (D.L a)) (mem_univ (D.L b)) ht' h0 (by ring)
  simp only [smul_eq_mul] at hc
  have hρ : D.ρ ((1 - t) • a + t • b) ≤ (1 - t) * D.ρ a + t * D.ρ b := by
    refine (map_add_le_add D.ρ _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht',
      abs_of_nonneg h0]
  have hρ2 : D.ρ ((1 - t) • a + t • b) ^ 2 ≤ (1 - t) * D.ρ a ^ 2 + t * D.ρ b ^ 2 := by
    have p0 := apply_nonneg D.ρ ((1 - t) • a + t • b)
    have pa := apply_nonneg D.ρ a
    have pb := apply_nonneg D.ρ b
    nlinarith [sq_nonneg (D.ρ a - D.ρ b), mul_nonneg ht' h0]
  have hq : η / 2 * D.ρ ((1 - t) • a + t • b) ^ 2 ≤ η / 2 * ((1 - t) * D.ρ a ^ 2 + t * D.ρ b ^ 2) := by
    gcongr
  simp only [DualData.dual, map_add, map_smul, smul_eq_mul]
  nlinarith

/-- `D_{Φ^*}(v, u) ≥ \frac{η}{2}‖∇Φ^*(v) - \tilde γ‖²` for `Φ = F + (η/2)‖·‖²`, `u ∈ ∂Φ(\tilde γ)`. -/
theorem breg_ge_norm {c : ℝ} {Φ : 𝒜 → ℝ≥0∞} (H : ConvReg c Φ) {γt us : 𝒜} (hsub : IsSubgrad Φ γt us)
    (v : 𝒜) : c / 2 * ‖H.grad v - γt‖ ^ 2 ≤ bregConjAt Φ γt us v := by
  rw [bregConjAt_eq H hsub v]
  have := (H.grad_spec v).2 γt hsub.1
  rw [norm_sub_rev]
  simp only [inner_sub_left]
  linarith

theorem breg_nonneg {c : ℝ} {Φ : 𝒜 → ℝ≥0∞} (H : ConvReg c Φ) {γt us : 𝒜} (hsub : IsSubgrad Φ γt us)
    (v : 𝒜) : 0 ≤ bregConjAt Φ γt us v :=
  le_trans (by have := H.pos; positivity) (breg_ge_norm H hsub v)

/-- The data of the deterministic core. -/
structure BalancingEvent (Dh Dp : DualData 𝒜 𝒮) (F Fh : 𝒜 → ℝ≥0∞) (η ηJ : ℝ) (γt g gh : 𝒜)
    (supn Q Qh : 𝒜 → ℝ) (κ ε₀ α M : ℝ) (q : 𝒮) (e₁ e₂ e₃ e₄ e₅ : ℝ) : Prop where
  hρ : Dh.ρ = Dp.ρ
  conv : StrongConvE 0 F
  lsc : LowerSemicontinuous F
  convh : StrongConvE 0 Fh
  lsch : LowerSemicontinuous Fh
  eta_pos : 0 < η
  etaJ_pos : 0 < ηJ
  sub : IsSubgrad F γt g
  subh : IsSubgrad Fh γt gh
  sq : SupQuad supn Q κ
  sqh : SupQuad supn Qh κ
  eps_pos : 0 < ε₀
  alpha0 : 0 ≤ α
  alpha1 : α < 1
  taylor : TaylorTwoPoint F γt supn Q ε₀ α
  taylorh : TaylorTwoPoint Fh γt supn Qh ε₀ α
  --> \item \emph{(A2) Empirical $L_2$ equivalence on $\mathcal{A}$:} … $|(\hP_{\mathrm{RB}} - \P_{\mathrm{RB}})[R_s w_0\delta^2]| \le \frac{1}{2}\P_{\mathrm{RB}}[R_s w_0\delta^2] + \frac{c_{\mathcal{A}}\eta_{\mathcal{A}}}{4}\|\delta\|_{\mathcal{A}}^2$ for all $\delta \in \mathcal{A}$
  A2 : ∀ δ, |Qh δ - Q δ| ≤ 1 / 2 * Q δ + ηJ / 4 * ‖δ‖ ^ 2
  bias_fin : Dp.bias γt ≠ ⊤
  --> and $M > \sup_n R + 1$
  M_gt : (Dp.bias γt).toReal / η + 1 < M
  --> There is a deterministic anchor $q \in \mathcal{S}$ with $\rho(q) \le R$,
  anchor_rho : Dp.ρ q ≤ (Dp.bias γt).toReal / η
  e_nonneg : 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃ ∧ 0 ≤ e₄ ∧ 0 ≤ e₅
  --> $\|L_{\P}q - u^\star\|_{P,w,*} = o(\sqrt{\eta_{\mathcal{A}}})$,
  A3a : ∀ δ, ⟪δ, Dp.L q - (g + ηJ • γt)⟫ ≤ e₁ * Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2)
  --> and $a_{\mathrm{pop}}R - \ell_{\tilde\gamma,\P}(q) = o(\eta_{\mathcal{A}})$
  A3b : (Dp.bias γt).toReal * ((Dp.bias γt).toReal / η) - Dp.ell γt q ≤ e₂
  --> \|\Delta_n(q)\|_{P,w,*} + \sup_{\phi \in \mathcal{D}_n}\bigl\|(\widehat{L} - L_{\P})(\phi - q)\bigr\|_{P,w,*} = o_p\bigl(\sqrt{\eta_{\mathcal{A}}}\bigr),
  A3c : ∀ δ, ⟪δ, (Dh.L q - Dp.L q) - ((gh + ηJ • γt) - (g + ηJ • γt))⟫ ≤
    e₃ * Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2)
  A3d : ∀ φ, bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L φ) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * ηJ →
    Dp.ρ φ ≤ M → ∀ δ, ⟪δ, Dh.L (φ - q) - Dp.L (φ - q)⟫ ≤ e₄ * Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2)
  --> \sup_{\phi \in \mathcal{D}_n}|T_n(\phi - q)| = o_p(\eta_{\mathcal{A}}).
  A3e : ∀ φ, bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L φ) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * ηJ →
    Dp.ρ φ ≤ M → |Tn Dh Dp γt (φ - q)| ≤ e₅
  -- smallness of the levels
  small1 : Real.sqrt 2 * (e₁ + e₃) < (1 - α) * ε₀ * Real.sqrt ηJ / (2 * κ)
  small2 : e₁ ^ 2 / (2 * (1 - α)) < ε₀ ^ 2 / (4 * κ ^ 2) * ηJ
  small3 : (e₁ + e₃) ^ 2 / (1 - α) + e₂ + e₅ <
    min (15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ) -
      (1 - α) / (4 * (1 + α)) * Real.sqrt (2 * (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ) / (1 - α)) * (e₃ + e₄))
      (η / 2)


namespace BalancingEvent

variable {Dh Dp : DualData 𝒜 𝒮} {F Fh : 𝒜 → ℝ≥0∞} {η ηJ : ℝ} {γt g gh : 𝒜} {supn Q Qh : 𝒜 → ℝ}
  {κ ε₀ α M : ℝ} {q : 𝒮} {e₁ e₂ e₃ e₄ e₅ : ℝ}
  (E : BalancingEvent Dh Dp F Fh η ηJ γt g gh supn Q Qh κ ε₀ α M q e₁ e₂ e₃ e₄ e₅)
include E

/-- `N(δ) ≤ √2 \hat N(δ)` on the (A2) event. -/
theorem N_le (δ : 𝒜) : Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2) ≤ Real.sqrt 2 * Real.sqrt (Qh δ + ηJ * ‖δ‖ ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  have := (abs_le.mp (E.A2 δ)).1
  have : 0 ≤ ηJ * ‖δ‖ ^ 2 := mul_nonneg E.etaJ_pos.le (sq_nonneg _)
  linarith

/-- **Step A.** The anchor: `D_{Φ^*}(L_\P q, u^⋆) < r₀` and
`D_{\hat Φ^*}(\widehat L q, \hat u^⋆) ≤ (e₁+e₃)²/(1-α)`. -/
theorem anchor :
    bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L q) < ε₀ ^ 2 / (4 * κ ^ 2) * ηJ ∧
    bregConjAt (withRidge Fh ηJ) γt (gh + ηJ • γt) (Dh.L q) ≤ (e₁ + e₃) ^ 2 / (1 - α) := by
  obtain ⟨he1, -, he3, -, -⟩ := E.e_nonneg
  have hα' : 0 < 1 - α := by linarith [E.alpha1]
  have hsq2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : e₁ < (1 - α) * ε₀ * Real.sqrt ηJ / (2 * κ) := by
    have : e₁ ≤ Real.sqrt 2 * (e₁ + e₃) := by
      have : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
      nlinarith
    linarith [E.small1]
  have hT : TaylorSandwich F γt g supn Q ε₀ α :=
    ⟨E.taylor.finite, fun δ hδ => by
      have := E.taylor.lower δ 0 g hδ (by rw [E.sq.supn_zero]; exact E.eps_pos.le) (by simpa using E.sub)
      simpa using this,
     fun δ hδ => by
      have := E.taylor.upper δ 0 g hδ (by rw [E.sq.supn_zero]; exact E.eps_pos.le) (by simpa using E.sub)
      simpa using this⟩
  have hTh : TaylorSandwich Fh γt gh supn Qh ε₀ α :=
    ⟨E.taylorh.finite, fun δ hδ => by
      have := E.taylorh.lower δ 0 gh hδ (by rw [E.sqh.supn_zero]; exact E.eps_pos.le) (by simpa using E.subh)
      simpa using this,
     fun δ hδ => by
      have := E.taylorh.upper δ 0 gh hδ (by rw [E.sqh.supn_zero]; exact E.eps_pos.le) (by simpa using E.subh)
      simpa using this⟩
  -- population
  have hp := bellman_sandwich_one E.conv E.lsc E.etaJ_pos E.sub E.sq E.eps_pos E.alpha0 E.alpha1 hT
    (Dp.L q) he1 E.A3a hs1
  -- sample: `⟪δ, \widehat L q - \hat u^⋆⟫ ≤ √2(e₁+e₃) \hat N(δ)`
  have hMh : ∀ δ, ⟪δ, Dh.L q - (gh + ηJ • γt)⟫ ≤
      Real.sqrt 2 * (e₁ + e₃) * Real.sqrt (Qh δ + ηJ * ‖δ‖ ^ 2) := by
    intro δ
    have e : Dh.L q - (gh + ηJ • γt) =
        (Dp.L q - (g + ηJ • γt)) + ((Dh.L q - Dp.L q) - ((gh + ηJ • γt) - (g + ηJ • γt))) := by abel
    rw [e, inner_add_right]
    have h1 := E.A3a δ
    have h3 := E.A3c δ
    have hN := E.N_le δ
    have hN0 : 0 ≤ Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2) := Real.sqrt_nonneg _
    have : (e₁ + e₃) * Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2) ≤
        (e₁ + e₃) * (Real.sqrt 2 * Real.sqrt (Qh δ + ηJ * ‖δ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hN (by linarith)
    nlinarith
  have hh := bellman_sandwich_one E.convh E.lsch E.etaJ_pos E.subh E.sqh E.eps_pos E.alpha0 E.alpha1 hTh
    (Dh.L q) (by positivity) hMh E.small1
  refine ⟨?_, ?_⟩
  · calc _ ≤ e₁ ^ 2 / (2 * (1 - α)) := hp.2
      _ < _ := E.small2
  · calc _ ≤ (Real.sqrt 2 * (e₁ + e₃)) ^ 2 / (2 * (1 - α)) := hh.2
      _ = (e₁ + e₃) ^ 2 / (1 - α) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; field_simp


/-- The offset identity in the notation of the event: `L^conj(φ) + B_n = \hat D(φ) + G(φ) - T_n(φ)`,
and `G ≥ (η/2)(ρ - R)²`. -/
theorem offset (φ : 𝒮) :
    Dh.dual (withRidge Fh ηJ) η φ + ((withRidge Fh ηJ γt).toReal + (Dp.bias γt).toReal ^ 2 / (2 * η)) =
      bregConjAt (withRidge Fh ηJ) γt (gh + ηJ • γt) (Dh.L φ) + Goff Dp η (Dp.bias γt).toReal γt φ -
        Tn Dh Dp γt φ ∧
    η / 2 * (Dp.ρ φ - (Dp.bias γt).toReal / η) ^ 2 ≤ Goff Dp η (Dp.bias γt).toReal γt φ := by
  have H := withRidge_reg E.convh E.lsch ⟨γt, E.subh.1⟩ E.etaJ_pos
  have h := bellman_offset_one E.hρ H E.eta_pos (a := (Dp.bias γt).toReal) (withRidge_subgrad E.etaJ_pos E.subh)
  exact ⟨h.1 φ, (h.2 E.bias_fin rfl φ).1⟩

/-- `G(q) ≤ e₂`. -/
theorem G_anchor : Goff Dp η (Dp.bias γt).toReal γt q ≤ e₂ := by
  set a := (Dp.bias γt).toReal
  have hη := E.eta_pos
  have hq := E.anchor_rho
  have hq0 := apply_nonneg Dp.ρ q
  have hR : Dp.ρ q ^ 2 ≤ (a / η) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have e : η / 2 * (a / η) ^ 2 + a ^ 2 / (2 * η) = a * (a / η) := by field_simp; ring
  have := E.A3b
  simp only [Goff]
  nlinarith

/-- **Steps B–C: localization.** Every `φ` with `L^conj(φ) < L^conj(q) + gap` lies in `\mathcal D_n`. -/
theorem localize (φ : 𝒮)
    (hφ : Dh.dual (withRidge Fh ηJ) η φ < Dh.dual (withRidge Fh ηJ) η q +
      (min (15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ) -
        (1 - α) / (4 * (1 + α)) * Real.sqrt (2 * (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ) / (1 - α)) * (e₃ + e₄))
        (η / 2) - ((e₁ + e₃) ^ 2 / (1 - α) + e₂ + e₅))) :
    bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L φ) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * ηJ ∧ Dp.ρ φ ≤ M := by
  set r₀ := ε₀ ^ 2 / (4 * κ ^ 2) * ηJ
  set t₀ := (1 - α) / (4 * (1 + α))
  set lb := 15 * t₀ / 16 * r₀ - t₀ * Real.sqrt (2 * r₀ / (1 - α)) * (e₃ + e₄)
  set sm := (e₁ + e₃) ^ 2 / (1 - α) + e₂ + e₅
  set gap := min lb (η / 2) - sm
  have hgap : 0 < gap := by simp only [gap]; linarith [E.small3]
  set Dpop := fun ψ : 𝒮 => bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L ψ)
  set dual := Dh.dual (withRidge Fh ηJ) η
  have hη := E.eta_pos
  have hηJ := E.etaJ_pos
  have hκ := E.sq.kappa_pos
  have hε := E.eps_pos
  have hr0 : 0 < r₀ := by positivity
  have Hp := withRidge_reg E.conv E.lsc ⟨γt, E.sub.1⟩ E.etaJ_pos
  have Hh := withRidge_reg E.convh E.lsch ⟨γt, E.subh.1⟩ E.etaJ_pos
  obtain ⟨hDq, hDhq⟩ := E.anchor
  obtain ⟨-, he2, he3, he4, he5⟩ := E.e_nonneg
  set a := (Dp.bias γt).toReal
  -- `L^conj(q) + B ≤ sm - e₅ - T_n(q)`.
  obtain ⟨offq, -⟩ := E.offset q
  have hGq := E.G_anchor
  -- On the boundary of `\mathcal D_n`, `L^conj ≥ L^conj(q) + gap`.
  have bdry : ∀ ψ, Dpop ψ ≤ r₀ → Dp.ρ ψ ≤ M → (Dpop ψ = r₀ ∨ Dp.ρ ψ = M) → dual q + gap ≤ dual ψ := by
    intro ψ hD hρψ hb
    obtain ⟨offψ, hGψ⟩ := E.offset ψ
    have hT := E.A3e ψ hD hρψ
    have hTsub := Tn_sub Dh Dp γt ψ q
    rw [abs_le] at hT
    have hGψ0 : 0 ≤ Goff Dp η a γt ψ := le_trans (by positivity) hGψ
    have hDh0 : 0 ≤ bregConjAt (withRidge Fh ηJ) γt (gh + ηJ • γt) (Dh.L ψ) :=
      breg_nonneg Hh (withRidge_subgrad E.etaJ_pos E.subh) _
    rcases hb with h1 | h2
    · -- first boundary: sandwich Part 2
      have hM : ∀ δ, ⟪δ, (Dh.L ψ - Dp.L ψ) - ((gh + ηJ • γt) - (g + ηJ • γt))⟫ ≤
          (e₃ + e₄) * Real.sqrt (Q δ + ηJ * ‖δ‖ ^ 2) := by
        intro δ
        have e : (Dh.L ψ - Dp.L ψ) - ((gh + ηJ • γt) - (g + ηJ • γt)) =
            (Dh.L (ψ - q) - Dp.L (ψ - q)) + ((Dh.L q - Dp.L q) - ((gh + ηJ • γt) - (g + ηJ • γt))) := by
          simp only [map_sub]; abel
        rw [e, inner_add_right]
        have := E.A3d ψ hD hρψ δ
        have := E.A3c δ
        nlinarith
      have hs2 := bellman_sandwich_two E.conv E.lsc E.convh E.lsch E.etaJ_pos E.sub E.subh E.sq E.sqh
        E.eps_pos E.alpha0 E.alpha1 E.taylor E.taylorh E.A2 (Dp.L ψ) (Dh.L ψ) (by positivity) hM h1
      have hlb : lb ≤ bregConjAt (withRidge Fh ηJ) γt (gh + ηJ • γt) (Dh.L ψ) := by
        simp only [lb, t₀, r₀]; linarith [hs2]
      have hmin : min lb (η / 2) ≤ lb := min_le_left _ _
      simp only [dual, gap, sm] at *
      linarith
    · -- second boundary: `G(ψ) ≥ η/2`
      have hMR : 1 ≤ M - a / η := by linarith [E.M_gt]
      have hsq : η / 2 ≤ η / 2 * (Dp.ρ ψ - a / η) ^ 2 := by
        rw [h2]
        have h1 : 1 ≤ (M - a / η) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ η / 2)
        linarith
      have hmin : min lb (η / 2) ≤ η / 2 := min_le_right _ _
      simp only [dual, gap, sm] at *
      linarith
  -- Convexity along the segment from `q` to `φ`.
  by_contra hout
  rw [not_and_or] at hout
  set e := φ - q
  set ψ : ℝ → 𝒮 := fun t => q + t • e
  have hψ0 : ψ 0 = q := by simp [ψ]
  have hψ1 : ψ 1 = φ := by simp [ψ, e]
  set f : ℝ → ℝ := fun t => max (Dpop (ψ t) / r₀) (Dp.ρ (ψ t) / M)
  have hMpos : 0 < M := by
    have := E.M_gt; have : 0 ≤ a / η := div_nonneg ENNReal.toReal_nonneg hη.le; linarith
  have hcontD : Continuous fun t => Dpop (ψ t) := by
    have hL : (fun t => Dp.L (ψ t)) = fun t => Dp.L q + t • Dp.L e := by
      funext t; simp [ψ, map_add, map_smul]
    simp only [Dpop, bregConjAt]
    rw [show (fun t => conjR (withRidge F ηJ) (Dp.L (ψ t)) - conjR (withRidge F ηJ) (g + ηJ • γt) -
        ⟪γt, Dp.L (ψ t) - (g + ηJ • γt)⟫) =
      fun t => conjR (withRidge F ηJ) (Dp.L q + t • Dp.L e) - conjR (withRidge F ηJ) (g + ηJ • γt) -
        ⟪γt, (Dp.L q + t • Dp.L e) - (g + ηJ • γt)⟫ by funext t; rw [congrFun hL t]]
    have hc : Continuous fun t : ℝ => Dp.L q + t • Dp.L e := by fun_prop
    exact ((Hp.continuous_conjR.comp hc).sub continuous_const).sub
      (continuous_const.inner (hc.sub continuous_const))
  have hcontρ : Continuous fun t => Dp.ρ (ψ t) := by
    refine LipschitzWith.continuous (K := ⟨Dp.ρ e, apply_nonneg _ _⟩) ?_
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [Real.dist_eq, Real.dist_eq]
    calc |Dp.ρ (ψ t) - Dp.ρ (ψ s)| ≤ Dp.ρ (ψ t - ψ s) := abs_sub_map_le_sub Dp.ρ _ _
      _ = |t - s| * Dp.ρ e := by
        rw [show ψ t - ψ s = (t - s) • e by simp only [ψ, sub_smul]; abel, map_smul_eq_mul,
          Real.norm_eq_abs]
      _ = _ := by rw [mul_comm]; rfl
  have hf : Continuous f := ((hcontD.div_const _).max (hcontρ.div_const _))
  have hf0 : f 0 < 1 := by
    simp only [f, hψ0]
    rw [max_lt_iff, div_lt_one hr0, div_lt_one hMpos]
    exact ⟨hDq, lt_of_le_of_lt E.anchor_rho (by linarith [E.M_gt])⟩
  have hf1 : 1 < f 1 := by
    simp only [f, hψ1]
    rcases hout with h | h
    · exact lt_max_of_lt_left ((one_lt_div hr0).mpr (not_le.mp h))
    · exact lt_max_of_lt_right ((one_lt_div hMpos).mpr (not_le.mp h))
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one) hf.continuousOn ⟨hf0.le, hf1.le⟩
  have ht0 : 0 < t := by
    rcases ht.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hft; linarith
  have hD : Dpop (ψ t) ≤ r₀ := by
    have := le_max_left (Dpop (ψ t) / r₀) (Dp.ρ (ψ t) / M)
    rw [show max (Dpop (ψ t) / r₀) (Dp.ρ (ψ t) / M) = f t from rfl, hft, div_le_one hr0] at this
    exact this
  have hR : Dp.ρ (ψ t) ≤ M := by
    have := le_max_right (Dpop (ψ t) / r₀) (Dp.ρ (ψ t) / M)
    rw [show max (Dpop (ψ t) / r₀) (Dp.ρ (ψ t) / M) = f t from rfl, hft, div_le_one hMpos] at this
    exact this
  have hb : Dpop (ψ t) = r₀ ∨ Dp.ρ (ψ t) = M := by
    rcases max_choice (Dpop (ψ t) / r₀) (Dp.ρ (ψ t) / M) with h | h
    · left; have := hft; simp only [f] at this; rw [h, div_eq_one_iff_eq hr0.ne'] at this; exact this
    · right; have := hft; simp only [f] at this; rw [h, div_eq_one_iff_eq hMpos.ne'] at this; exact this
  have hbd := bdry (ψ t) hD hR hb
  have hcv := dual_convex Hh Dh hη.le q φ t ht.1 ht.2
  have eψ : (1 - t) • q + t • φ = ψ t := by simp only [ψ, e, smul_sub, sub_smul, one_smul]; abel
  rw [eψ] at hcv
  have : dual q + gap ≤ dual q + t * (dual φ - dual q) := by simp only [dual] at *; linarith
  have : gap ≤ t * (dual φ - dual q) := by linarith
  have h1 : t * (dual φ - dual q) ≤ dual φ - dual q := by
    have : 0 ≤ dual φ - dual q := by nlinarith
    nlinarith [ht.2]
  simp only [dual] at *
  linarith

-- ---- \ref{thm:bellman-balancing} (deterministic event inequalities) ----
-- > every minimizing sequence $(\phi_j)$ of $L_{\hP}^\conj$ eventually lies in $\mathcal{D}_n$
/-- **The deterministic core of `\ref{thm:bellman-balancing}`** on the event. With
`sm = (e₁+e₃)²/(1-α) + e₂ + e₅`:
1. every `φ` with `L^conj(φ) < L^conj(q) + gap` lies in `\mathcal D_n`, with
   `D_{\hat Φ^*}(\widehat Lφ, \hat u^⋆) ≤ L^conj(φ) - L^conj(q) + sm`;
2. `(\hat b(\hat γ) - a_{pop})²/(2η) ≤ sm`;
3. `‖\hat γ - \tilde γ‖² ≤ 2 sm/η`.

`Hs` is the sample problem's `\ref{lem:bellman-duality}` hypotheses, which supply `\hat γ`. -/
theorem main (Hs : DualityHyp Dh ηJ (withRidge Fh ηJ) η) :
    let sm := (e₁ + e₃) ^ 2 / (1 - α) + e₂ + e₅
    let gap := min (15 * ((1 - α) / (4 * (1 + α))) / 16 * (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ) -
        (1 - α) / (4 * (1 + α)) * Real.sqrt (2 * (ε₀ ^ 2 / (4 * κ ^ 2) * ηJ) / (1 - α)) * (e₃ + e₄))
        (η / 2) - sm
    (∀ φ, Dh.dual (withRidge Fh ηJ) η φ < Dh.dual (withRidge Fh ηJ) η q + gap →
      (bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L φ) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * ηJ ∧
        Dp.ρ φ ≤ M) ∧
      bregConjAt (withRidge Fh ηJ) γt (gh + ηJ • γt) (Dh.L φ) ≤
        Dh.dual (withRidge Fh ηJ) η φ - Dh.dual (withRidge Fh ηJ) η q + sm) ∧
    ((Dh.bias Hs.γhat).toReal - (Dp.bias γt).toReal) ^ 2 / (2 * η) ≤ sm ∧
    ‖Hs.γhat - γt‖ ^ 2 ≤ 2 * sm / ηJ := by
  intro sm gap
  have hη := E.eta_pos
  set a := (Dp.bias γt).toReal
  set dual := Dh.dual (withRidge Fh ηJ) η
  set Dhat := fun φ => bregConjAt (withRidge Fh ηJ) γt (gh + ηJ • γt) (Dh.L φ)
  have hsubh := withRidge_subgrad E.etaJ_pos E.subh
  have Hh := withRidge_reg E.convh E.lsch ⟨γt, E.subh.1⟩ E.etaJ_pos
  obtain ⟨-, hDhq⟩ := E.anchor
  obtain ⟨-, he2, -, -, he5⟩ := E.e_nonneg
  obtain ⟨offq, hGq0⟩ := E.offset q
  have hGq := E.G_anchor
  have hGnn : ∀ φ, 0 ≤ Goff Dp η a γt φ := fun φ => le_trans (by positivity) (E.offset φ).2
  have hDnn : ∀ φ, 0 ≤ Dhat φ := fun φ => breg_nonneg Hh hsubh _
  -- Part 1.
  have part1 : ∀ φ, dual φ < dual q + gap →
      (bregConjAt (withRidge F ηJ) γt (g + ηJ • γt) (Dp.L φ) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * ηJ ∧
        Dp.ρ φ ≤ M) ∧ Dhat φ ≤ dual φ - dual q + sm := by
    intro φ hφ
    have hloc := E.localize φ hφ
    refine ⟨hloc, ?_⟩
    obtain ⟨offφ, -⟩ := E.offset φ
    have hT := (abs_le.mp (E.A3e φ hloc.1 hloc.2)).2
    rw [Tn_sub] at hT
    have := hGnn φ
    simp only [dual, Dhat, sm] at *
    linarith
  refine ⟨part1, ?_, ?_⟩
  · -- Part 2, through `\ref{lem:bellman-offset}`(2).
    have ha : 0 < a ∨ a = 0 := (ENNReal.toReal_nonneg).lt_or_eq.imp id Eq.symm
    obtain ⟨hb1, hb2, hbound⟩ := bellman_offset_two E.hρ Hs hsubh a ha
    have hS1 : sSup (range fun φ => Tn Dh Dp γt φ - Goff Dp η a γt φ - Dhat φ) ≤ e₅ + Tn Dh Dp γt q := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨φ, rfl⟩
      by_cases hφ : dual φ < dual q + gap
      · have hloc := (part1 φ hφ).1
        have hT := (abs_le.mp (E.A3e φ hloc.1 hloc.2)).2
        rw [Tn_sub] at hT
        have := hGnn φ; have := hDnn φ
        simp only [Dhat] at *
        linarith
      · push Not at hφ
        obtain ⟨offφ, -⟩ := E.offset φ
        have hgap : 0 < gap := by simp only [gap, sm]; linarith [E.small3]
        have := hGnn q; have := hDnn q
        simp only [dual, Dhat] at *
        linarith
    have hqmem : Tn Dh Dp γt q - Dhat q - (a * (a / η) - Dp.ell γt q) ∈
        {x | ∃ φ, Dp.ρ φ ≤ a / η ∧ x = Tn Dh Dp γt φ - Dhat φ - (a * (a / η) - Dp.ell γt φ)} :=
      ⟨q, E.anchor_rho, rfl⟩
    have hS2 := le_csSup hb2 hqmem
    have hA3b := E.A3b
    simp only [Dhat] at *
    calc _ ≤ _ := hbound
      _ ≤ (e₅ + Tn Dh Dp γt q) - (Tn Dh Dp γt q - (e₁ + e₃) ^ 2 / (1 - α) - e₂) := by
        have := hDhq; linarith
      _ = sm := by simp only [sm]; ring
  · -- Part 3, through a minimizing sequence and `\ref{lem:bellman-duality}`(2).
    obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf (range_nonempty dual) Hs.bdd_dual
    choose φs hφs using hmem
    have hmin : Tendsto (fun j => dual (φs j)) atTop (𝓝 (sInf (range dual))) :=
      hu.congr fun j => (hφs j).symm
    have hgrad := (bellman_duality_two Hs).2 φs hmin
    have hgap : 0 < gap := by simp only [gap, sm]; linarith [E.small3]
    have hinf : sInf (range dual) ≤ dual q := csInf_le Hs.bdd_dual ⟨q, rfl⟩
    have hev : ∀ᶠ j in atTop, dual (φs j) < dual q + gap :=
      hmin.eventually (gt_mem_nhds (by linarith))
    have hbd : ∀ᶠ j in atTop, ‖Hs.reg.grad (Dh.L (φs j)) - γt‖ ^ 2 ≤
        2 / ηJ * (dual (φs j) - sInf (range dual) + sm) := by
      filter_upwards [hev] with j hj
      have h1 := (part1 (φs j) hj).2
      have h2 := breg_ge_norm Hs.reg hsubh (Dh.L (φs j))
      simp only [Dhat, dual] at h1 h2 ⊢
      rw [div_mul_eq_mul_div, le_div_iff₀ E.etaJ_pos]
      linarith
    have hL : Tendsto (fun j => ‖Hs.reg.grad (Dh.L (φs j)) - γt‖ ^ 2) atTop
        (𝓝 (‖Hs.γhat - γt‖ ^ 2)) :=
      ((hgrad.sub_const γt).norm).pow 2
    have hR : Tendsto (fun j => 2 / ηJ * (dual (φs j) - sInf (range dual) + sm)) atTop
        (𝓝 (2 / ηJ * (sInf (range dual) - sInf (range dual) + sm))) :=
      ((hmin.sub_const _).add_const sm).const_mul _
    have := le_of_tendsto_of_tendsto hL hR hbd
    calc ‖Hs.γhat - γt‖ ^ 2 ≤ 2 / ηJ * (sInf (range dual) - sInf (range dual) + sm) := this
      _ = 2 * sm / ηJ := by ring
end BalancingEvent
end SurvivalDynamics

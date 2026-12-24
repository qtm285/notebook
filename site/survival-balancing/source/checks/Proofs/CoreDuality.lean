import CoreConvex
import SomeBounds.Analysis.ConvexDuality

/-!
# `\ref{lem:bellman-duality}`: strong duality, conjugate recovery, scalar bias bound (M1a)

Narrower: Hilbert/RKHS instance used by the theorems. `𝒜` is a real Hilbert space, with
`𝒜^*` identified with `𝒜` (Riesz). Uniform `2`-convexity is taken in its global form
`StrongConvE c₀ Φ`, the case `J_{\mathcal A} = (η_{\mathcal A}/2)‖·‖²` used by every in-scope
theorem (`c₀ = c_{\mathcal A}η_{\mathcal A}`).

The lemma is stated for one problem `(Φ, \widehat L, \hP ℓ_0, ρ)`. The print applies it to the
sample problem and to the population problem alike.
-/

open Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
variable {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]

/-- The dual side of a weight problem: `\widehat L φ` (the Riesz representer of
`γ ↦ ⟨γ, \widehat Lφ⟩ = \hP[⟨γ, Λ_O(φ)⟩]`), `\hP ℓ_0(φ)`, and a seminorm `ρ` on `\mathcal S`. -/
structure DualData (𝒜 𝒮 : Type*) [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [AddCommGroup 𝒮] [Module ℝ 𝒮] where
  L : 𝒮 →ₗ[ℝ] 𝒜
  ℓ0 : 𝒮 →ₗ[ℝ] ℝ
  ρ : Seminorm ℝ 𝒮

namespace DualData

variable (D : DualData 𝒜 𝒮)

/-- `ℓ_γ(φ) = \hP ℓ_0(φ) - ⟨γ, \widehat L φ⟩`. -/
def ell (γ : 𝒜) (φ : 𝒮) : ℝ := D.ℓ0 φ - ⟪γ, D.L φ⟫

/-- `\hat b(γ) = sup_{ρ(φ) ≤ 1} ℓ_γ(φ)`. -/
def bias (γ : 𝒜) : ℝ≥0∞ := ⨆ (φ : 𝒮) (_ : D.ρ φ ≤ 1), ENNReal.ofReal (D.ell γ φ)

/-- The primal objective `\hat Φ(γ) + \hat b(γ)²/(2η)` of `\eqref{eq:bellman-primal-qp}`. -/
def primal (Φ : 𝒜 → ℝ≥0∞) (η : ℝ) (γ : 𝒜) : ℝ≥0∞ :=
  Φ γ + D.bias γ ^ 2 / ENNReal.ofReal (2 * η)

/-- The dual objective `L^conj(φ) = \hat Φ^*(\widehat Lφ) - \hP ℓ_0(φ) + (η/2)ρ(φ)²`. -/
def dual (Φ : 𝒜 → ℝ≥0∞) (η : ℝ) (φ : 𝒮) : ℝ :=
  conjR Φ (D.L φ) - D.ℓ0 φ + η / 2 * D.ρ φ ^ 2

theorem ell_smul (γ : 𝒜) (t : ℝ) (φ : 𝒮) : D.ell γ (t • φ) = t * D.ell γ φ := by
  simp only [ell, map_smul, smul_eq_mul, inner_smul_right]; ring

theorem ell_comb (a b : 𝒜) (θ : ℝ) (φ : 𝒮) :
    D.ell (θ • a + (1 - θ) • b) φ = θ * D.ell a φ + (1 - θ) * D.ell b φ := by
  simp only [ell, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring

theorem ell_zero (γ : 𝒜) : D.ell γ 0 = 0 := by simp [ell]

/-- `ℓ_γ(φ) ≤ \hat b(γ) ρ(φ)` when `\hat b(γ) < ∞`. -/
theorem ell_le_bias_mul {γ : 𝒜} (hb : D.bias γ ≠ ⊤) (φ : 𝒮) :
    D.ell γ φ ≤ (D.bias γ).toReal * D.ρ φ := by
  have unit : ∀ ψ, D.ρ ψ ≤ 1 → D.ell γ ψ ≤ (D.bias γ).toReal := fun ψ hψ =>
    (ENNReal.ofReal_le_iff_le_toReal hb).mp (le_iSup₂_of_le ψ hψ le_rfl)
  rcases (apply_nonneg D.ρ φ).lt_or_eq with hpos | hzero
  · have h := unit ((D.ρ φ)⁻¹ • φ) (by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])
    rw [D.ell_smul, inv_mul_le_iff₀ hpos] at h
    linarith
  · rw [← hzero, mul_zero]
    by_contra hcon
    have hcon : 0 < D.ell γ φ := not_le.mp hcon
    set t := ((D.bias γ).toReal + 1) / D.ell γ φ
    have h := unit (t • φ) (by rw [map_smul_eq_mul, ← hzero, mul_zero]; exact zero_le_one)
    rw [D.ell_smul, div_mul_cancel₀ _ hcon.ne'] at h
    linarith

/-- `ℓ_γ(φ) - (η/2)ρ(φ)² ≤ \hat b(γ)²/(2η)`. -/
theorem ell_sub_le {γ : 𝒜} (hb : D.bias γ ≠ ⊤) {η : ℝ} (hη : 0 < η) (φ : 𝒮) :
    D.ell γ φ - η / 2 * D.ρ φ ^ 2 ≤ (D.bias γ).toReal ^ 2 / (2 * η) := by
  have h := D.ell_le_bias_mul hb φ
  have h0 : 0 ≤ ((D.bias γ).toReal - η * D.ρ φ) ^ 2 / (2 * η) := by positivity
  have e : ((D.bias γ).toReal - η * D.ρ φ) ^ 2 / (2 * η) =
      (D.bias γ).toReal ^ 2 / (2 * η) - (D.bias γ).toReal * D.ρ φ + η / 2 * D.ρ φ ^ 2 := by
    field_simp; ring
  linarith

/-- If `ℓ_γ(φ) - (η/2)ρ(φ)² ≤ M` for every `φ`, then `\hat b(γ) < ∞` and `\hat b(γ)²/(2η) ≤ M`. -/
theorem bias_le_of {γ : 𝒜} {η M : ℝ} (hη : 0 < η)
    (h : ∀ φ, D.ell γ φ - η / 2 * D.ρ φ ^ 2 ≤ M) :
    D.bias γ ≠ ⊤ ∧ (D.bias γ).toReal ^ 2 / (2 * η) ≤ M := by
  have hM : 0 ≤ M := by simpa [ell_zero] using h 0
  have unit : ∀ φ, D.ρ φ ≤ 1 → D.ell γ φ ≤ Real.sqrt (2 * η * M) := by
    intro φ hφ
    rcases le_or_gt (D.ell γ φ) 0 with he | he
    · exact he.trans (Real.sqrt_nonneg _)
    set e := D.ell γ φ
    have hψ := h ((e / η) • φ)
    rw [D.ell_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hψ
    have hρ : (e / η * D.ρ φ) ^ 2 ≤ (e / η) ^ 2 := by
      rw [mul_pow]
      have : D.ρ φ ^ 2 ≤ 1 := by
        have := apply_nonneg D.ρ φ
        nlinarith
      nlinarith [sq_nonneg (e / η)]
    have : e ^ 2 / (2 * η) ≤ M := by
      have e1 : e / η * e - η / 2 * (e / η) ^ 2 = e ^ 2 / (2 * η) := by field_simp; ring
      nlinarith
    rw [Real.le_sqrt (by linarith) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hle : D.bias γ ≤ ENNReal.ofReal (Real.sqrt (2 * η * M)) :=
    iSup₂_le fun φ hφ => ENNReal.ofReal_le_ofReal (unit φ hφ)
  have hfin : D.bias γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨hfin, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hle
  have h2 : (D.bias γ).toReal ^ 2 ≤ 2 * η * M := by
    have := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem bias_nonneg_toReal (γ : 𝒜) : 0 ≤ (D.bias γ).toReal := ENNReal.toReal_nonneg

theorem primal_toReal {Φ : 𝒜 → ℝ≥0∞} {η : ℝ} (hη : 0 < η) {γ : 𝒜} (hΦ : Φ γ ≠ ⊤)
    (hb : D.bias γ ≠ ⊤) :
    D.primal Φ η γ ≠ ⊤ ∧
      (D.primal Φ η γ).toReal = (Φ γ).toReal + (D.bias γ).toReal ^ 2 / (2 * η) := by
  have hK : ENNReal.ofReal (2 * η) ≠ 0 := by simp [hη]
  have hq : D.bias γ ^ 2 / ENNReal.ofReal (2 * η) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top hb) hK
  refine ⟨ENNReal.add_ne_top.mpr ⟨hΦ, hq⟩, ?_⟩
  rw [primal, ENNReal.toReal_add hΦ hq, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity)]

theorem primal_ne_top {Φ : 𝒜 → ℝ≥0∞} {η : ℝ} {γ : 𝒜} (h : D.primal Φ η γ ≠ ⊤) :
    Φ γ ≠ ⊤ ∧ D.bias γ ≠ ⊤ := by
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp h
  refine ⟨h1, fun hb => h2 ?_⟩
  have hK : ENNReal.ofReal (2 * η) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hb, ENNReal.top_pow two_ne_zero, ENNReal.top_div_of_ne_top hK]

end DualData

/-! ## Regularity of the dispersion part -/

/-- A proper, closed, `c`-strongly convex `Φ : 𝒜 → [0,∞]`, `c > 0`. -/
structure ConvReg (c : ℝ) (Φ : 𝒜 → ℝ≥0∞) : Prop where
  pos : 0 < c
  strong : StrongConvE c Φ
  closed : LowerSemicontinuous Φ
  proper : ∃ γ, Φ γ ≠ ⊤

theorem StrongConvE.mono {c c' : ℝ} {Φ : 𝒜 → ℝ≥0∞} (h : StrongConvE c Φ) (_hc' : 0 ≤ c')
    (hcc : c' ≤ c) : StrongConvE c' Φ := by
  intro a b θ h0 h1
  refine le_trans ?_ (h a b θ h0 h1)
  gcongr

namespace ConvReg

variable [CompleteSpace 𝒜] {c : ℝ} {Φ : 𝒜 → ℝ≥0∞} (hΦ : ConvReg c Φ)
include hΦ

theorem exists_grad (v : 𝒜) : ∃ γv, Φ γv ≠ ⊤ ∧ ∀ γ, Φ γ ≠ ⊤ →
    (Φ γv).toReal - ⟪γv, v⟫ + c / 2 * ‖γ - γv‖ ^ 2 ≤ (Φ γ).toReal - ⟪γ, v⟫ :=
  exists_min_sub_inner hΦ.pos hΦ.strong hΦ.closed hΦ.proper v

/-- `∇Φ^*(v)`, the minimizer of `Φ - ⟪·, v⟫`. -/
def grad (v : 𝒜) : 𝒜 := Classical.choose (hΦ.exists_grad v)

theorem grad_spec (v : 𝒜) : Φ (hΦ.grad v) ≠ ⊤ ∧ ∀ γ, Φ γ ≠ ⊤ →
    (Φ (hΦ.grad v)).toReal - ⟪hΦ.grad v, v⟫ + c / 2 * ‖γ - hΦ.grad v‖ ^ 2 ≤
      (Φ γ).toReal - ⟪γ, v⟫ :=
  Classical.choose_spec (hΦ.exists_grad v)

theorem grad_min (v : 𝒜) : ∀ γ, Φ γ ≠ ⊤ →
    (Φ (hΦ.grad v)).toReal - ⟪hΦ.grad v, v⟫ ≤ (Φ γ).toReal - ⟪γ, v⟫ := fun γ hγ => by
  have := (hΦ.grad_spec v).2 γ hγ
  have : 0 ≤ c / 2 * ‖γ - hΦ.grad v‖ ^ 2 := by have := hΦ.pos; positivity
  linarith

theorem conjE_eq (v : 𝒜) :
    conjE Φ v = ((⟪hΦ.grad v, v⟫ - (Φ (hΦ.grad v)).toReal : ℝ) : EReal) :=
  conjE_eq_of_min (hΦ.grad_spec v).1 (hΦ.grad_min v)

theorem conjR_eq (v : 𝒜) : conjR Φ v = ⟪hΦ.grad v, v⟫ - (Φ (hΦ.grad v)).toReal := by
  rw [conjR, hΦ.conjE_eq v, EReal.toReal_coe]

theorem le_conjR {γ : 𝒜} (hγ : Φ γ ≠ ⊤) (v : 𝒜) : ⟪γ, v⟫ - (Φ γ).toReal ≤ conjR Φ v := by
  rw [hΦ.conjR_eq]; have := hΦ.grad_min v γ hγ; linarith

theorem conjR_le_of_minorant {y : 𝒜} {r : ℝ} (h : ∀ γ, Φ γ ≠ ⊤ → ⟪y, γ⟫ + r ≤ (Φ γ).toReal) :
    conjR Φ y ≤ -r := by
  rw [hΦ.conjR_eq]
  have := h _ (hΦ.grad_spec y).1
  rw [real_inner_comm]; linarith

theorem hasFDerivAt (v : 𝒜) : HasFDerivAt (conjR Φ) (innerSL ℝ (hΦ.grad v)) v :=
  hasFDerivAt_conj hΦ.pos hΦ.strong hΦ.closed hΦ.proper (hΦ.grad_spec v).1 (hΦ.grad_min v)

theorem continuous_conjR : Continuous (conjR Φ) :=
  continuous_iff_continuousAt.mpr fun v => (hΦ.hasFDerivAt v).continuousAt

theorem convexOn_conjR : ConvexOn ℝ univ (conjR Φ) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab => ?_⟩
  set w := a • v₁ + b • v₂
  have hg := (hΦ.grad_spec w).1
  rw [hΦ.conjR_eq w]
  have h1 := hΦ.le_conjR hg v₁
  have h2 := hΦ.le_conjR hg v₂
  simp only [smul_eq_mul, w, inner_add_right, inner_smul_right]
  have : (Φ (hΦ.grad w)).toReal = (a + b) * (Φ (hΦ.grad w)).toReal := by rw [hab, one_mul]
  nlinarith

end ConvReg

/-! ## The lemma -/

section Lemma

/-- Convexity of `x ↦ x²` on `[0,∞]`. -/
theorem sq_comb_le (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x y : ℝ≥0∞) :
    (ENNReal.ofReal θ * x + ENNReal.ofReal (1 - θ) * y) ^ 2 ≤
      ENNReal.ofReal θ * x ^ 2 + ENNReal.ofReal (1 - θ) * y ^ 2 := by
  have h1' : 0 ≤ 1 - θ := by linarith
  rcases eq_or_ne x ⊤ with rfl | hx
  · rcases eq_or_lt_of_le h0 with h | h
    · subst h; simp
    · simp [ENNReal.mul_top (by simpa using h : ENNReal.ofReal θ ≠ 0)]
  rcases eq_or_ne y ⊤ with rfl | hy
  · rcases eq_or_lt_of_le h1' with h | h
    · have hθ : θ = 1 := by linarith
      subst hθ; simp
    · simp [ENNReal.mul_top (by simpa using h : ENNReal.ofReal (1 - θ) ≠ 0)]
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  rw [← ENNReal.ofReal_coe_nnreal (p := x), ← ENNReal.ofReal_coe_nnreal (p := y),
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1', ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1',
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg ((x : ℝ) - y), mul_nonneg h0 h1']

namespace DualData

variable (D : DualData 𝒜 𝒮)

theorem bias_comb (a b : 𝒜) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    D.bias (θ • a + (1 - θ) • b) ≤ ENNReal.ofReal θ * D.bias a + ENNReal.ofReal (1 - θ) * D.bias b := by
  refine iSup₂_le fun φ hφ => ?_
  rw [D.ell_comb]
  refine (ENNReal.ofReal_add_le).trans ?_
  rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (by linarith)]
  gcongr <;> exact le_iSup₂_of_le φ hφ le_rfl

theorem lsc_bias : LowerSemicontinuous D.bias := by
  refine lowerSemicontinuous_iSup fun φ => lowerSemicontinuous_iSup fun _ => ?_
  refine Continuous.lowerSemicontinuous ?_
  exact ENNReal.continuous_ofReal.comp (continuous_const.sub (continuous_id.inner continuous_const))

theorem primal_strong {c : ℝ} {Φ : 𝒜 → ℝ≥0∞} (hΦ : StrongConvE c Φ) (η : ℝ) :
    StrongConvE c (D.primal Φ η) := by
  intro a b θ h0 h1
  have hb := D.bias_comb a b θ h0 h1
  have hsq := sq_comb_le θ h0 h1 (D.bias a) (D.bias b)
  have H := hΦ a b θ h0 h1
  calc D.primal Φ η (θ • a + (1 - θ) • b) + ENNReal.ofReal (c / 2 * θ * (1 - θ) * ‖a - b‖ ^ 2)
      = (Φ (θ • a + (1 - θ) • b) + ENNReal.ofReal (c / 2 * θ * (1 - θ) * ‖a - b‖ ^ 2)) +
          D.bias (θ • a + (1 - θ) • b) ^ 2 / ENNReal.ofReal (2 * η) := by
        simp only [primal]; abel
    _ ≤ (ENNReal.ofReal θ * Φ a + ENNReal.ofReal (1 - θ) * Φ b) +
          (ENNReal.ofReal θ * D.bias a ^ 2 + ENNReal.ofReal (1 - θ) * D.bias b ^ 2) /
            ENNReal.ofReal (2 * η) := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity) hb 2).trans hsq
    _ = ENNReal.ofReal θ * D.primal Φ η a + ENNReal.ofReal (1 - θ) * D.primal Φ η b := by
        simp only [primal, ENNReal.add_div, mul_add, mul_div_assoc]; abel

theorem primal_lsc {Φ : 𝒜 → ℝ≥0∞} (hΦ : LowerSemicontinuous Φ) {η : ℝ} (hη : 0 < η) :
    LowerSemicontinuous (D.primal Φ η) := by
  have hK : ENNReal.ofReal (2 * η) ≠ 0 := by simp [hη]
  have hg : Continuous fun x : ℝ≥0∞ => x ^ 2 / ENNReal.ofReal (2 * η) :=
    (ENNReal.continuous_div_const _ hK).comp (ENNReal.continuous_pow 2)
  have hmono : Monotone fun x : ℝ≥0∞ => x ^ 2 / ENNReal.ofReal (2 * η) := fun x y hxy => by
    simp only; gcongr
  exact hΦ.add (hg.comp_lowerSemicontinuous D.lsc_bias hmono)

/-- Weak duality: `-L^conj(φ) ≤ \hat Φ(γ) + \hat b(γ)²/(2η)` for every finite-cost `γ`. -/
theorem weak_duality [CompleteSpace 𝒜] {c : ℝ} {Φ : 𝒜 → ℝ≥0∞} (hΦ : ConvReg c Φ) {η : ℝ} (hη : 0 < η) {γ : 𝒜}
    (hγ : D.primal Φ η γ ≠ ⊤) (φ : 𝒮) : -D.dual Φ η φ ≤ (D.primal Φ η γ).toReal := by
  obtain ⟨hΦγ, hbγ⟩ := D.primal_ne_top hγ
  rw [(D.primal_toReal hη hΦγ hbγ).2]
  have h1 := hΦ.le_conjR hΦγ (D.L φ)
  have h2 := D.ell_sub_le hbγ hη φ
  simp only [dual, ell] at h1 h2 ⊢
  linarith

end DualData

-- ---- \ref{lem:bellman-duality} (quoted at `1e6277d`, core bias convention `b²/(2η_b)`; printed instance at `9b90e58`: `CoreRetarget`, `CoreRetargetOffset`, `bellman_balancing_print`) ----
--> Let $(\mathcal{A}, \|\cdot\|_{\mathcal{A}})$ be a reflexive Banach space and assume
--> $\hat\Phi, \Phi : \mathcal{A} \to [0, \infty]$ are proper, closed, convex, coercive, and
--> uniformly $2$-convex on bounded balls (or globally:
--> $D_{\hat\Phi}^{u_2, u_1}(\gamma_1, \gamma_2) \ge \frac{c_0}{2}\|\gamma_1 - \gamma_2\|_{\mathcal{A}}^2$
--> with $c_0 = c_{\mathcal{A}}\eta_{\mathcal{A}} > 0$), and that both the sample and population
--> problems admit a finite-cost weight $\gamma_0 \in \operatorname{dom}(\hat\Phi) \cap \operatorname{dom}(\Phi)$
--> with $\hat b(\gamma_0) < \infty$ and $b(\gamma_0) < \infty$.
--> Then, for any seminorm $\rho$ on $\mathcal{S}$:
/-- The hypotheses of `\ref{lem:bellman-duality}` for one problem, Hilbert instance: `Φ` proper,
closed and globally `c₀`-strongly convex (which makes it convex and coercive), `η > 0`, and a
finite-cost weight `γ₀`. -/
structure DualityHyp (D : DualData 𝒜 𝒮) (c₀ : ℝ) (Φ : 𝒜 → ℝ≥0∞) (η : ℝ) : Prop where
  reg : ConvReg c₀ Φ
  eta_pos : 0 < η
  finite_cost : ∃ γ₀, Φ γ₀ ≠ ⊤ ∧ D.bias γ₀ ≠ ⊤

/-- The perturbation function `h(u) = inf_φ {\hat Φ^*(\widehat Lφ + u) + (η/2)ρ(φ)² - \hP ℓ_0(φ)}`. -/
def DualData.pert (D : DualData 𝒜 𝒮) (Φ : 𝒜 → ℝ≥0∞) (η : ℝ) (u : 𝒜) : ℝ :=
  sInf (range fun φ => conjR Φ (D.L φ + u) + η / 2 * D.ρ φ ^ 2 - D.ℓ0 φ)

namespace DualityHyp

variable [CompleteSpace 𝒜] {D : DualData 𝒜 𝒮} {c₀ : ℝ} {Φ : 𝒜 → ℝ≥0∞} {η : ℝ}
  (H : DualityHyp D c₀ Φ η)
include H

theorem primal_conv : ConvReg c₀ (D.primal Φ η) where
  pos := H.reg.pos
  strong := D.primal_strong H.reg.strong η
  closed := D.primal_lsc H.reg.closed H.eta_pos
  proper := by
    obtain ⟨γ₀, h1, h2⟩ := H.finite_cost
    exact ⟨γ₀, (D.primal_toReal H.eta_pos h1 h2).1⟩

/-- The primal minimizer `\hat γ`. -/
def γhat : 𝒜 := H.primal_conv.grad 0

theorem γhat_spec : D.primal Φ η H.γhat ≠ ⊤ ∧ ∀ γ, D.primal Φ η γ ≠ ⊤ →
    (D.primal Φ η H.γhat).toReal + c₀ / 2 * ‖γ - H.γhat‖ ^ 2 ≤ (D.primal Φ η γ).toReal := by
  obtain ⟨h1, h2⟩ := H.primal_conv.grad_spec 0
  refine ⟨h1, fun γ hγ => ?_⟩
  have := h2 γ hγ
  simp only [inner_zero_right, sub_zero] at this
  exact this

theorem γhat_finite : Φ H.γhat ≠ ⊤ ∧ D.bias H.γhat ≠ ⊤ := D.primal_ne_top H.γhat_spec.1

theorem pert_bdd (u : 𝒜) :
    BddBelow (range fun φ => conjR Φ (D.L φ + u) + η / 2 * D.ρ φ ^ 2 - D.ℓ0 φ) := by
  obtain ⟨γ₀, h1, h2⟩ := H.finite_cost
  refine ⟨⟪γ₀, u⟫ - (Φ γ₀).toReal - (D.bias γ₀).toReal ^ 2 / (2 * η), ?_⟩
  rintro _ ⟨φ, rfl⟩
  have a := H.reg.le_conjR h1 (D.L φ + u)
  have b := D.ell_sub_le h2 H.eta_pos φ
  simp only [DualData.ell, inner_add_right] at a b ⊢
  linarith

theorem pert_le (u : 𝒜) (φ : 𝒮) :
    D.pert Φ η u ≤ conjR Φ (D.L φ + u) + η / 2 * D.ρ φ ^ 2 - D.ℓ0 φ :=
  csInf_le (H.pert_bdd u) ⟨φ, rfl⟩

theorem pert_le_conj (u : 𝒜) : D.pert Φ η u ≤ conjR Φ u := by
  simpa using H.pert_le u 0

theorem exists_lt_pert (u : 𝒜) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, conjR Φ (D.L φ + u) + η / 2 * D.ρ φ ^ 2 - D.ℓ0 φ < D.pert Φ η u + ε := by
  obtain ⟨_, ⟨φ, rfl⟩, h⟩ := exists_lt_of_csInf_lt
    (range_nonempty fun φ : 𝒮 => conjR Φ (D.L φ + u) + η / 2 * D.ρ φ ^ 2 - D.ℓ0 φ)
    (lt_add_of_pos_right _ hε)
  exact ⟨φ, h⟩

theorem pert_zero : D.pert Φ η 0 = sInf (range (D.dual Φ η)) := by
  simp only [DualData.pert, add_zero]
  congr 1; ext x; simp only [mem_range]
  constructor <;> rintro ⟨φ, rfl⟩ <;> exact ⟨φ, by simp only [DualData.dual]; ring⟩

theorem convexOn_pert : ConvexOn ℝ univ (D.pert Φ η) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨φ₁, h₁⟩ := H.exists_lt_pert u₁ hε
  obtain ⟨φ₂, h₂⟩ := H.exists_lt_pert u₂ hε
  have hc := H.reg.convexOn_conjR.2 (mem_univ (D.L φ₁ + u₁)) (mem_univ (D.L φ₂ + u₂)) ha hb hab
  simp only [smul_eq_mul] at hc
  have hρ : D.ρ (a • φ₁ + b • φ₂) ≤ a * D.ρ φ₁ + b * D.ρ φ₂ := by
    refine (map_add_le_add D.ρ _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
  have hρ2 : D.ρ (a • φ₁ + b • φ₂) ^ 2 ≤ a * D.ρ φ₁ ^ 2 + b * D.ρ φ₂ ^ 2 := by
    have h0 := apply_nonneg D.ρ (a • φ₁ + b • φ₂)
    have p1 := apply_nonneg D.ρ φ₁
    have p2 := apply_nonneg D.ρ φ₂
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (D.ρ φ₁ - D.ρ φ₂), mul_nonneg ha hb]
  have hP := H.pert_le (a • u₁ + b • u₂) (a • φ₁ + b • φ₂)
  have e : D.L (a • φ₁ + b • φ₂) + (a • u₁ + b • u₂) = a • (D.L φ₁ + u₁) + b • (D.L φ₂ + u₂) := by
    simp only [map_add, map_smul, smul_add]; abel
  rw [e] at hP
  have hℓ : D.ℓ0 (a • φ₁ + b • φ₂) = a * D.ℓ0 φ₁ + b * D.ℓ0 φ₂ := by
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hℓ] at hP
  have hη := H.eta_pos
  have hq : η / 2 * D.ρ (a • φ₁ + b • φ₂) ^ 2 ≤ η / 2 * (a * D.ρ φ₁ ^ 2 + b * D.ρ φ₂ ^ 2) := by
    gcongr
  calc D.pert Φ η (a • u₁ + b • u₂)
      ≤ (a * conjR Φ (D.L φ₁ + u₁) + b * conjR Φ (D.L φ₂ + u₂)) +
          η / 2 * (a * D.ρ φ₁ ^ 2 + b * D.ρ φ₂ ^ 2) - (a * D.ℓ0 φ₁ + b * D.ℓ0 φ₂) := by
        linarith [hc, hq]
    _ = a * (conjR Φ (D.L φ₁ + u₁) + η / 2 * D.ρ φ₁ ^ 2 - D.ℓ0 φ₁) +
          b * (conjR Φ (D.L φ₂ + u₂) + η / 2 * D.ρ φ₂ ^ 2 - D.ℓ0 φ₂) := by ring
    _ ≤ a * (D.pert Φ η u₁ + ε) + b * (D.pert Φ η u₂ + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.le ha) (mul_le_mul_of_nonneg_left h₂.le hb)
    _ = a * D.pert Φ η u₁ + b * D.pert Φ η u₂ + ε := by linear_combination ε * hab

theorem continuousAt_pert : ContinuousAt (D.pert Φ η) 0 := by
  have hcont := (H.reg.continuous_conjR).continuousAt (x := (0 : 𝒜))
  have hbdd : (𝓝 (0 : 𝒜)).IsBoundedUnder (· ≤ ·) (D.pert Φ η) := by
    refine ⟨conjR Φ 0 + 1, ?_⟩
    simp only [eventually_map]
    filter_upwards [hcont.eventually (eventually_le_nhds (lt_add_one (conjR Φ 0)))] with u hu
    exact (H.pert_le_conj u).trans hu
  have tfae := H.convexOn_pert.continuousOn_tfae isOpen_univ univ_nonempty
  have h31 : (∃ x₀ ∈ (univ : Set 𝒜), (𝓝 x₀).IsBoundedUnder (· ≤ ·) (D.pert Φ η)) →
      ContinuousOn (D.pert Φ η) univ := (tfae.out 4 2).mp
  exact (h31 ⟨0, mem_univ _, hbdd⟩).continuousAt univ_mem

/-- **Strong duality.** The primal minimum is `-inf_φ L^conj(φ)`. -/
theorem strong_duality : -sInf (range (D.dual Φ η)) = (D.primal Φ η H.γhat).toReal := by
  obtain ⟨g, hg⟩ := ConvexDuality.exists_subgradient H.convexOn_pert H.continuousAt_pert
  set γ' := (InnerProductSpace.toDual ℝ 𝒜).symm g
  have hγ' : ∀ y, ⟪γ', y⟫ = g y := fun y => InnerProductSpace.toDual_symm_apply
  -- For each `φ`, `\hat Φ^*(v) ≥ ⟪γ', v⟫ + c_φ` for every `v`.
  have minor : ∀ φ v, ⟪γ', v⟫ + (D.pert Φ η 0 - ⟪γ', D.L φ⟫ - (η / 2 * D.ρ φ ^ 2 - D.ℓ0 φ)) ≤
      conjR Φ v := by
    intro φ v
    have h1 := H.pert_le (v - D.L φ) φ
    have h2 := hg (v - D.L φ)
    rw [sub_zero, ← hγ', inner_sub_right] at h2
    simp only [add_sub_cancel] at h1
    linarith
  -- The trivial minorant `0` gives `c_φ ≤ 0`.
  have hΦ0 := H.reg.conjR_le_of_minorant (y := 0) (r := 0) (fun γ _ => by simp)
  have cneg : ∀ φ, D.pert Φ η 0 - ⟪γ', D.L φ⟫ - (η / 2 * D.ρ φ ^ 2 - D.ℓ0 φ) ≤ 0 := by
    intro φ; have := minor φ 0; simp only [inner_zero_right, zero_add] at this; linarith
  -- Fenchel–Moreau at `γ'`.
  have bound : ∀ φ, Φ γ' ≤ ENNReal.ofReal (-(D.pert Φ η 0 - ⟪γ', D.L φ⟫ - (η / 2 * D.ρ φ ^ 2 - D.ℓ0 φ))) := by
    intro φ
    by_contra hcon
    obtain ⟨y, r, hy, hr⟩ := exists_affine_minorant (H.reg.strong.mono le_rfl H.reg.pos.le)
      H.reg.closed H.reg.proper (not_le.mp hcon)
    have h1 := H.reg.conjR_le_of_minorant hy
    have h2 := minor φ y
    rw [real_inner_comm] at h2
    linarith
  have hfin : Φ γ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound 0)
  have hM : ∀ φ, D.ell γ' φ - η / 2 * D.ρ φ ^ 2 ≤ -D.pert Φ η 0 - (Φ γ').toReal := by
    intro φ
    have := ENNReal.toReal_le_of_le_ofReal (by linarith [cneg φ]) (bound φ)
    simp only [DualData.ell]
    linarith
  obtain ⟨hbfin, hb⟩ := D.bias_le_of H.eta_pos hM
  obtain ⟨hpfin, hpeq⟩ := D.primal_toReal H.eta_pos hfin hbfin
  have hγ'le : (D.primal Φ η γ').toReal ≤ -D.pert Φ η 0 := by rw [hpeq]; linarith
  -- Weak duality and minimality of `\hat γ` close the gap.
  have hlow : -(D.primal Φ η H.γhat).toReal ≤ D.pert Φ η 0 := by
    rw [H.pert_zero]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨φ, rfl⟩
    have := D.weak_duality H.reg H.eta_pos H.γhat_spec.1 φ
    linarith
  have hmin := H.γhat_spec.2 γ' hpfin
  have : 0 ≤ c₀ / 2 * ‖γ' - H.γhat‖ ^ 2 := by have := H.reg.pos; positivity
  rw [← H.pert_zero]
  linarith

theorem bdd_dual : BddBelow (range (D.dual Φ η)) := by
  refine ⟨-(D.primal Φ η H.γhat).toReal, ?_⟩
  rintro _ ⟨φ, rfl⟩
  have := D.weak_duality H.reg H.eta_pos H.γhat_spec.1 φ
  linarith

/-- `\hat γ` calibrates `\mathcal K = \ker ρ`. -/
theorem calibrates (φ : 𝒮) (hφ : D.ρ φ = 0) : D.ell H.γhat φ = 0 := by
  have hb := H.γhat_finite.2
  have h1 := D.ell_le_bias_mul hb φ
  have h2 := D.ell_le_bias_mul hb (-φ)
  rw [hφ, mul_zero] at h1
  rw [map_neg_eq_map, hφ, mul_zero] at h2
  have : D.ell H.γhat (-φ) = -D.ell H.γhat φ := by
    simpa using D.ell_smul H.γhat (-1) φ
  linarith

end DualityHyp

/-- **`\ref{lem:bellman-duality}`(1)**, Hilbert instance. -/
--> \item Both primal problems admit unique minimizers $\hgamma, \tilde\gamma \in \mathcal{A}$
--> calibrating $\mathcal{K} = \ker(\rho)$, with zero duality gap:
--> $\min_{\gamma \in \mathcal{A}}\{\hat\Phi(\gamma) + \frac{1}{2\eta}\hat b(\gamma)^2\} = -\inf_{\phi \in \mathcal{S}} L_{\hP}^\conj(\phi)$
--> (and identically in the population; whenever $\Phi$ is continuous at $\tilde\gamma$, supplying $u^\star \in \partial\Phi(\tilde\gamma)$).
theorem bellman_duality_one [CompleteSpace 𝒜] {D : DualData 𝒜 𝒮} {c₀ : ℝ} {Φ : 𝒜 → ℝ≥0∞} {η : ℝ}
    (H : DualityHyp D c₀ Φ η) :
    (∃! γ, D.primal Φ η γ ≠ ⊤ ∧ ∀ γ', D.primal Φ η γ ≤ D.primal Φ η γ') ∧
    (∀ φ, D.ρ φ = 0 → D.ell H.γhat φ = 0) ∧
    IsGLB (range (D.dual Φ η)) (-(D.primal Φ η H.γhat).toReal) := by
  obtain ⟨hfin, hgrow⟩ := H.γhat_spec
  refine ⟨⟨H.γhat, ⟨hfin, fun γ' => ?_⟩, fun γ ⟨hγ, hmin⟩ => ?_⟩, H.calibrates, ?_⟩
  · rcases eq_or_ne (D.primal Φ η γ') ⊤ with h | h
    · rw [h]; exact le_top
    · have := hgrow γ' h
      rw [← ENNReal.toReal_le_toReal hfin h]
      have : 0 ≤ c₀ / 2 * ‖γ' - H.γhat‖ ^ 2 := by have := H.reg.pos; positivity
      linarith
  · have h1 := hgrow γ hγ
    have h2 := (ENNReal.toReal_le_toReal hγ hfin).mpr (hmin H.γhat)
    have hc := H.reg.pos
    have : ‖γ - H.γhat‖ ^ 2 ≤ 0 := by
      by_contra hcon
      have : 0 < c₀ / 2 * ‖γ - H.γhat‖ ^ 2 := by have := not_le.mp hcon; positivity
      linarith
    have : ‖γ - H.γhat‖ = 0 := by nlinarith [norm_nonneg (γ - H.γhat)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  · have hs := H.strong_duality
    have := isGLB_csInf (range_nonempty (D.dual Φ η)) H.bdd_dual
    rw [← hs, neg_neg]
    exact this

--> (and identically in the population; whenever $\Phi$ is continuous at $\tilde\gamma$, supplying
--> $u^\star \in \partial\Phi(\tilde\gamma)$).
/-- **`\ref{lem:bellman-duality}`(1)**, the certificate `u^⋆`, as printed at `56e2f84`: whenever `Φ`
is continuous at the minimizer, there is `u ∈ ∂Φ` there, and moreover `-u ∈ ∂(b²/(2η))` (the
optimality certificate given by the sum rule, as in the print's proof). -/
theorem bellman_duality_certificate [CompleteSpace 𝒜] {D : DualData 𝒜 𝒮} {c₀ : ℝ}
    {Φ : 𝒜 → ℝ≥0∞} {η : ℝ} (H : DualityHyp D c₀ Φ η) (hcont : ContinuousAt Φ H.γhat) :
    ∃ u, IsSubgrad Φ H.γhat u ∧
      IsSubgrad (fun γ => D.bias γ ^ 2 / ENNReal.ofReal (2 * η)) H.γhat (-u) := by
  set B := fun γ => D.bias γ ^ 2 / ENNReal.ofReal (2 * η)
  have epi : ∀ {F : 𝒜 → ℝ≥0∞}, StrongConvE 0 F → Convex ℝ (ConvexDuality.epigraph F) := by
    intro F hF
    rintro ⟨a, s⟩ ⟨ha, hs⟩ ⟨b, t⟩ ⟨hb, ht⟩ θ ζ hθ hζ hθζ
    have hζ' : ζ = 1 - θ := by linarith
    subst hζ'
    obtain ⟨hm, h⟩ := hF.real le_rfl ha hb hθ (by linarith)
    refine ⟨hm, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h ⊢
    have : 0 ≤ 1 - θ := by linarith
    nlinarith
  have hBconv : StrongConvE 0 B := by
    intro a b θ h0 h1
    have hb := D.bias_comb a b θ h0 h1
    have hsq := sq_comb_le θ h0 h1 (D.bias a) (D.bias b)
    simp only [B, zero_div, zero_mul, ENNReal.ofReal_zero, add_zero]
    calc D.bias (θ • a + (1 - θ) • b) ^ 2 / ENNReal.ofReal (2 * η)
        ≤ (ENNReal.ofReal θ * D.bias a ^ 2 + ENNReal.ofReal (1 - θ) * D.bias b ^ 2) /
            ENNReal.ofReal (2 * η) := by
          gcongr; exact (pow_le_pow_left₀ (by positivity) hb 2).trans hsq
      _ = _ := by simp only [ENNReal.add_div, mul_div_assoc]
  obtain ⟨hΦf, hbf⟩ := H.γhat_finite
  have hBf : B H.γhat ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top hbf) (by simp [H.eta_pos])
  have e : ∀ z, D.primal Φ η z = B z + Φ z := fun z => add_comm _ _
  have hsub0 : ConvexDuality.IsSubgradient (fun y => B y + Φ y) H.γhat 0 := by
    refine ⟨by show B H.γhat + Φ H.γhat ≠ ⊤; rw [← e]; exact H.γhat_spec.1, fun y hy => ?_⟩
    have hy' : D.primal Φ η y ≠ ⊤ := by rw [e]; exact hy
    have h1 := H.γhat_spec.2 y hy'
    have : 0 ≤ c₀ / 2 * ‖y - H.γhat‖ ^ 2 := by have := H.reg.pos; positivity
    simp only [zero_apply, add_zero]
    rw [← e, ← e]
    linarith
  obtain ⟨vs, vt, hvs, hvt, hsum⟩ := ConvexDuality.sum_rule (epi hBconv)
    (epi (H.reg.strong.mono le_rfl H.reg.pos.le)) hBf hΦf hcont hsub0
  set u := (InnerProductSpace.toDual ℝ 𝒜).symm vt
  have hu : ∀ y, ⟪u, y⟫ = vt y := fun y => InnerProductSpace.toDual_symm_apply
  have hvs' : vs = -vt := by rw [← sub_eq_zero, sub_neg_eq_add, hsum]
  refine ⟨u, ⟨hΦf, fun γ' hγ' => ?_⟩, ⟨hBf, fun γ' hγ' => ?_⟩⟩
  · rw [hu]; exact hvt.2 γ' hγ'
  · rw [inner_neg_left, hu]
    have := hvs.2 γ' hγ'
    rw [hvs'] at this
    simpa [sub_eq_add_neg] using this

--> \item $\hat\Phi^\conj$ and $\Phi^\conj$ are finite and Fr\'echet differentiable on $\mathcal{A}^*$
--> \citep[Theorem~3.5.10]{zalinescu2002convex}, and every minimizing sequence
--> $(\phi_j) \subset \mathcal{S}$ of $L_{\hP}^\conj$ satisfies
--> $\gamma_{\phi_j} := \nabla\hat\Phi^\conj(\widehat{L}\phi_j) \to \hgamma$ in $\|\cdot\|_{\mathcal{A}}$
--> whenever $(\gamma_{\phi_j})$ stays bounded in $\mathcal{A}$ (globally whenever $\hat\Phi$ is globally $2$-convex).
/-- **`\ref{lem:bellman-duality}`(2)**, Hilbert instance (global `2`-convexity, so no boundedness
proviso). Zălinescu's theorem is not used: in the Hilbert instance differentiability is proved
directly (`hasFDerivAt_conj`). -/
theorem bellman_duality_two [CompleteSpace 𝒜] {D : DualData 𝒜 𝒮} {c₀ : ℝ} {Φ : 𝒜 → ℝ≥0∞}
    {η : ℝ} (H : DualityHyp D c₀ Φ η) :
    (∀ u, conjE Φ u ≠ ⊤ ∧ conjE Φ u ≠ ⊥ ∧ HasFDerivAt (conjR Φ) (innerSL ℝ (H.reg.grad u)) u) ∧
    ∀ φ : ℕ → 𝒮, Tendsto (fun j => D.dual Φ η (φ j)) atTop (𝓝 (sInf (range (D.dual Φ η)))) →
      Tendsto (fun j => H.reg.grad (D.L (φ j))) atTop (𝓝 H.γhat) := by
  refine ⟨fun u => ⟨?_, ?_, H.reg.hasFDerivAt u⟩, fun φ hφ => ?_⟩
  · rw [H.reg.conjE_eq]; exact EReal.coe_ne_top _
  · rw [H.reg.conjE_eq]; exact EReal.coe_ne_bot _
  -- `c₀/2 ‖\hat γ - γ_φ‖² ≤ L^conj(φ) - inf L^conj`.
  have key : ∀ ψ, c₀ / 2 * ‖H.γhat - H.reg.grad (D.L ψ)‖ ^ 2 ≤
      D.dual Φ η ψ - sInf (range (D.dual Φ η)) := by
    intro ψ
    have hs := H.strong_duality
    obtain ⟨hΦf, hbf⟩ := H.γhat_finite
    have hp := (D.primal_toReal H.eta_pos hΦf hbf).2
    have hg := (H.reg.grad_spec (D.L ψ)).2 H.γhat hΦf
    have he := D.ell_sub_le hbf H.eta_pos ψ
    have hc' := H.reg.conjR_eq (D.L ψ)
    simp only [DualData.dual, DualData.ell] at he ⊢
    rw [hc']
    linarith
  have hc := H.reg.pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun j => ‖H.reg.grad (D.L (φ j)) - H.γhat‖ ^ 2) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun j => 2 / c₀ * (D.dual Φ η (φ j) - sInf (range (D.dual Φ η))))
        atTop (𝓝 0) := by
      simpa using (hφ.sub_const (sInf (range (D.dual Φ η)))).const_mul (2 / c₀)
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) hdiff
    have := key (φ j)
    rw [norm_sub_rev] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

--> \item \emph{(Scalar bias bound.)} With $\hat b := \hat b(\hgamma)$, $R = a_{\mathrm{pop}}/\eta$, and
--> $\bar v(R) := \sup_{\rho(\phi) \le R}\{\hP\ell_0(\phi) - \hat\Phi^\conj(\widehat{L}\phi)\}$,
--> 0 \le \frac{(\hat b - a_{\mathrm{pop}})^2}{2\eta}
-->   \le \widehat\Xi_R
-->   := \sup_{\phi \in \mathcal{S}}\{-L_{\hP}^\conj(\phi)\} + \frac{\eta}{2}R^2 - \bar v(R).
/-- **`\ref{lem:bellman-duality}`(3)**, Hilbert instance, for every `a_{pop} ≥ 0`. -/
theorem bellman_duality_three [CompleteSpace 𝒜] {D : DualData 𝒜 𝒮} {c₀ : ℝ} {Φ : 𝒜 → ℝ≥0∞}
    {η : ℝ} (H : DualityHyp D c₀ Φ η) (apop : ℝ) (hapop : 0 ≤ apop) :
    let bhat := (D.bias H.γhat).toReal
    let R := apop / η
    let vbar := sSup {x | ∃ φ, D.ρ φ ≤ R ∧ x = D.ℓ0 φ - conjR Φ (D.L φ)}
    BddAbove {x | ∃ φ, D.ρ φ ≤ R ∧ x = D.ℓ0 φ - conjR Φ (D.L φ)} ∧
    BddAbove (range fun φ => -D.dual Φ η φ) ∧
    0 ≤ (bhat - apop) ^ 2 / (2 * η) ∧
    (bhat - apop) ^ 2 / (2 * η) ≤ sSup (range fun φ => -D.dual Φ η φ) + η / 2 * R ^ 2 - vbar := by
  intro bhat R vbar
  have hη := H.eta_pos
  obtain ⟨hΦf, hbf⟩ := H.γhat_finite
  have hp := (D.primal_toReal hη hΦf hbf).2
  have hR : 0 ≤ R := div_nonneg hapop hη.le
  set S := {x | ∃ φ, D.ρ φ ≤ R ∧ x = D.ℓ0 φ - conjR Φ (D.L φ)}
  have hSle : ∀ x ∈ S, x ≤ (Φ H.γhat).toReal + R * bhat := by
    rintro _ ⟨φ, hφ, rfl⟩
    have h1 := H.reg.le_conjR hΦf (D.L φ)
    have h2 := D.ell_le_bias_mul hbf φ
    have h3 : bhat * D.ρ φ ≤ bhat * R := mul_le_mul_of_nonneg_left hφ ENNReal.toReal_nonneg
    simp only [DualData.ell] at h2
    linarith
  have hSbdd : BddAbove S := ⟨_, hSle⟩
  have hSne : S.Nonempty := ⟨_, 0, by simp [hR], rfl⟩
  have hvbar : vbar ≤ (Φ H.γhat).toReal + R * bhat := csSup_le hSne hSle
  -- `sup_φ {-L^conj(φ)} = \hat Φ(\hat γ) + \hat b²/(2η)`.
  have hsup : sSup (range fun φ => -D.dual Φ η φ) = (D.primal Φ η H.γhat).toReal := by
    have hs := H.strong_duality
    have hlub : IsLUB (range fun φ => -D.dual Φ η φ) (D.primal Φ η H.γhat).toReal := by
      refine ⟨?_, fun M hM => ?_⟩
      · rintro _ ⟨φ, rfl⟩
        exact D.weak_duality H.reg hη H.γhat_spec.1 φ
      · have : -M ≤ sInf (range (D.dual Φ η)) := by
          refine le_csInf (range_nonempty _) ?_
          rintro _ ⟨φ, rfl⟩
          have := hM (mem_range_self φ)
          linarith
        linarith
    exact hlub.csSup_eq (range_nonempty _)
  have hbdd2 : BddAbove (range fun φ => -D.dual Φ η φ) := by
    refine ⟨(D.primal Φ η H.γhat).toReal, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact D.weak_duality H.reg hη H.γhat_spec.1 φ
  refine ⟨hSbdd, hbdd2, by positivity, ?_⟩
  rw [hsup, hp]
  have e : (bhat - apop) ^ 2 / (2 * η) = bhat ^ 2 / (2 * η) + η / 2 * R ^ 2 - R * bhat := by
    simp only [R]; field_simp; ring
  rw [e]
  linarith

end Lemma

end SurvivalDynamics

import CoreDuality

/-!
# `\ref{lem:bellman-offset}`: exact Bregman offset identity and population comparison (M1a)

Narrower: Hilbert/RKHS instance used by the theorems.

* `Dh` is the sample problem (`\widehat L`, `\hP ℓ_0`) and `Dp` the population problem (`L_\P`,
  `\P ℓ_0`), with the same seminorm `ρ`.
* `\tilde γ` is any weight. `\hat u^⋆` is a subgradient of `\hat Φ` at `\tilde γ`, so
  `∇\hat Φ^*(\hat u^⋆) = \tilde γ`.
* `a = a_{pop}`.

Parts 1–2 hold for every such `\tilde γ`. Part 3 uses the population minimality of `\tilde γ`.

The "Hence" clause of Part 3 is in two pieces. Its deterministic consequences are proved here
(`apop ≤ 2η(Ψ(γ_ψ) + ρ(φ^⋆)²)^{1/2}` at `η_{\mathcal A} = η`, `R = O(1)`, `Ψ(\tilde γ) = O(1)`).
The `L_2(m)` and sup-norm convergence statements need the RKHS layer and are proved there.
-/

open Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
variable {𝒮 : Type*} [AddCommGroup 𝒮] [Module ℝ 𝒮]

theorem sSup_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (c : ℝ) :
    sSup ((fun x => x + c) '' S) = sSup S + c := by
  have hbi : BddAbove ((fun x => x + c) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M + c, by rintro _ ⟨x, hx, rfl⟩; simp only; linarith [hM hx]⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; simp only; linarith [le_csSup hbdd hx]
  · have : sSup S ≤ sSup ((fun x => x + c) '' S) - c :=
      csSup_le hne fun x hx => by
        have := le_csSup hbi ⟨x, hx, rfl⟩; simp only at this; linarith
    linarith

/-- `D_{\hat Φ^*}(v, \hat u^⋆) = \hat Φ^*(v) - \hat Φ^*(\hat u^⋆) - ⟪\tilde γ, v - \hat u^⋆⟫`, with
`∇\hat Φ^*(\hat u^⋆) = \tilde γ`. -/
def bregConjAt (Φ : 𝒜 → ℝ≥0∞) (γt ustar v : 𝒜) : ℝ :=
  conjR Φ v - conjR Φ ustar - ⟪γt, v - ustar⟫

/-- `T_n(φ) = (\hP - \P)ν_{\tilde γ}(O; φ) = ℓ_{\tilde γ, \hP}(φ) - ℓ_{\tilde γ, \P}(φ)`. -/
def Tn (Dh Dp : DualData 𝒜 𝒮) (γt : 𝒜) (φ : 𝒮) : ℝ := Dh.ell γt φ - Dp.ell γt φ

/-- `G(φ) = (η/2)ρ(φ)² + a²/(2η) - ℓ_{\tilde γ, \P}(φ)`. -/
def Goff (Dp : DualData 𝒜 𝒮) (η a : ℝ) (γt : 𝒜) (φ : 𝒮) : ℝ :=
  η / 2 * Dp.ρ φ ^ 2 + a ^ 2 / (2 * η) - Dp.ell γt φ

-- ---- \ref{lem:bellman-offset} (quoted at `1e6277d`, core bias convention `b²/(2η_b)`; printed instance at `9b90e58`: `CoreRetarget`, `CoreRetargetOffset`, `bellman_balancing_print`) ----
--> \emph{(Exact offset identity.)} With $B_n := \hat\Phi(\tilde\gamma) + \frac{a_{\mathrm{pop}}^2}{2\eta}$ and
--> $\hat u^\star = \nabla\hat F(\tilde\gamma) + f^\star \in \partial\hat\Phi(\tilde\gamma)$, every $\phi \in \mathcal{S}$ satisfies
--> L_{\hP}^\conj(\phi) + B_n
-->   = D_{\hat\Phi^\conj}\bigl(\widehat{L}\phi, \hat u^\star\bigr) + G(\phi) - T_n(\phi),
--> \qquad
--> G(\phi) \ge \frac{\eta}{2}\bigl(\rho(\phi) - R\bigr)^2 \ge 0.
/-- **`\ref{lem:bellman-offset}`(1).** The identity holds for every `φ`. The bound
`G ≥ (η/2)(ρ - R)² ≥ 0`, `R = a/η`, holds when `a = b(\tilde γ) < ∞` is the population bias. -/
theorem bellman_offset_one {Dh Dp : DualData 𝒜 𝒮} (hρ : Dh.ρ = Dp.ρ) {c : ℝ} {Φh : 𝒜 → ℝ≥0∞}
    (_hΦ : ConvReg c Φh) {η a : ℝ} (hη : 0 < η) {γt ustar : 𝒜} (hsub : IsSubgrad Φh γt ustar) :
    (∀ φ, Dh.dual Φh η φ + ((Φh γt).toReal + a ^ 2 / (2 * η)) =
      bregConjAt Φh γt ustar (Dh.L φ) + Goff Dp η a γt φ - Tn Dh Dp γt φ) ∧
    (Dp.bias γt ≠ ⊤ → a = (Dp.bias γt).toReal →
      ∀ φ, η / 2 * (Dp.ρ φ - a / η) ^ 2 ≤ Goff Dp η a γt φ ∧ 0 ≤ η / 2 * (Dp.ρ φ - a / η) ^ 2) := by
  have hF : conjR Φh ustar = ⟪γt, ustar⟫ - (Φh γt).toReal := by
    simp only [conjR, conjE_eq_of_isSubgrad hsub, EReal.toReal_coe]
  refine ⟨fun φ => ?_, fun hb ha φ => ⟨?_, by positivity⟩⟩
  · simp only [DualData.dual, bregConjAt, Goff, Tn, DualData.ell, hF, hρ, inner_sub_right]
    ring
  · have h := Dp.ell_le_bias_mul hb φ
    rw [← ha] at h
    simp only [Goff]
    have e : η / 2 * (Dp.ρ φ - a / η) ^ 2 = η / 2 * Dp.ρ φ ^ 2 + a ^ 2 / (2 * η) - a * Dp.ρ φ := by
      field_simp; ring
    linarith

--> \emph{(Offset scalar bias bound.)} Substituting Part~1 into \cref{lem:bellman-duality}(3) cancels $B_n$ and gives
--> \frac{\{\hat b(\hgamma) - a_{\mathrm{pop}}\}^2}{2\eta}
-->   \le \widehat\Xi_R
-->   = \sup_{\phi \in \mathcal{S}}\bigl\{T_n(\phi) - G(\phi) - D_{\hat\Phi^\conj}(\widehat{L}\phi, \hat u^\star)\bigr\}
-->     - \sup_{\rho(\phi) \le R}\bigl\{T_n(\phi) - D_{\hat\Phi^\conj}(\widehat{L}\phi, \hat u^\star) - \{a_{\mathrm{pop}}R - \ell_{\tilde\gamma,\P}(\phi)\}\bigr\}.
/-- **`\ref{lem:bellman-offset}`(2).** For the sample problem of `\ref{lem:bellman-duality}` and
every `a ≥ 0`. -/
theorem bellman_offset_two {Dh Dp : DualData 𝒜 𝒮} (hρ : Dh.ρ = Dp.ρ) {c : ℝ} {Φh : 𝒜 → ℝ≥0∞}
    {η : ℝ} (H : DualityHyp Dh c Φh η) {γt ustar : 𝒜} (hsub : IsSubgrad Φh γt ustar)
    (a : ℝ) (ha : 0 < a ∨ a = 0) :
    let R := a / η
    let Dφ := fun φ => bregConjAt Φh γt ustar (Dh.L φ)
    BddAbove (range fun φ => Tn Dh Dp γt φ - Goff Dp η a γt φ - Dφ φ) ∧
    BddAbove {x | ∃ φ, Dp.ρ φ ≤ R ∧ x = Tn Dh Dp γt φ - Dφ φ - (a * R - Dp.ell γt φ)} ∧
    ((Dh.bias H.γhat).toReal - a) ^ 2 / (2 * η) ≤
      sSup (range fun φ => Tn Dh Dp γt φ - Goff Dp η a γt φ - Dφ φ) -
        sSup {x | ∃ φ, Dp.ρ φ ≤ R ∧ x = Tn Dh Dp γt φ - Dφ φ - (a * R - Dp.ell γt φ)} := by
  intro R Dφ
  have hη := H.eta_pos
  have ha0 : 0 ≤ a := by rcases ha with h | h <;> [exact h.le; exact h.ge]
  obtain ⟨hS, hV, -, hbound⟩ := bellman_duality_three H a ha0
  have hid := (bellman_offset_one hρ H.reg hη (a := a) hsub).1
  set Bn := (Φh γt).toReal + a ^ 2 / (2 * η)
  -- `-L^conj(φ) = T_n - G - D + B_n`.
  have e1 : (range fun φ => -Dh.dual Φh η φ) =
      (fun x => x + Bn) '' range fun φ => Tn Dh Dp γt φ - Goff Dp η a γt φ - Dφ φ := by
    ext x; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨φ, rfl⟩; exact ⟨_, ⟨φ, rfl⟩, by have := hid φ; simp only [Dφ]; linarith⟩
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩; exact ⟨φ, by have := hid φ; simp only [Dφ]; linarith⟩
  -- `\hP ℓ_0(φ) - \hat Φ^*(\widehat Lφ) = T_n - D - (aR - ℓ_{\tilde γ,\P}) + B_n - a²/(2η) + (η/2)R²`
  -- on `ρ(φ) ≤ R`, written as a translate.
  have e2 : {x | ∃ φ, Dh.ρ φ ≤ R ∧ x = Dh.ℓ0 φ - conjR Φh (Dh.L φ)} =
      (fun x => x + (Bn - a ^ 2 / (2 * η) + a * R)) ''
        {x | ∃ φ, Dp.ρ φ ≤ R ∧ x = Tn Dh Dp γt φ - Dφ φ - (a * R - Dp.ell γt φ)} := by
    ext x; simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      refine ⟨_, ⟨φ, by rwa [← hρ], rfl⟩, ?_⟩
      have := hid φ
      simp only [DualData.dual, Goff, Dφ, hρ] at this ⊢
      linarith
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      refine ⟨φ, by rwa [hρ], ?_⟩
      have := hid φ
      simp only [DualData.dual, Goff, Dφ, hρ] at this ⊢
      linarith
  have hS' := hS
  have hV' := hV
  rw [e1] at hV'
  rw [e2] at hS'
  have bd1 : BddAbove (range fun φ => Tn Dh Dp γt φ - Goff Dp η a γt φ - Dφ φ) := by
    obtain ⟨M, hM⟩ := hV'
    exact ⟨M - Bn, by rintro _ ⟨φ, rfl⟩; have := hM ⟨_, ⟨φ, rfl⟩, rfl⟩; simp only at this; linarith⟩
  have bd2 : BddAbove {x | ∃ φ, Dp.ρ φ ≤ R ∧ x = Tn Dh Dp γt φ - Dφ φ - (a * R - Dp.ell γt φ)} := by
    obtain ⟨M, hM⟩ := hS'
    refine ⟨M - (Bn - a ^ 2 / (2 * η) + a * R), ?_⟩
    rintro x hx
    have := hM ⟨x, hx, rfl⟩
    simp only at this
    linarith
  refine ⟨bd1, bd2, ?_⟩
  have ne1 : (range fun φ => Tn Dh Dp γt φ - Goff Dp η a γt φ - Dφ φ).Nonempty := range_nonempty _
  have ne2 : {x | ∃ φ, Dp.ρ φ ≤ R ∧ x = Tn Dh Dp γt φ - Dφ φ - (a * R - Dp.ell γt φ)}.Nonempty :=
    ⟨_, 0, by simp [R, div_nonneg ha0 hη.le], rfl⟩
  have s1 : sSup ((fun x => x + Bn) '' range fun φ => Tn Dh Dp γt φ - Goff Dp η a γt φ - Dφ φ) =
      sSup (range fun φ => Tn Dh Dp γt φ - Goff Dp η a γt φ - Dφ φ) + Bn :=
    sSup_image_add_const ne1 bd1 Bn
  have s2 : sSup ((fun x => x + (Bn - a ^ 2 / (2 * η) + a * R)) ''
        {x | ∃ φ, Dp.ρ φ ≤ R ∧ x = Tn Dh Dp γt φ - Dφ φ - (a * R - Dp.ell γt φ)}) =
      sSup {x | ∃ φ, Dp.ρ φ ≤ R ∧ x = Tn Dh Dp γt φ - Dφ φ - (a * R - Dp.ell γt φ)} +
        (Bn - a ^ 2 / (2 * η) + a * R) :=
    sSup_image_add_const ne2 bd2 _
  have hb := hbound
  rw [e1, s1] at hb
  have e2' := e2
  rw [hρ] at e2'
  rw [show {x | ∃ φ, Dh.ρ φ ≤ a / η ∧ x = Dh.ℓ0 φ - conjR Φh (Dh.L φ)} =
    {x | ∃ φ, Dh.ρ φ ≤ R ∧ x = Dh.ℓ0 φ - conjR Φh (Dh.L φ)} from rfl, e2, s2] at hb
  have eR : η / 2 * R ^ 2 = a * R - a ^ 2 / (2 * η) := by simp only [R]; field_simp; ring
  linarith

--> \emph{(Population comparison under the score source condition.)} For
--> $J_{\mathcal{A}}(\gamma) = \eta_{\mathcal{A}}\Psi_{\mathcal{A}}(\gamma)$ with $\griesz \in \operatorname{dom}(\Psi_{\mathcal{A}})$
--> and $L_{\P}\phi^\star = J^*(\dot\chi(\griesz))$ ($\rho(\phi^\star) < \infty$),
--> D_F(\tilde\gamma, \griesz)
-->   + \eta_{\mathcal{A}}\Psi_{\mathcal{A}}(\tilde\gamma)
-->   + \frac{a_{\mathrm{pop}}^2}{4\eta}
-->   \le \eta_{\mathcal{A}}\Psi_{\mathcal{A}}(\griesz) + \eta\,\rho(\phi^\star)^2.
/-- **`\ref{lem:bellman-offset}`(3)**, the inequality. Here `Φ = F + η_{\mathcal A}Ψ` is the
population dispersion part, and `\tilde γ` minimizes `Φ + b²/(2η)`. The true weight `γ_ψ` balances
exactly (`b(γ_ψ) = 0`, `\ref{lem:bellman-telescoping}`(2)). `g = ∇F(γ_ψ)` is a subgradient of
`F` at `γ_ψ`, and the score source condition is `L_\P φ^⋆ = g` (`J^*(\dot χ(γ_ψ))` in the RKHS
instance). -/
theorem bellman_offset_three {Dp : DualData 𝒜 𝒮} {F Ψ : 𝒜 → ℝ≥0∞} {ηA η : ℝ} (hηA : 0 < ηA)
    (hη : 0 < η) {γt γψ g : 𝒜} {φstar : 𝒮}
    (hmin : Dp.primal (fun γ => F γ + ENNReal.ofReal ηA * Ψ γ) η γt ≤
      Dp.primal (fun γ => F γ + ENNReal.ofReal ηA * Ψ γ) η γψ)
    (hFψ : F γψ ≠ ⊤) (hΨψ : Ψ γψ ≠ ⊤) (hbψ : Dp.bias γψ = 0)
    (_hg : IsSubgrad F γψ g) (hsource : Dp.L φstar = g) :
    let a := (Dp.bias γt).toReal
    F γt ≠ ⊤ ∧ Ψ γt ≠ ⊤ ∧ Dp.bias γt ≠ ⊤ ∧
    bregman (fun γ => (F γ).toReal) g γt γψ + ηA * (Ψ γt).toReal + a ^ 2 / (4 * η) ≤
      ηA * (Ψ γψ).toReal + η * Dp.ρ φstar ^ 2 := by
  intro a
  set Φ := fun γ => F γ + ENNReal.ofReal ηA * Ψ γ
  have hΦψ : Φ γψ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hFψ, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΨψ⟩
  have hpψ := Dp.primal_toReal hη hΦψ (by rw [hbψ]; exact ENNReal.zero_ne_top)
  have hγt : Dp.primal Φ η γt ≠ ⊤ := ne_top_of_le_ne_top hpψ.1 hmin
  obtain ⟨hΦt, hbt⟩ := Dp.primal_ne_top hγt
  obtain ⟨hFt, hΨt'⟩ := ENNReal.add_ne_top.mp hΦt
  have hΨt : Ψ γt ≠ ⊤ := by
    intro h; apply hΨt'; rw [h, ENNReal.mul_top]; simp [hηA]
  refine ⟨hFt, hΨt, hbt, ?_⟩
  have hpt := (Dp.primal_toReal hη hΦt hbt).2
  have hle := (ENNReal.toReal_le_toReal hγt hpψ.1).mpr hmin
  rw [hpt, hpψ.2, hbψ] at hle
  have hz : (ENNReal.toReal 0) ^ 2 / (2 * η) = 0 := by simp
  have ha_def : a = (Dp.bias γt).toReal := rfl
  have split : ∀ γ, F γ ≠ ⊤ → Ψ γ ≠ ⊤ → (Φ γ).toReal = (F γ).toReal + ηA * (Ψ γ).toReal := by
    intro γ h1 h2
    simp only [Φ]
    rw [ENNReal.toReal_add h1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hηA.le]
  rw [split γt hFt hΨt, split γψ hFψ hΨψ] at hle
  -- `ℓ_{γ_ψ}(φ^⋆) = 0`, so `⟪γ_ψ - \tilde γ, g⟫ = ℓ_{\tilde γ}(φ^⋆) ≤ a ρ(φ^⋆)`.
  have hzero : Dp.ell γψ φstar = 0 := by
    have hb0 : Dp.bias γψ ≠ ⊤ := by rw [hbψ]; exact ENNReal.zero_ne_top
    have h1 := Dp.ell_le_bias_mul hb0 φstar
    have h2 := Dp.ell_le_bias_mul hb0 (-φstar)
    rw [hbψ, ENNReal.toReal_zero, zero_mul] at h1 h2
    have : Dp.ell γψ (-φstar) = -Dp.ell γψ φstar := by simpa using Dp.ell_smul γψ (-1) φstar
    linarith
  have hlt := Dp.ell_le_bias_mul hbt φstar
  have hinner : ⟪g, γt - γψ⟫ = -Dp.ell γt φstar := by
    have : Dp.ell γt φstar - Dp.ell γψ φstar = ⟪γψ - γt, Dp.L φstar⟫ := by
      simp only [DualData.ell, inner_sub_left]; ring
    rw [hzero, sub_zero, hsource] at this
    rw [real_inner_comm, inner_sub_left, ← neg_sub, ← inner_sub_left, ← this]
  have amgm : a * Dp.ρ φstar ≤ a ^ 2 / (4 * η) + η * Dp.ρ φstar ^ 2 := by
    have h0 : 0 ≤ (a - 2 * η * Dp.ρ φstar) ^ 2 / (4 * η) := by positivity
    have e : (a - 2 * η * Dp.ρ φstar) ^ 2 / (4 * η) =
        a ^ 2 / (4 * η) - a * Dp.ρ φstar + η * Dp.ρ φstar ^ 2 := by field_simp; ring
    linarith
  simp only [bregman, hinner]
  have e4 : a ^ 2 / (4 * η) = a ^ 2 / (2 * η) - a ^ 2 / (4 * η) := by field_simp; ring
  rw [← ha_def] at hle hlt
  linarith

/-- **`\ref{lem:bellman-offset}`(3), "Hence"** (deterministic part), at `η_{\mathcal A} = η`.
`a_{pop} ≤ 2η(Ψ(γ_ψ) + ρ(φ^⋆)²)^{1/2}`, so `a_{pop} = O(η)` and `R = a_{pop}/η = O(1)`, and
`Ψ(\tilde γ) ≤ Ψ(γ_ψ) + ρ(φ^⋆)²`, so `Ψ(\tilde γ) = O(1)`. The bounds are uniform in `η`. -/
theorem bellman_offset_three_hence {Dp : DualData 𝒜 𝒮} {F Ψ : 𝒜 → ℝ≥0∞} {η : ℝ} (hη : 0 < η)
    {γt γψ g : 𝒜} {φstar : 𝒮}
    (hmin : Dp.primal (fun γ => F γ + ENNReal.ofReal η * Ψ γ) η γt ≤
      Dp.primal (fun γ => F γ + ENNReal.ofReal η * Ψ γ) η γψ)
    (hFψ : F γψ ≠ ⊤) (hΨψ : Ψ γψ ≠ ⊤) (hbψ : Dp.bias γψ = 0)
    (hg : IsSubgrad F γψ g) (hsource : Dp.L φstar = g) :
    (Dp.bias γt).toReal ≤ 2 * η * Real.sqrt ((Ψ γψ).toReal + Dp.ρ φstar ^ 2) ∧
    (Dp.bias γt).toReal / η ≤ 2 * Real.sqrt ((Ψ γψ).toReal + Dp.ρ φstar ^ 2) ∧
    (Ψ γt).toReal ≤ (Ψ γψ).toReal + Dp.ρ φstar ^ 2 := by
  obtain ⟨hFt, -, -, h⟩ := bellman_offset_three hη hη hmin hFψ hΨψ hbψ hg hsource
  have hD : 0 ≤ bregman (fun γ => (F γ).toReal) g γt γψ := by
    have := hg.2 γt hFt
    simp only [bregman]; linarith
  set a := (Dp.bias γt).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hΨ0 : 0 ≤ (Ψ γt).toReal := ENNReal.toReal_nonneg
  have hsq : a ^ 2 ≤ (2 * η) ^ 2 * ((Ψ γψ).toReal + Dp.ρ φstar ^ 2) := by
    have : a ^ 2 / (4 * η) ≤ η * (Ψ γψ).toReal + η * Dp.ρ φstar ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hroot : a ≤ 2 * η * Real.sqrt ((Ψ γψ).toReal + Dp.ρ φstar ^ 2) := by
    have hnn : 0 ≤ (Ψ γψ).toReal + Dp.ρ φstar ^ 2 := by positivity
    rw [← Real.sqrt_sq ha, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * η), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨hroot, ?_, ?_⟩
  · rw [div_le_iff₀ hη]; linarith
  · have : η * (Ψ γt).toReal ≤ η * ((Ψ γψ).toReal + Dp.ρ φstar ^ 2) := by
      have : 0 ≤ a ^ 2 / (4 * η) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left this hη

end SurvivalDynamics

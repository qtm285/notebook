import CoreOffset
import CoreRetarget

/-!
# `\ref{lem:bellman-offset}` as printed at `9b90e58` (re-target)

Each part is the core lemma at the bias parameter `η_b = 2η` (see `CoreRetarget`).

* `Gprint`: `G(φ) = ζ^⋆_η(ρ(φ)) + ζ_η(b_P) - ℓ_{\tildeγ,\P}(φ) = ηρ(φ)² + b_P²/(4η) - ℓ`, which is
  `Goff` at `2η`.
* `bellman_offset_one_print`: Part 1, with `B_n = \hatΦ(\tildeγ) + ζ_η(b_P)` and
  `G ≥ η(ρ - R)²`, `R = b_P/(2η)`.
* `bellman_offset_two_print`: Part 2, with `\{b(\hatγ) - b_P\}²/(4η) ≤ \hatΞ_R`.
* `bellman_offset_three_print`: Part 3,
  `D_F(\tildeγ,γ_{\dotψ}) + η_ΓΨ(\tildeγ) + b_P²/(8η) ≤ η_ΓΨ(γ_{\dotψ}) + 2ηρ(φ^⋆)²`.

Constants, old (`1e6277d`) → new (`9b90e58`):
* `B_n`: `+ a²/(2η)` → `+ b_P²/(4η)`;
* `G`: `(η/2)ρ² + a²/(2η)` → `ηρ² + b_P²/(4η)`, with lower bound `(η/2)(ρ - a/η)²` → `η(ρ - b_P/(2η))²`;
* Part 2 left side: `/(2η)` → `/(4η)`;
* Part 3: `a²/(4η)` → `b_P²/(8η)`, and `ηρ(φ^⋆)²` → `2ηρ(φ^⋆)²`.
-/

open Set
open scoped ENNReal

noncomputable section

namespace SurvivalDynamics

variable {𝒜 𝒮 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [AddCommGroup 𝒮] [Module ℝ 𝒮]

/-- `G(φ) = ηρ(φ)² + b_P²/(4η) - ℓ_{\tildeγ,\P}(φ)` (`9b90e58`). -/
def Gprint (Dp : DualData 𝒜 𝒮) (η b : ℝ) (γt : 𝒜) (φ : 𝒮) : ℝ :=
  η * Dp.ρ φ ^ 2 + b ^ 2 / (4 * η) - Dp.ell γt φ

theorem Goff_two (Dp : DualData 𝒜 𝒮) (η b : ℝ) (γt : 𝒜) :
    Goff Dp (2 * η) b γt = Gprint Dp η b γt := by
  funext φ; simp only [Goff, Gprint]
  rw [show (2 : ℝ) * (2 * η) = 4 * η by ring]; ring

-- ---- \ref{lem:bellman-offset} (1), at 9b90e58 ----
--> L_{\hP}^\conj(\phi) + B_n
-->   = D_{\hat\Phi^\conj}\bigl(L_{\hP}\phi, \hat u^\star\bigr) + G(\phi) - T_n(\phi),
--> G(\phi) \ge \eta\bigl(\rho(\phi) - R\bigr)^2 \ge 0.
/-- **`\ref{lem:bellman-offset}`(1) as printed at `9b90e58`.** -/
theorem bellman_offset_one_print [CompleteSpace 𝒜] {Dh Dp : DualData 𝒜 𝒮} (hρ : Dh.ρ = Dp.ρ) {c : ℝ}
    {Φh : 𝒜 → ℝ≥0∞} (hΦ : ConvReg c Φh) {η b : ℝ} (hη : 0 < η) {γt ustar : 𝒜}
    (hsub : IsSubgrad Φh γt ustar) :
    (∀ φ, (conjR Φh (Dh.L φ) - Dh.ℓ0 φ + η * Dh.ρ φ ^ 2) + ((Φh γt).toReal + b ^ 2 / (4 * η)) =
      bregConjAt Φh γt ustar (Dh.L φ) + Gprint Dp η b γt φ - Tn Dh Dp γt φ) ∧
    (Dp.bias γt ≠ ⊤ → b = (Dp.bias γt).toReal →
      ∀ φ, η * (Dp.ρ φ - b / (2 * η)) ^ 2 ≤ Gprint Dp η b γt φ ∧
        0 ≤ η * (Dp.ρ φ - b / (2 * η)) ^ 2) := by
  obtain ⟨h1, h2⟩ := bellman_offset_one hρ hΦ (by positivity : 0 < 2 * η) (a := b) hsub
  rw [Goff_two] at h1 h2
  refine ⟨fun φ => ?_, fun hb hbe φ => ?_⟩
  · have := h1 φ
    rw [← dual_print, show b ^ 2 / (4 * η) = b ^ 2 / (2 * (2 * η)) by ring_nf]
    exact this
  · have := h2 hb hbe φ
    rwa [show 2 * η / 2 = η by ring] at this

-- ---- \ref{lem:bellman-offset} (2), at 9b90e58 ----
--> \frac{\{b(\hgamma) - b_{\P}(\tilde\gamma)\}^2}{4\eta}
-->   \le \widehat\Xi_R
-->   = \sup_{\phi \in \mathcal{S}}\bigl\{T_n(\phi) - G(\phi) - D_{\hat\Phi^\conj}(L_{\hP}\phi, \hat u^\star)\bigr\}
-->     - \sup_{\rho(\phi) \le R}\bigl\{T_n(\phi) - D_{\hat\Phi^\conj}(L_{\hP}\phi, \hat u^\star) - \{b_{\P}(\tilde\gamma)R - \ell_{\tilde\gamma,\P}(\phi)\}\bigr\}.
/-- **`\ref{lem:bellman-offset}`(2) as printed at `9b90e58`.** `H` is the sample problem at the
core's bias parameter `2η`. -/
theorem bellman_offset_two_print [CompleteSpace 𝒜] {Dh Dp : DualData 𝒜 𝒮} (hρ : Dh.ρ = Dp.ρ)
    {c : ℝ} {Φh : 𝒜 → ℝ≥0∞} {η : ℝ} (H : DualityHyp Dh c Φh (2 * η)) {γt ustar : 𝒜}
    (hsub : IsSubgrad Φh γt ustar) (b : ℝ) (hb : 0 < b ∨ b = 0) :
    let R := b / (2 * η)
    let Dφ := fun φ => bregConjAt Φh γt ustar (Dh.L φ)
    ((Dh.bias H.γhat).toReal - b) ^ 2 / (4 * η) ≤
      sSup (range fun φ => Tn Dh Dp γt φ - Gprint Dp η b γt φ - Dφ φ) -
        sSup {x | ∃ φ, Dp.ρ φ ≤ R ∧ x = Tn Dh Dp γt φ - Dφ φ - (b * R - Dp.ell γt φ)} := by
  intro R Dφ
  obtain ⟨-, -, h⟩ := bellman_offset_two hρ H hsub b hb
  simp only [Goff_two, show (2 : ℝ) * (2 * η) = 4 * η by ring] at h
  exact h

-- ---- \ref{lem:bellman-offset} (3), at 9b90e58 ----
--> D_F(\tilde\gamma, \griesz)
-->   + \eta_\Gamma\Psi_\Gamma(\tilde\gamma)
-->   + \frac{b_{\P}(\tilde\gamma)^2}{8\eta}
-->   \le \eta_\Gamma\Psi_\Gamma(\griesz) + 2\eta\,\rho(\phi^\star)^2.
/-- **`\ref{lem:bellman-offset}`(3) as printed at `9b90e58`.** `\tildeγ` minimizes
`F + η_ΓΨ + ζ_η(b)`, i.e. the core primal at bias `2η`. -/
theorem bellman_offset_three_print [CompleteSpace 𝒜] {Dp : DualData 𝒜 𝒮} {F Ψ : 𝒜 → ℝ≥0∞} {ηΓ η : ℝ}
    (hηΓ : 0 < ηΓ) (hη : 0 < η) {γt γψ g : 𝒜} {φstar : 𝒮}
    (hmin : Dp.primal (fun γ => F γ + ENNReal.ofReal ηΓ * Ψ γ) (2 * η) γt ≤
      Dp.primal (fun γ => F γ + ENNReal.ofReal ηΓ * Ψ γ) (2 * η) γψ)
    (hFψ : F γψ ≠ ⊤) (hΨψ : Ψ γψ ≠ ⊤) (hbψ : Dp.bias γψ = 0)
    (hg : IsSubgrad F γψ g) (hsource : Dp.L φstar = g) :
    let b := (Dp.bias γt).toReal
    bregman (fun γ => (F γ).toReal) g γt γψ + ηΓ * (Ψ γt).toReal + b ^ 2 / (8 * η) ≤
      ηΓ * (Ψ γψ).toReal + 2 * η * Dp.ρ φstar ^ 2 := by
  intro b
  obtain ⟨-, -, -, h⟩ :=
    bellman_offset_three hηΓ (by positivity : 0 < 2 * η) hmin hFψ hΨψ hbψ hg hsource
  rwa [show (4 : ℝ) * (2 * η) = 8 * η by ring] at h

end SurvivalDynamics

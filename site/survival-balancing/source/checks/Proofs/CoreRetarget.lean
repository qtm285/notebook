import CoreDuality

/-!
# Printed instances at `9b90e58` (re-target step 1, η)

At `9b90e58` the bias penalty is `ζ_η(b) = b²/(4η)`, with dual `ζ^⋆_η(r) = ηr²`. The ridge is still
`J_Γ = (η_Γ/2)‖·‖²` with `η_Γ = η`. The Lean core keeps the convention `b²/(2η_b)` with dual
`(η_b/2)ρ²`, and carries the ridge `η_J` separately (`CoreBalancing`, `CoreBalancingAsymp`). The
printed instance is `η_b = 2η`, `η_J = η`.

* `primal_print`: `\hat Φ(γ) + ζ_η(b(γ))` is `D.primal Φ (2η)`.
* `dual_print`: `L^⋆_{\hP}(φ) = \hat Φ^⋆(L_{\hP}φ) - \hP ℓ_0(φ) + ηρ(φ)²` is `D.dual Φ (2η)`.
* `bellman_duality_three_print`: `\ref{lem:bellman-duality}`(3) as printed at `9b90e58`.

Constants, old (`1e6277d`) → new (`9b90e58`):
* bias penalty `b²/(2η)` → `b²/(4η)`;
* dual `(η/2)ρ²` → `ηρ²`;
* `R = a_{pop}/η` → `R = b_P/(2η)`;
* Part (3): `(\hat b - a_{pop})²/(2η)` → `\{b(\hatγ) - b_P(\tildeγ)\}²/(4η)`, and
  `(η/2)R²` → `ζ^⋆_η(R) = ηR²`.
-/

open Set
open scoped ENNReal

noncomputable section

namespace SurvivalDynamics

variable {𝒜 𝒮 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [AddCommGroup 𝒮] [Module ℝ 𝒮]

--> $\min_{\gamma \in \Gamma}\{\hat\Phi(\gamma) + \zeta_\eta(b(\gamma))\} = -\inf_{\phi \in \mathcal{S}} L_{\hP}^\conj(\phi)$
/-- `\hat Φ(γ) + ζ_η(b(γ))`, `ζ_η(b) = b²/(4η)`, is the core primal at `η_b = 2η`. -/
theorem primal_print (D : DualData 𝒜 𝒮) (Φ : 𝒜 → ℝ≥0∞) (η : ℝ) (γ : 𝒜) :
    D.primal Φ (2 * η) γ = Φ γ + D.bias γ ^ 2 / ENNReal.ofReal (4 * η) := by
  simp only [DualData.primal]
  congr 3
  ring

/-- `L^⋆_{\hP}(φ) = \hat Φ^⋆(L_{\hP}φ) - \hP ℓ_0(φ) + ζ^⋆_η(ρ(φ))`, `ζ^⋆_η(r) = ηr²`, is the core dual
at `η_b = 2η`. -/
theorem dual_print (D : DualData 𝒜 𝒮) (Φ : 𝒜 → ℝ≥0∞) (η : ℝ) (φ : 𝒮) :
    D.dual Φ (2 * η) φ = conjR Φ (D.L φ) - D.ℓ0 φ + η * D.ρ φ ^ 2 := by
  simp only [DualData.dual]
  ring

-- ---- \ref{lem:bellman-duality} (3), at 9b90e58 ----
--> \item \emph{(Main Bregman scalar bias bound.)} With $R = b_{\P}(\tilde\gamma)/(2\eta)$ and
--> $\bar v(R) := \sup_{\rho(\phi) \le R}\{\hP\ell_0(\phi) - \hat\Phi^\conj(L_{\hP}\phi)\}$,
--> 0 \le D_{\zeta_\eta}\bigl(b(\hgamma), b_{\P}(\tilde\gamma)\bigr)
-->   = \frac{\{b(\hgamma) - b_{\P}(\tilde\gamma)\}^2}{4\eta}
-->   \le \widehat\Xi_R
-->   := \sup_{\phi \in \mathcal{S}}\{-L_{\hP}^\conj(\phi)\} + \zetase(R) - \bar v(R).
/-- **`\ref{lem:bellman-duality}`(3) as printed at `9b90e58`**, Hilbert instance, for every
`b_P ≥ 0`. `H` is the sample problem's hypotheses at the core's bias parameter `η_b = 2η`. -/
theorem bellman_duality_three_print [CompleteSpace 𝒜] {D : DualData 𝒜 𝒮} {c₀ : ℝ}
    {Φ : 𝒜 → ℝ≥0∞} {η : ℝ} (H : DualityHyp D c₀ Φ (2 * η)) (bP : ℝ) (hbP : 0 ≤ bP) :
    let b := (D.bias H.γhat).toReal
    let R := bP / (2 * η)
    let vbar := sSup {x | ∃ φ, D.ρ φ ≤ R ∧ x = D.ℓ0 φ - conjR Φ (D.L φ)}
    0 ≤ (b - bP) ^ 2 / (4 * η) ∧
    (b - bP) ^ 2 / (4 * η) ≤
      sSup (range fun φ => -(conjR Φ (D.L φ) - D.ℓ0 φ + η * D.ρ φ ^ 2)) + η * R ^ 2 - vbar := by
  intro b R vbar
  obtain ⟨-, -, h0, h1⟩ := bellman_duality_three H bP hbP
  have e4 : (2 : ℝ) * (2 * η) = 4 * η := by ring
  have e2 : 2 * η / 2 = η := by ring
  have edual : (fun φ => -D.dual Φ (2 * η) φ) =
      fun φ => -(conjR Φ (D.L φ) - D.ℓ0 φ + η * D.ρ φ ^ 2) := by
    funext φ; rw [dual_print]
  simp only [e4, e2, edual] at h0 h1
  exact ⟨h0, h1⟩

end SurvivalDynamics

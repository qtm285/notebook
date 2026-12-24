import VisitObjective
import CoreDispReg
import CoreSandwich

/-!
# Existence of the visits minimizer (`\ref{lem:bellman-duality}`(1) in the visits instance)

`ker ρ = span{𝟙}`, so the bias is finite at any `g` calibrating `𝟙` (`bias_le_of_calib`). The constant
`c₀𝟙`, with `c₀ = Q(1)/Q[I_{K-1}]`, calibrates (`ell_const_one`; the print's `γ₀`, L5078), and its cost
is finite when `χ(c₀) < ∞`. Then `lem:bellman-duality`(1) gives the minimizer (`exists_isMinimizer`).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

variable (s : ℝ) [Fact (1 / 2 < s)] {k : ℕ} {d : Fin (k + 1) → ℕ}
variable (Q : Measure (Obs k d)) [IsFiniteMeasure Q] (hQ : ∀ᵐ o ∂Q, InCube o)

theorem iota_oneV (t : Fin (k + 1)) {y : Fin (d t) → ℝ} (hy : y ∈ cube (d t)) :
    iota s (oneV (d := d) s) t y = 1 :=
  evalH_constH s 1 hy

theorem iota_const (c : ℝ) (t : Fin (k + 1)) {y : Fin (d t) → ℝ} (hy : y ∈ cube (d t)) :
    iota s (c • oneV (d := d) s) t y = c := by
  rw [iota_smul, iota_oneV s t hy, mul_one]

include hQ

/-- `ℓ_g` is linear in `φ`. -/
theorem ell_sub_smul (g φ v : GammaV s d) (c : ℝ) :
    (DualV s Q hQ).ell g φ = (DualV s Q hQ).ell g (φ - c • v) + c * (DualV s Q hQ).ell g v := by
  simp only [DualData.ell, map_sub, map_smul, inner_sub_right, inner_smul_right, smul_eq_mul]
  ring

/-- `|ℓ_g(ψ)| ≤ B_g‖ψ‖`. -/
theorem ell_le_norm (g ψ : GammaV s d) :
    (DualV s Q hQ).ell g ψ ≤
      ((KV (d := d) s).κ * (Q univ).toReal + fBound s Q g) * ‖ψ‖ := by
  have h0 : |∫ o, iota s ψ 0 (o.1 0) ∂Q| ≤ (KV (d := d) s).κ * ‖ψ‖ * (Q univ).toReal := by
    have := norm_integral_le_of_norm_le_const (μ := Q) (C := (KV (d := d) s).κ * ‖ψ‖)
      (f := fun o => iota s ψ 0 (o.1 0))
      (hQ.mono fun o ho => by rw [Real.norm_eq_abs]; exact abs_iota_le s ψ 0 (ho 0))
    rwa [Real.norm_eq_abs] at this
  have h1 : |⟪g, LV s Q hQ ψ⟫_ℝ| ≤ fBound s Q ψ * ‖g‖ := by
    rw [inner_LV]; exact fLin_bound s Q hQ ψ g
  have hsym : fBound s Q ψ * ‖g‖ = fBound s Q g * ‖ψ‖ := by simp only [fBound]; ring
  simp only [DualData.ell, DualV]
  show ∫ o, iota s ψ 0 (o.1 0) ∂Q - ⟪g, LV s Q hQ ψ⟫_ℝ ≤ _
  have := le_abs_self (∫ o, iota s ψ 0 (o.1 0) ∂Q)
  have := neg_abs_le ⟪g, LV s Q hQ ψ⟫_ℝ
  nlinarith

/-- **Finite bias from calibration.** If `ℓ_g(𝟙) = 0` then `\hat b(g) ≤ B_g`. -/
theorem bias_le_of_calib (g : GammaV s d) (hcal : (DualV s Q hQ).ell g (oneV s) = 0) :
    (DualV s Q hQ).bias g ≤ ENNReal.ofReal ((KV (d := d) s).κ * (Q univ).toReal + fBound s Q g) := by
  set B := (KV (d := d) s).κ * (Q univ).toReal + fBound s Q g
  have hB : 0 ≤ B := by
    simp only [B, fBound]
    have := (KV (d := d) s).kappa_pos.le
    positivity
  refine iSup₂_le fun φ hφ => ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hρ : ⨅ c : ℝ, ‖φ - c • oneV s‖ < 1 + δ / (B + 1) := by
    have : (DualV s Q hQ).ρ φ = ⨅ c : ℝ, ‖φ - c • oneV s‖ := rhoV_eq_iInf s φ
    rw [← this]
    have : 0 < δ / (B + 1) := by positivity
    linarith
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hρ
  rw [ell_sub_smul s Q hQ g φ (oneV s) c, hcal, mul_zero, add_zero]
  calc (DualV s Q hQ).ell g (φ - c • oneV s) ≤ B * ‖φ - c • oneV s‖ := ell_le_norm s Q hQ g _
    _ ≤ B * (1 + δ / (B + 1)) := mul_le_mul_of_nonneg_left hc.le hB
    _ ≤ B + δ := by
        rw [mul_add, mul_one, mul_div_assoc']
        have : B * δ / (B + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith

/-- **The constant weight's calibration**: `ℓ_{c𝟙}(𝟙) = Q(1) − c·Q[I_{K-1}]`. -/
theorem ell_const_one (c : ℝ) :
    (DualV s Q hQ).ell (c • oneV s) (oneV s) =
      (Q univ).toReal - c * ∫ o, ind (regB o (Fin.last k)) ∂Q := by
  simp only [DualData.ell, DualV]
  show ∫ o, iota s (oneV s) 0 (o.1 0) ∂Q - ⟪c • oneV s, LV s Q hQ (oneV s)⟫_ℝ = _
  rw [inner_smul_left, inner_LV, RCLike.conj_to_real]
  have h0 : ∫ o, iota s (oneV (d := d) s) 0 (o.1 0) ∂Q = (Q univ).toReal := by
    rw [show (Q univ).toReal = ∫ _o, (1 : ℝ) ∂Q by simp [Measure.real]]
    exact integral_congr_ae (hQ.mono fun o ho => iota_oneV s 0 (ho 0))
  have h1 : ∫ o, Fint s (oneV s) (oneV s) o ∂Q = ∫ o, ind (regB o (Fin.last k)) ∂Q := by
    refine integral_congr_ae (hQ.mono fun o ho => ?_)
    simp only [Fint, wV]
    rw [Finset.sum_eq_single (Fin.last k)]
    · have hlast : ¬ (Fin.last k).val + 1 < k + 1 := by simp
      simp only [nextVal, hlast, ↓reduceDIte, iota_oneV s _ (ho _)]
      ring
    · intro t _ ht
      have hlt : t.val + 1 < k + 1 := by
        have := Fin.val_lt_last ht; omega
      simp only [nextVal, hlt, ↓reduceDIte, iota_oneV s _ (ho _)]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, h1]

/-- `F(c𝟙) ≤ χ(c)Q(1) < ∞` when `χ(c) < ∞`. -/
theorem dispF_const_ne_top (χ : Dispersion) (c : ℝ) (hc : χ.χ c ≠ ⊤) :
    dispF (KV s) χ (mV Q) (c • oneV s) ≠ ⊤ := by
  rw [← disp_eq s Q hQ χ (c • oneV s)]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) ?_
  refine ENNReal.sum_ne_top.mpr fun t _ => ?_
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (measure_ne_top Q univ)) ?_
  calc ∫⁻ o, (if regB o t then χ.χ (iota s (c • oneV s) t (o.1 t)) else 0) ∂Q
      ≤ ∫⁻ _o, χ.χ c ∂Q :=
        lintegral_mono_ae (hQ.mono fun o ho => by
          split_ifs
          · rw [iota_const s c t (ho t)]
          · exact bot_le)
    _ = χ.χ c * Q univ := lintegral_const _

-- ---- \ref{lem:bellman-duality} (1), in the visits instance ----
--> and that both the sample and population problems admit a finite-cost weight $\gamma_0 \in \operatorname{dom}(\hat\Phi) \cap \operatorname{dom}(\Phi)$ with $b(\gamma_0) < \infty$ and $b_{\P}(\gamma_0) < \infty$.
/-- **The `lem:bellman-duality` hypotheses for the visits problem** under `Q`, from the constant
weight `γ₀ = c𝟙` (finite cost when `Q(1) = c·Q[I_{K-1}]` and `χ(c) < ∞`). -/
theorem dualityHyp_const (ηA η' : ℝ) (hηA : 0 < ηA) (hη' : 0 < η') (χ : Dispersion) (c : ℝ)
    (hcal : (Q univ).toReal = c * ∫ o, ind (regB o (Fin.last k)) ∂Q) (hc : χ.χ c ≠ ⊤) :
    DualityHyp (DualV s Q hQ) ηA (withRidge (dispF (KV s) χ (mV Q)) ηA) η' := by
  have hF0 : dispF (KV s) χ (mV Q) (c • oneV s) ≠ ⊤ := dispF_const_ne_top s Q hQ χ c hc
  have hcal' : (DualV s Q hQ).ell (c • oneV s) (oneV s) = 0 := by
    rw [ell_const_one, hcal]; ring
  have hΦ0 : withRidge (dispF (KV s) χ (mV Q)) ηA (c • oneV s) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hF0, ENNReal.ofReal_ne_top⟩
  have hb0 : (DualV s Q hQ).bias (c • oneV s) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bias_le_of_calib s Q hQ _ hcal')
  exact { reg := withRidge_reg (dispF_convex _ χ _) (dispF_lsc _ χ _) ⟨_, hF0⟩ hηA
          eta_pos := hη'
          finite_cost := ⟨c • oneV s, hΦ0, hb0⟩ }

-- ---- \ref{lem:bellman-duality} (1), in the visits instance ----
--> and that both the sample and population problems admit a finite-cost weight $\gamma_0 \in \operatorname{dom}(\hat\Phi) \cap \operatorname{dom}(\Phi)$ with $b(\gamma_0) < \infty$ and $b_{\P}(\gamma_0) < \infty$.
/-- **The visits weight problem has a minimizer** under `Q` whenever the constant `c` calibrates
(`Q(1) = c·Q[I_{K-1}]`) and `χ(c) < ∞`: `γ₀ = c𝟙` is the finite-cost weight of
`lem:bellman-duality`, and part (1) gives the minimizer. -/
theorem exists_isMinimizer (ηA η' : ℝ) (hηA : 0 < ηA) (hη' : 0 < η') (χ : Dispersion) (c : ℝ)
    (hcal : (Q univ).toReal = c * ∫ o, ind (regB o (Fin.last k)) ∂Q) (hc : χ.χ c ≠ ⊤) :
    ∃ γ, IsMinimizer s ηA η' χ (popAvg Q) γ := by
  obtain ⟨⟨g, ⟨-, hmin⟩, -⟩, -⟩ :=
    bellman_duality_one (dualityHyp_const s Q hQ ηA η' hηA hη' χ c hcal hc)
  exact ⟨iota s g, (isMinimizer_iota_iff s Q hQ ηA η' hηA.le χ g).mpr hmin⟩

end VisitHilbert
end SurvivalDynamics

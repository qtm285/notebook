import ChevetTnRate

/-!
# The printed `T_n` rate (M1d, step 8 of `\ref{lem:bellman-chevet}`)

The print's condition `n t^{2+2α} ≳ 1` is `nσ^{2+2α} ≥ κ > 0`, with `σ²` the population radius.
Under it, the fixed-point bound of `Tn_rate_fixed` is at most `C_xσ²`, and

`\E\sup_k|n^{-1}∑_i(H_k(z_i) - P_iH_k)| ≤ 2c_γ^{-1}C_T\,σ^{1-α}/√n`.

The constants are:
* `C_x = 3 + (9a₀² + (3b₀)^{2/(1+α)})κ^{-1/(1+α)}`;
* `C_T = √C_x\,M^α + C_D√A(2√C_x)^{1-α}/(1-α)`;
* `a₀ = 2c_γ^{-1}M` and `b₀ = 2c_γ^{-1}C_D√A₂(2M)^{1-α}/(1-α)`.

They depend only on `M`, `A`, `α` and `κ`. This is the printed
`\E\sup_h|T_n(h)| ≲ t^{1-α}/√n`, with `σ = O(t)`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter

noncomputable section

namespace SurvivalDynamics.Chevet
open BanachChevet

/-- `a₀ = 2c_γ^{-1}M`. -/
def TnA0 (M : ℝ) : ℝ := 2 * cAbs⁻¹ * M

/-- `b₀ = 2c_γ^{-1}C_D√A₂(2M)^{1-α}/(1-α)`. -/
def TnB0 (M A α : ℝ) : ℝ :=
  2 * cAbs⁻¹ * CD * Real.sqrt (A * (2 * M) ^ (2 * α)) * (2 * M) ^ (1 - α) / (1 - α)

theorem TnA_eq (M : ℝ) (n : ℕ) : TnA M n = TnA0 M / Real.sqrt n := rfl

theorem TnB_eq (M A α : ℝ) (n : ℕ) : TnB M A α n = TnB0 M A α / Real.sqrt n := by
  unfold TnB TnB0; rw [div_div, mul_comm (1 - α)]

/-- `C_x = 3 + (9a₀² + (3b₀)^{2/(1+α)})κ^{-1/(1+α)}`. -/
def TnCx (M A α κ : ℝ) : ℝ :=
  3 + (9 * TnA0 M ^ 2 + (3 * TnB0 M A α) ^ (2 / (1 + α))) * κ ^ (-(1 / (1 + α)))

/-- **The fixed point under `nσ^{2+2α} ≥ κ`**:
`3σ² + 9(a₀/√n)² + (3b₀/√n)^{2/(1+α)} ≤ C_xσ²`. -/
theorem fixed_point_le_Cx {a₀ b₀ α κ σ2 : ℝ} {n : ℕ} (hb : 0 ≤ b₀)
    (hα0 : 0 ≤ α) (hκ : 0 < κ) (hσ0 : 0 ≤ σ2) (hn : 0 < n) (hnσ : κ ≤ n * σ2 ^ (1 + α)) :
    3 * σ2 + 9 * (a₀ / Real.sqrt n) ^ 2 + (3 * (b₀ / Real.sqrt n)) ^ (2 / (1 + α)) ≤
      (3 + (9 * a₀ ^ 2 + (3 * b₀) ^ (2 / (1 + α))) * κ ^ (-(1 / (1 + α)))) * σ2 := by
  set r := 1 / (1 + α) with hr
  have h1α : 0 < 1 + α := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one h1α]; linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hq : (2 : ℝ) / (1 + α) = 2 * r := by rw [hr]; ring
  -- `(a₀/√n)² = a₀²/n` and `(3b₀/√n)^{2r} = (3b₀)^{2r}n^{-r}`
  have e1 : (a₀ / Real.sqrt n) ^ 2 = a₀ ^ 2 * n ^ (-(1 : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hn0.le, Real.rpow_neg_one, div_eq_mul_inv]
  have e2 : (3 * (b₀ / Real.sqrt n)) ^ (2 / (1 + α)) = (3 * b₀) ^ (2 / (1 + α)) * (n : ℝ) ^ (-r) := by
    rw [mul_div_assoc', Real.div_rpow (by positivity) (Real.sqrt_nonneg _), hq,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le, Real.rpow_neg hn0.le, div_eq_mul_inv]
    congr 2; ring
  -- `n^{-1} ≤ n^{-r} ≤ κ^{-r}σ²`
  have h4 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have h3 : (n : ℝ) ^ (-r) ≤ κ ^ (-r) * σ2 := by
    have hσpos : 0 < σ2 := by
      rcases hσ0.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by linarith), mul_zero] at hnσ; linarith
      · exact h
    have hk : κ ^ r ≤ (n : ℝ) ^ r * σ2 := by
      calc κ ^ r ≤ ((n : ℝ) * σ2 ^ (1 + α)) ^ r := Real.rpow_le_rpow hκ.le hnσ hr0.le
        _ = (n : ℝ) ^ r * σ2 := by
            rw [Real.mul_rpow hn0.le (Real.rpow_nonneg hσ0 _), ← Real.rpow_mul hσ0, hr,
              mul_one_div_cancel h1α.ne', Real.rpow_one]
    have hkr : 0 < κ ^ r := Real.rpow_pos_of_pos hκ r
    have hnr : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn0 r
    rw [Real.rpow_neg hn0.le, Real.rpow_neg hκ.le, inv_mul_eq_div, inv_le_iff_one_le_mul₀ hnr,
      div_mul_eq_mul_div, le_div_iff₀ hkr, one_mul]
    linarith
  rw [e1, e2]
  have hA : 0 ≤ 9 * a₀ ^ 2 := by positivity
  have hB : 0 ≤ (3 * b₀) ^ (2 / (1 + α)) := Real.rpow_nonneg (by positivity) _
  have hneg : κ ^ (-(1 / (1 + α))) = κ ^ (-r) := by rw [hr]
  rw [hneg]
  nlinarith [mul_le_mul_of_nonneg_left (h4.trans h3) hA, mul_le_mul_of_nonneg_left h3 hB]

/-- `C_T = √C_x\,M^α + C_D√A(2√C_x)^{1-α}/(1-α)`. -/
def TnCT (M A α κ : ℝ) : ℝ :=
  Real.sqrt (TnCx M A α κ) * M ^ α + CD * Real.sqrt A * (2 * Real.sqrt (TnCx M A α κ)) ^ (1 - α) / (1 - α)

/-- `K_A(√(C_xσ²)) ≤ C_Tσ^{1-α}` for `0 < σ ≤ M`. -/
theorem Kgauss_le_CT {M A α Cx σ2 : ℝ} (hM : 0 ≤ M) (hCx : 0 ≤ Cx) (hα0 : 0 ≤ α) (hα : α < 1)
    (hσ : 0 < σ2) (hσM : σ2 ≤ M ^ 2) :
    Kgauss (Real.sqrt (Cx * σ2)) A α ≤
      (Real.sqrt Cx * M ^ α + CD * Real.sqrt A * (2 * Real.sqrt Cx) ^ (1 - α) / (1 - α)) *
        Real.sqrt σ2 ^ (1 - α) := by
  set s := Real.sqrt σ2 with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hσ
  have hsM : s ≤ M := by rw [hs, ← Real.sqrt_sq hM]; exact Real.sqrt_le_sqrt hσM
  have h1α : 0 < 1 - α := by linarith
  have hCD : 0 ≤ CD := by unfold CD; positivity
  have hsplit : s = s ^ α * s ^ (1 - α) := by
    rw [← Real.rpow_add hs0, show α + (1 - α) = 1 by ring, Real.rpow_one]
  have hsα : s ^ α ≤ M ^ α := Real.rpow_le_rpow hs0.le hsM hα0
  unfold Kgauss
  rw [Real.sqrt_mul hCx, ← hs, show 2 * (Real.sqrt Cx * s) = 2 * Real.sqrt Cx * s by ring,
    Real.mul_rpow (by positivity) hs0.le]
  have hfirst : Real.sqrt Cx * s ≤ Real.sqrt Cx * M ^ α * s ^ (1 - α) := by
    rw [mul_assoc]; conv_lhs => rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsα (Real.rpow_nonneg hs0.le _)) (Real.sqrt_nonneg _)
  have e : CD * Real.sqrt A * ((2 * Real.sqrt Cx) ^ (1 - α) * s ^ (1 - α)) / (1 - α) =
      CD * Real.sqrt A * (2 * Real.sqrt Cx) ^ (1 - α) / (1 - α) * s ^ (1 - α) := by ring
  rw [e]
  nlinarith [hfirst]

-- ---- \ref{lem:bellman-chevet} (T_n rate) ----
--> \frac{\E\sup_{h \in \mathcal{H}}|T_n(h)|}{\eta_\Gamma}
--> \lesssim \frac{t_{\eta_\Gamma}^{1-\alpha}}{\sqrt{n}\,\eta_\Gamma},
--> … whenever $n t_{\eta_\Gamma}^{2+2\alpha}$ stays bounded away from zero …
/-- **The printed `T_n` rate**: under `nσ^{2+2α} ≥ κ`,
`\E\sup_k|n^{-1}∑_i(H_k(z_i) - P_iH_k)| ≤ 2c_γ^{-1}C_Tσ^{1-α}/√n`. -/
theorem Tn_rate {n : ℕ} {Z : Type*} [MeasurableSpace Z] (P : Fin n → Measure Z)
    [∀ i, IsProbabilityMeasure (P i)] (Hf : ℕ → Z → ℝ) (hHf : ∀ k, Measurable (Hf k)) {M : ℝ}
    (hM : 0 < M) (hHb : ∀ k z, |Hf k z| ≤ M) {A α : ℝ} (hA : 0 ≤ A) (hα0 : 0 ≤ α) (hα : α < 1)
    (hent : ∀ (z : Fin n → Z) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∀ ε > 0, metricEntropy ε (wImageN Hf z p) ≤ A * ε ^ (-(2 * α)))
    {σ2 κ : ℝ} (hσ0 : 0 ≤ σ2) (hσM : σ2 ≤ M ^ 2)
    (hσ : ∀ k, (∑ i, ∫ x, Hf k x ^ 2 ∂P i) / n ≤ σ2) (hn : 0 < n) (hκ : 0 < κ)
    (hnσ : κ ≤ n * σ2 ^ (1 + α)) :
    ∫ z, (⨆ k, |∑ i, (Hf k (z i) - ∫ x, Hf k x ∂P i)|) / n ∂(Measure.pi P) ≤
      2 * cAbs⁻¹ * TnCT M A α κ * Real.sqrt σ2 ^ (1 - α) / Real.sqrt n := by
  have hfix := Tn_rate_fixed P Hf hHf hM hHb hA hα0 hα hent hσ0 hσ hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcA : 0 < cAbs⁻¹ := inv_pos.mpr cAbs_pos
  have hCD : 0 ≤ CD := by unfold CD; positivity
  have hb0 : 0 ≤ TnB0 M A α := by
    unfold TnB0
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCD)
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg (by positivity) _)) (by linarith)
  have hσpos : 0 < σ2 := by
    rcases hσ0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith), mul_zero] at hnσ; linarith
    · exact h
  have hCx0 : 0 ≤ TnCx M A α κ := by
    unfold TnCx
    have : 0 ≤ (3 * TnB0 M A α) ^ (2 / (1 + α)) := Real.rpow_nonneg (by positivity) _
    have : 0 ≤ κ ^ (-(1 / (1 + α))) := Real.rpow_nonneg hκ.le _
    positivity
  have hle := fixed_point_le_Cx (a₀ := TnA0 M) hb0 hα0 hκ hσ0 hn hnσ
  rw [← TnA_eq, ← TnB_eq] at hle
  have hK : Kgauss (Real.sqrt (3 * σ2 + 9 * TnA M n ^ 2 + (3 * TnB M A α n) ^ (2 / (1 + α)))) A α ≤
      TnCT M A α κ * Real.sqrt σ2 ^ (1 - α) :=
    (Kgauss_mono (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hle) hα).trans
      (Kgauss_le_CT hM.le hCx0 hα0 hα hσpos hσM)
  rw [integral_div]
  calc (∫ z, ⨆ k, |∑ i, (Hf k (z i) - ∫ x, Hf k x ∂P i)| ∂(Measure.pi P)) / n
      ≤ (2 * cAbs⁻¹ * Real.sqrt n * (TnCT M A α κ * Real.sqrt σ2 ^ (1 - α))) / n :=
        div_le_div_of_nonneg_right (hfix.trans (mul_le_mul_of_nonneg_left hK (by positivity)))
          hn0.le
    _ = 2 * cAbs⁻¹ * TnCT M A α κ * Real.sqrt σ2 ^ (1 - α) / Real.sqrt n := by
        obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt n := ⟨_, rfl⟩
        have hr0 : 0 < r := hr ▸ hsn
        have hnr : (n : ℝ) = r ^ 2 := by rw [hr, Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [← hr, hnr]
        field_simp

end SurvivalDynamics.Chevet

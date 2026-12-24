import ChevetRadius
import ChevetSquare

/-!
# The `T_n` rate with radius concentration (M1d, step 8 of `\ref{lem:bellman-chevet}`)

Setting: independent records `z_i ∼ P_i`, a countable class `\{H_k\}` with `|H_k| ≤ M`, uniform
empirical covering `\log N(ε, \{H_k\}, L_2(P')) ≤ Aε^{-2α}` with `0 ≤ α < 1`, and population radius
`n^{-1}∑_iP_iH_k² ≤ σ²` for every `k`. Write `x = \E\hatσ²` and `A₂ = A(2M)^{2α}`.

* `Tn_radius_bound`: `x ≤ σ² + 2c_γ^{-1}K_{A₂}(M√x)/√n`. This is the self-bounding step. It applies
  `Tn_expect` to `\{H_k²\}` (whose covering bound is `hent_sq`), then `\hatσ_{H²} ≤ M\hatσ`, then
  Jensen (`integral_Kgauss_le`).
* `Tn_rate_fixed`:
  `\E\sup_k|∑_i(H_k(z_i) - P_iH_k)| ≤ 2c_γ^{-1}√n\,K_A\big((3σ² + 9a² + (3b)^{2/(1+α)})^{1/2}\big)`,
  with `a = 2c_γ^{-1}M/√n` and `b = 2c_γ^{-1}C_D√A₂(2M)^{1-α}/((1-α)√n)`. It solves the fixed point
  (`fixed_point_bound`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter

noncomputable section

namespace SurvivalDynamics.Chevet
open BanachChevet

variable {n : ℕ} {Z : Type*} [MeasurableSpace Z]

theorem measurable_Kgauss_comp {Ω : Type*} [MeasurableSpace Ω] {ρ : Ω → ℝ} (hρ : Measurable ρ)
    (A α : ℝ) : Measurable fun z => Kgauss (ρ z) A α := by
  unfold Kgauss
  exact hρ.add ((measurable_const.mul ((measurable_const.mul hρ).pow_const _)).div_const _)

theorem measurable_sigHat (Hf : ℕ → Z → ℝ) (hHf : ∀ k, Measurable (Hf k)) :
    Measurable (sigHat (n := n) Hf) := by
  unfold sigHat
  exact (Measurable.iSup fun k => (Finset.measurable_sum _ fun i _ =>
    ((hHf k).comp (measurable_pi_apply i)).pow_const 2).div_const _).sqrt

omit [MeasurableSpace Z] in
theorem sigHat_le (Hf : ℕ → Z → ℝ) {M : ℝ} (hM : 0 ≤ M) (hHb : ∀ k z, |Hf k z| ≤ M)
    (z : Fin n → Z) : sigHat Hf z ≤ M := by
  unfold sigHat
  calc Real.sqrt (⨆ k, (∑ i, Hf k (z i) ^ 2) / n) ≤ Real.sqrt (M ^ 2) :=
        Real.sqrt_le_sqrt (ciSup_le fun k => sum_sq_div_le Hf hHb z k)
    _ = M := Real.sqrt_sq hM

omit [MeasurableSpace Z] in
theorem sigHat_sq_class (Hf : ℕ → Z → ℝ) {M : ℝ} (hM : 0 ≤ M) (hHb : ∀ k z, |Hf k z| ≤ M)
    (z : Fin n → Z) : sigHat (fun k x => Hf k x ^ 2) z ≤ M * sigHat Hf z := by
  have hbdd : BddAbove (Set.range fun k => (∑ i, Hf k (z i) ^ 2) / n) :=
    ⟨M ^ 2, by rintro _ ⟨k, rfl⟩; exact sum_sq_div_le Hf hHb z k⟩
  have key : (⨆ k, (∑ i, (Hf k (z i) ^ 2) ^ 2) / n) ≤ M ^ 2 * ⨆ k, (∑ i, Hf k (z i) ^ 2) / n := by
    refine ciSup_le fun k => ?_
    calc (∑ i, (Hf k (z i) ^ 2) ^ 2) / n ≤ (M ^ 2 * ∑ i, Hf k (z i) ^ 2) / n := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have : Hf k (z i) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb k _) 2
          nlinarith [sq_nonneg (Hf k (z i))]
      _ = M ^ 2 * ((∑ i, Hf k (z i) ^ 2) / n) := by ring
      _ ≤ M ^ 2 * ⨆ k, (∑ i, Hf k (z i) ^ 2) / n :=
          mul_le_mul_of_nonneg_left (le_ciSup hbdd k) (sq_nonneg M)
  unfold sigHat
  calc Real.sqrt (⨆ k, (∑ i, (Hf k (z i) ^ 2) ^ 2) / n)
      ≤ Real.sqrt (M ^ 2 * ⨆ k, (∑ i, Hf k (z i) ^ 2) / n) := Real.sqrt_le_sqrt key
    _ = M * Real.sqrt (⨆ k, (∑ i, Hf k (z i) ^ 2) / n) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

theorem abs_centered_sq_le (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    (Hf : ℕ → Z → ℝ) {M : ℝ} (hHb : ∀ k z, |Hf k z| ≤ M) (z : Fin n → Z) (k : ℕ) :
    |∑ i, (Hf k (z i) ^ 2 - ∫ x, Hf k x ^ 2 ∂P i)| ≤ n * (2 * M ^ 2) := by
  have hsq : ∀ x, Hf k x ^ 2 ≤ M ^ 2 := fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb k x) 2
  calc |∑ i, (Hf k (z i) ^ 2 - ∫ x, Hf k x ^ 2 ∂P i)|
      ≤ ∑ i, |Hf k (z i) ^ 2 - ∫ x, Hf k x ^ 2 ∂P i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, 2 * M ^ 2 := Finset.sum_le_sum fun i _ => by
        have hm : |∫ x, Hf k x ^ 2 ∂P i| ≤ M ^ 2 := by
          have := norm_integral_le_of_norm_le_const (μ := P i) (f := fun x => Hf k x ^ 2)
            (C := M ^ 2) (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq x)
          simpa using this
        have h1 := abs_sub (Hf k (z i) ^ 2) (∫ x, Hf k x ^ 2 ∂P i)
        have h2 : |Hf k (z i) ^ 2| ≤ M ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _
        linarith
    _ = n * (2 * M ^ 2) := by simp

/-- **Self-bounding radius**: `\E\hatσ² ≤ σ² + 2c_γ^{-1}K_{A₂}(M(\E\hatσ²)^{1/2})/√n`. -/
theorem Tn_radius_bound (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    (Hf : ℕ → Z → ℝ) (hHf : ∀ k, Measurable (Hf k)) {M : ℝ} (hM : 0 < M)
    (hHb : ∀ k z, |Hf k z| ≤ M) {A α : ℝ} (hA : 0 ≤ A) (hα0 : 0 ≤ α) (hα : α < 1)
    (hent : ∀ (z : Fin n → Z) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∀ ε > 0, metricEntropy ε (wImageN Hf z p) ≤ A * ε ^ (-(2 * α)))
    {σ2 : ℝ} (hσ : ∀ k, (∑ i, ∫ x, Hf k x ^ 2 ∂P i) / n ≤ σ2) (hn : 0 < n) :
    ∫ z, sigHat Hf z ^ 2 ∂(Measure.pi P) ≤
      σ2 + 2 * cAbs⁻¹ * Kgauss (M * Real.sqrt (∫ z, sigHat Hf z ^ 2 ∂(Measure.pi P)))
        (A * (2 * M) ^ (2 * α)) α / Real.sqrt n := by
  set πP := Measure.pi P
  set x := ∫ z, sigHat Hf z ^ 2 ∂πP with hx_def
  set A2 := A * (2 * M) ^ (2 * α) with hA2_def
  set Hf2 : ℕ → Z → ℝ := fun k z => Hf k z ^ 2 with hHf2_def
  have hA2 : 0 ≤ A2 := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hHf2 : ∀ k, Measurable (Hf2 k) := fun k => (hHf k).pow_const 2
  have hHb2 : ∀ k z, |Hf2 k z| ≤ M ^ 2 := fun k z => by
    simp only [Hf2]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb k z) 2
  have hM2 : 0 < M ^ 2 := by positivity
  have hT := Tn_expect P Hf2 hHf2 hM2 hHb2 hA2 hα (hent_sq Hf hM hHb hent)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  -- measurability and bounds
  have hsm := measurable_sigHat (n := n) Hf hHf
  have hs0 : ∀ z : Fin n → Z, 0 ≤ sigHat Hf z := fun z => Real.sqrt_nonneg _
  have hsM : ∀ z : Fin n → Z, sigHat Hf z ≤ M := sigHat_le Hf hM.le hHb
  have hs2M : ∀ z : Fin n → Z, sigHat Hf2 z ≤ M ^ 2 := sigHat_le Hf2 hM2.le hHb2
  have hKi : ∀ {ρ : (Fin n → Z) → ℝ}, Measurable ρ → (∀ z, 0 ≤ ρ z) → ∀ {R : ℝ}, (∀ z, ρ z ≤ R) →
      Integrable (fun z => Kgauss (ρ z) A2 α * Real.sqrt n) πP := by
    intro ρ hρm hρ0 R hρR
    refine Integrable.of_bound ((measurable_Kgauss_comp hρm A2 α).mul_const _).aestronglyMeasurable
      (Kgauss R A2 α * Real.sqrt n) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Kgauss_nonneg (hρ0 z) hα) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right (Kgauss_mono (hρ0 z) (hρR z) hα) (Real.sqrt_nonneg _)
  have hMs : ∀ z : Fin n → Z, Real.sqrt (M ^ 2 * sigHat Hf z ^ 2) = M * sigHat Hf z := fun z => by
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le, Real.sqrt_sq (hs0 z)]
  -- (1) the squared class, then `\hatσ_{H²} ≤ M\hatσ`, then Jensen
  have hE2 : ∫ z, Kgauss (sigHat Hf2 z) A2 α * Real.sqrt n ∂πP ≤
      Kgauss (M * Real.sqrt x) A2 α * Real.sqrt n := by
    calc ∫ z, Kgauss (sigHat Hf2 z) A2 α * Real.sqrt n ∂πP
        ≤ ∫ z, Kgauss (Real.sqrt (M ^ 2 * sigHat Hf z ^ 2)) A2 α * Real.sqrt n ∂πP := by
          refine integral_mono (hKi (measurable_sigHat Hf2 hHf2) (fun z => Real.sqrt_nonneg _)
            hs2M) (hKi (measurable_const.mul (hsm.pow_const 2)).sqrt (fun z => Real.sqrt_nonneg _)
            (R := M * M) fun z => ?_) fun z => ?_
          · rw [hMs]; exact mul_le_mul_of_nonneg_left (hsM z) hM.le
          · refine mul_le_mul_of_nonneg_right (Kgauss_mono (Real.sqrt_nonneg _) ?_ hα)
              (Real.sqrt_nonneg _)
            rw [hMs]; exact sigHat_sq_class Hf hM.le hHb z
      _ = (∫ z, Kgauss (Real.sqrt (M ^ 2 * sigHat Hf z ^ 2)) A2 α ∂πP) * Real.sqrt n :=
          integral_mul_const _ _
      _ ≤ Kgauss (Real.sqrt (∫ z, M ^ 2 * sigHat Hf z ^ 2 ∂πP)) A2 α * Real.sqrt n := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact integral_Kgauss_le (measurable_const.mul (hsm.pow_const 2))
            (fun z => mul_nonneg (sq_nonneg M) (sq_nonneg _)) (C := M ^ 2 * M ^ 2)
            (fun z => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hs0 z) (hsM z) 2) (sq_nonneg M)) hα0 hα
      _ = Kgauss (M * Real.sqrt x) A2 α * Real.sqrt n := by
          rw [integral_const_mul, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
  -- (2) `\hatσ² ≤ σ² + T₂/n`, integrated
  set T2 : (Fin n → Z) → ℝ := fun z => ⨆ k, |∑ i, (Hf k (z i) ^ 2 - ∫ y, Hf k y ^ 2 ∂P i)|
    with hT2_def
  have hT2b : ∀ z : Fin n → Z, BddAbove (Set.range fun k =>
      |∑ i, (Hf k (z i) ^ 2 - ∫ y, Hf k y ^ 2 ∂P i)|) := fun z =>
    ⟨n * (2 * M ^ 2), by rintro _ ⟨k, rfl⟩; exact abs_centered_sq_le P Hf hHb z k⟩
  have hT2m : Measurable T2 := Measurable.iSup fun k =>
    continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ =>
      ((hHf2 k).comp (measurable_pi_apply i)).sub measurable_const)
  have hT20 : ∀ z, 0 ≤ T2 z := fun z => (abs_nonneg _).trans (le_ciSup (hT2b z) 0)
  have hT2le : ∀ z, T2 z ≤ n * (2 * M ^ 2) := fun z =>
    ciSup_le fun k => abs_centered_sq_le P Hf hHb z k
  have hT2i : Integrable T2 πP := Integrable.of_bound hT2m.aestronglyMeasurable _
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hT20 z)]; exact hT2le z)
  have hs2i : Integrable (fun z => sigHat Hf z ^ 2) πP :=
    Integrable.of_bound (hsm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hs0 z) (hsM z) 2)
  have hx1 : x ≤ σ2 + (∫ z, T2 z ∂πP) / n := by
    calc x = ∫ z, sigHat Hf z ^ 2 ∂πP := rfl
      _ ≤ ∫ z, (σ2 + T2 z / n) ∂πP :=
          integral_mono hs2i ((integrable_const _).add (hT2i.div_const _))
            fun z => sigHat_sq_le P Hf hHb hσ z
      _ = σ2 + (∫ z, T2 z ∂πP) / n := by
          rw [integral_add (integrable_const _) (hT2i.div_const _), integral_div, integral_const]
          simp
  have hT' : ∫ z, T2 z ∂πP ≤ 2 * cAbs⁻¹ * (Kgauss (M * Real.sqrt x) A2 α * Real.sqrt n) :=
    hT.trans (mul_le_mul_of_nonneg_left hE2 (by have := cAbs_pos; positivity))
  calc x ≤ σ2 + (∫ z, T2 z ∂πP) / n := hx1
    _ ≤ σ2 + 2 * cAbs⁻¹ * (Kgauss (M * Real.sqrt x) A2 α * Real.sqrt n) / n := by
        gcongr
    _ = σ2 + 2 * cAbs⁻¹ * Kgauss (M * Real.sqrt x) A2 α / Real.sqrt n := by
        obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt n := ⟨_, rfl⟩
        have hr0 : 0 < r := hr ▸ hsn
        have hnr : (n : ℝ) = r ^ 2 := by rw [hr, Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [← hr, hnr]
        field_simp

/-- `a = 2c_γ^{-1}M/√n`. -/
def TnA (M : ℝ) (n : ℕ) : ℝ := 2 * cAbs⁻¹ * M / Real.sqrt n

/-- `b = 2c_γ^{-1}C_D√A₂(2M)^{1-α}/((1-α)√n)` with `A₂ = A(2M)^{2α}`. -/
def TnB (M A α : ℝ) (n : ℕ) : ℝ :=
  2 * cAbs⁻¹ * CD * Real.sqrt (A * (2 * M) ^ (2 * α)) * (2 * M) ^ (1 - α) / ((1 - α) * Real.sqrt n)

-- ---- \ref{lem:bellman-chevet} (proof, T_n) ----
--> so symmetrization, empirical $L_2$ radius concentration under $n t_{\eta_\Gamma}^{2+2\alpha} \gtrsim 1$, and Dudley's entropy integral \citep[Theorem~2.3.7]{gine2016mathematical} give $\E\sup_{h \in \mathcal{H}}|T_n(h)|/\eta_\Gamma \lesssim t_{\eta_\Gamma}^{1-\alpha}/(\sqrt{n}\,\eta_\Gamma)$.
/-- **`T_n` with radius concentration**:
`\E\sup_k|∑_i(H_k(z_i) - P_iH_k)| ≤ 2c_γ^{-1}√n\,K_A\big((3σ² + 9a² + (3b)^{2/(1+α)})^{1/2}\big)`. -/
theorem Tn_rate_fixed (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)]
    (Hf : ℕ → Z → ℝ) (hHf : ∀ k, Measurable (Hf k)) {M : ℝ} (hM : 0 < M)
    (hHb : ∀ k z, |Hf k z| ≤ M) {A α : ℝ} (hA : 0 ≤ A) (hα0 : 0 ≤ α) (hα : α < 1)
    (hent : ∀ (z : Fin n → Z) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∀ ε > 0, metricEntropy ε (wImageN Hf z p) ≤ A * ε ^ (-(2 * α)))
    {σ2 : ℝ} (hσ0 : 0 ≤ σ2) (hσ : ∀ k, (∑ i, ∫ x, Hf k x ^ 2 ∂P i) / n ≤ σ2) (hn : 0 < n) :
    ∫ z, ⨆ k, |∑ i, (Hf k (z i) - ∫ x, Hf k x ∂P i)| ∂(Measure.pi P) ≤
      2 * cAbs⁻¹ * Real.sqrt n * Kgauss (Real.sqrt (3 * σ2 + 9 * TnA M n ^ 2 +
        (3 * TnB M A α n) ^ (2 / (1 + α)))) A α := by
  set πP := Measure.pi P
  set x := ∫ z, sigHat Hf z ^ 2 ∂πP with hx_def
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hcA : 0 < cAbs⁻¹ := inv_pos.mpr cAbs_pos
  have hCD : 0 ≤ CD := by unfold CD; positivity
  have h1α : 0 < 1 - α := by linarith
  have hsm := measurable_sigHat (n := n) Hf hHf
  have hs0 : ∀ z : Fin n → Z, 0 ≤ sigHat Hf z := fun z => Real.sqrt_nonneg _
  have hsM : ∀ z : Fin n → Z, sigHat Hf z ≤ M := sigHat_le Hf hM.le hHb
  have hx0 : 0 ≤ x := integral_nonneg fun z => sq_nonneg _
  -- the self-bounding inequality, in the form `x ≤ σ² + a√x + bx^p`
  have hrad := Tn_radius_bound P Hf hHf hM hHb hA hα0 hα hent hσ hn
  have hpow : (2 * M * Real.sqrt x) ^ (1 - α) = (2 * M) ^ (1 - α) * x ^ ((1 - α) / 2) := by
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx0]
    congr 2; ring
  have hexp : 2 * cAbs⁻¹ * Kgauss (M * Real.sqrt x) (A * (2 * M) ^ (2 * α)) α / Real.sqrt n =
      TnA M n * Real.sqrt x + TnB M A α n * x ^ ((1 - α) / 2) := by
    unfold Kgauss TnA TnB
    rw [show 2 * (M * Real.sqrt x) = 2 * M * Real.sqrt x by ring, hpow]
    field_simp
  rw [hexp] at hrad
  have ha : 0 ≤ TnA M n := by unfold TnA; positivity
  have hb : 0 ≤ TnB M A α n := by
    unfold TnB
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCD)
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg (by positivity) _)) (by positivity)
  have hfp := fixed_point_bound hx0 hσ0 ha hb (p := (1 - α) / 2) (by linarith)
    (le_of_le_of_eq hrad (by ring))
  have hexp2 : 1 / (1 - (1 - α) / 2) = 2 / (1 + α) := by
    rw [show 1 - (1 - α) / 2 = (1 + α) / 2 by ring, one_div_div]
  rw [hexp2] at hfp
  -- `T_n` given the empirical radius, then Jensen
  have hT := Tn_expect P Hf hHf hM hHb hA hα hent
  have hKsq : ∀ z : Fin n → Z, Kgauss (sigHat Hf z) A α = Kgauss (Real.sqrt (sigHat Hf z ^ 2)) A α :=
    fun z => by rw [Real.sqrt_sq (hs0 z)]
  have hJ : ∫ z, Kgauss (sigHat Hf z) A α ∂πP ≤ Kgauss (Real.sqrt x) A α := by
    rw [integral_congr_ae (Eventually.of_forall hKsq)]
    exact integral_Kgauss_le (hsm.pow_const 2) (fun z => sq_nonneg _) (C := M ^ 2)
      (fun z => pow_le_pow_left₀ (hs0 z) (hsM z) 2) hα0 hα
  calc ∫ z, ⨆ k, |∑ i, (Hf k (z i) - ∫ x, Hf k x ∂P i)| ∂πP
      ≤ 2 * cAbs⁻¹ * ∫ z, Kgauss (sigHat Hf z) A α * Real.sqrt n ∂πP := hT
    _ = 2 * cAbs⁻¹ * Real.sqrt n * ∫ z, Kgauss (sigHat Hf z) A α ∂πP := by
        rw [integral_mul_const]; ring
    _ ≤ 2 * cAbs⁻¹ * Real.sqrt n * Kgauss (Real.sqrt x) A α :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Kgauss_mono (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hfp) hα) (by positivity)

end SurvivalDynamics.Chevet

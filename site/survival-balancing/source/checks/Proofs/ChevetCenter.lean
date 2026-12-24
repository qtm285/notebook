import Mathlib

/-!
# Centered variables dominated by a sub-Gaussian (M1d, step 5 of `\ref{lem:bellman-chevet}`)

If `\E Z = 0` and `|Z| ≤ |R| + c` with `\E e^{tR} ≤ e^{t²σ²/2}` for all `t`, then
`\E e^{λZ} ≤ \exp(3076λ²(σ² + c²))` for all `λ`. The constant is crude but explicit.

This is the step the print leaves implicit in "Borell–TIS concentration makes the scalar
increments `|‖G(h)‖ - ‖G(h')‖| ≤ ‖G(h) - G(h')‖` sub-Gaussian". Dudley needs the increments of
the centered process `Y_h = ‖G(h)‖ - \E‖G(h)‖` to be sub-Gaussian in MGF form. Here `Z = Y_h - Y_{h'}`,
`R = ‖W‖ - \E‖W‖` with `W = G(h) - G(h')`, and `c = 2\E‖W‖`.
-/

open MeasureTheory Real

noncomputable section

namespace SurvivalDynamics.Chevet

/-- `e^x ≤ 1 + x + x²e^{|x|}` for every real `x`. -/
theorem exp_le_quad (x : ℝ) : exp x ≤ 1 + x + x ^ 2 * exp |x| := by
  have h1 : 1 ≤ exp |x| := one_le_exp (abs_nonneg x)
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  by_cases hx : |x| ≤ 1
  · have h := abs_exp_sub_one_sub_id_le hx
    have : exp x ≤ 1 + x + x ^ 2 := by linarith [le_abs_self (exp x - 1 - x)]
    nlinarith
  · push Not at hx
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx h1 ⊢
      have : 1 ≤ x ^ 2 := by nlinarith
      nlinarith [exp_pos x]
    · rw [abs_of_neg h0] at hx
      have hle : exp x ≤ 1 := exp_le_one_iff.mpr h0.le
      have : 0 ≤ x ^ 2 + x := by nlinarith
      nlinarith

/-- `1 + ye^y ≤ e^{2y}` for `y ≥ 0`. -/
theorem one_add_mul_exp_le (y : ℝ) (hy : 0 ≤ y) : 1 + y * exp y ≤ exp (2 * y) := by
  have h1 := add_one_le_exp y
  have h2 : 1 ≤ exp y := one_le_exp hy
  rw [show 2 * y = y + y by ring, exp_add]
  nlinarith [exp_pos y]

/-- `x⁴ ≤ 24(e^x + e^{-x})`. -/
theorem pow_four_le_exp (x : ℝ) : x ^ 4 ≤ 24 * (exp x + exp (-x)) := by
  have h := pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) 4
  have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, div_le_iff₀ (by norm_num)] at h
  have habs : exp |x| ≤ exp x + exp (-x) := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0]; linarith [exp_pos (-x)]
    · rw [abs_of_neg h0]; linarith [exp_pos x]
  calc x ^ 4 = |x| ^ 4 := (Even.pow_abs (by decide) x).symm
    _ ≤ exp |x| * 24 := h
    _ ≤ 24 * (exp x + exp (-x)) := by linarith

theorem exp_half_le_two : exp (1 / 2) ≤ 2 := by
  have h : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
  have h1 := exp_one_lt_d9
  nlinarith [exp_pos (1 / 2)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- ---- \ref{lem:bellman-chevet} (proof, centered increments) ----
--> … Borell--TIS concentration … makes the scalar increments $|\,\|G(h)\|_\Gamma - \|G(h')\|_\Gamma\,| \le \|G(h) - G(h')\|_\Gamma$ sub-Gaussian …
/-- **A centered variable dominated by a sub-Gaussian is sub-Gaussian.** If `\E Z = 0`,
`|Z| ≤ |R| + c` and `\E e^{tR} ≤ e^{t²σ²/2}` for all `t`, then `\E e^{λZ} ≤ e^{3076λ²(σ²+c²)}`. -/
theorem centered_dominated_subgaussian {Z R : Ω → ℝ} (hZm : Measurable Z) (hRm : Measurable R)
    {σ c : ℝ} (hσ : 0 < σ) (_hc : 0 ≤ c) (hZ0 : ∫ ω, Z ω ∂μ = 0)
    (hdom : ∀ ω, |Z ω| ≤ |R ω| + c)
    (hRi : ∀ t : ℝ, Integrable (fun ω => exp (t * R ω)) μ)
    (hRmgf : ∀ t : ℝ, ∫ ω, exp (t * R ω) ∂μ ≤ exp (t ^ 2 * σ ^ 2 / 2)) (lam : ℝ) :
    ∫ ω, exp (lam * Z ω) ∂μ ≤ exp (3076 * lam ^ 2 * (σ ^ 2 + c ^ 2)) := by
  set S := σ ^ 2 + c ^ 2 with hS
  have hSpos : 0 < S := by positivity
  set a := |lam|
  have ha : 0 ≤ a := abs_nonneg lam
  -- integrability of `e^{t|R|}`
  have hexpabs : ∀ t, 0 ≤ t → Integrable (fun ω => exp (t * |R ω|)) μ := fun t ht => by
    refine ((hRi t).add (hRi (-t))).mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    rcases le_or_gt 0 (R ω) with h0 | h0
    · rw [abs_of_nonneg h0]; simp only [Pi.add_apply]; linarith [exp_pos (-t * R ω)]
    · rw [abs_of_neg h0]; simp only [Pi.add_apply]
      rw [show t * -R ω = -t * R ω by ring]; linarith [exp_pos (t * R ω)]
  have hmgfabs : ∀ t, 0 ≤ t → ∫ ω, exp (t * |R ω|) ∂μ ≤ 2 * exp (t ^ 2 * σ ^ 2 / 2) := fun t ht => by
    calc ∫ ω, exp (t * |R ω|) ∂μ ≤ ∫ ω, (exp (t * R ω) + exp (-t * R ω)) ∂μ := by
          refine integral_mono (hexpabs t ht) ((hRi t).add (hRi (-t))) fun ω => ?_
          rcases le_or_gt 0 (R ω) with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [exp_pos (-t * R ω)]
          · rw [abs_of_neg h0, show t * -R ω = -t * R ω by ring]; linarith [exp_pos (t * R ω)]
      _ = ∫ ω, exp (t * R ω) ∂μ + ∫ ω, exp (-t * R ω) ∂μ := integral_add (hRi t) (hRi (-t))
      _ ≤ exp (t ^ 2 * σ ^ 2 / 2) + exp ((-t) ^ 2 * σ ^ 2 / 2) := add_le_add (hRmgf t) (hRmgf (-t))
      _ = 2 * exp (t ^ 2 * σ ^ 2 / 2) := by rw [neg_sq]; ring
  -- the fourth moment: `\E(|R|+c)⁴ ≤ 768S²`
  have hR4i : Integrable (fun ω => (|R ω| + c) ^ 4) μ := by
    refine (((hRi σ⁻¹).add (hRi (-σ⁻¹))).const_mul (8 * 24 * σ ^ 4) |>.add
      (integrable_const (8 * c ^ 4))).mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    have h4 := pow_four_le_exp (R ω / σ)
    have hR4 : R ω ^ 4 ≤ σ ^ 4 * (24 * (exp (σ⁻¹ * R ω) + exp (-σ⁻¹ * R ω))) := by
      have : R ω ^ 4 = σ ^ 4 * (R ω / σ) ^ 4 := by field_simp
      rw [this]
      have e1 : σ⁻¹ * R ω = R ω / σ := by ring
      have e2 : -σ⁻¹ * R ω = -(R ω / σ) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have hsum : (|R ω| + c) ^ 4 ≤ 8 * (R ω ^ 4 + c ^ 4) := by
      have : |R ω| ^ 4 = R ω ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      nlinarith [sq_nonneg (|R ω| - c), sq_nonneg (|R ω| + c), abs_nonneg (R ω), sq_nonneg (|R ω| ^ 2 - c ^ 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith
  have hR4 : ∫ ω, (|R ω| + c) ^ 4 ∂μ ≤ 1536 * S ^ 2 := by
    have hpt : ∀ ω, (|R ω| + c) ^ 4 ≤ 8 * 48 * σ ^ 4 * (exp (σ⁻¹ * |R ω|)) + 8 * c ^ 4 := fun ω => by
      have h4 := pow_four_le_exp (|R ω| / σ)
      have habs : exp (-(|R ω| / σ)) ≤ exp (|R ω| / σ) :=
        exp_le_exp.mpr (by have h0 : 0 ≤ |R ω| / σ := div_nonneg (abs_nonneg _) hσ.le; linarith)
      have hR4 : |R ω| ^ 4 ≤ σ ^ 4 * (48 * exp (σ⁻¹ * |R ω|)) := by
        have : |R ω| ^ 4 = σ ^ 4 * (|R ω| / σ) ^ 4 := by field_simp
        rw [this, show σ⁻¹ * |R ω| = |R ω| / σ by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hp1 : (|R ω| + c) ^ 2 ≤ 2 * (|R ω| ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (|R ω| - c)]
      have hp2 : (|R ω| ^ 2 + c ^ 2) ^ 2 ≤ 2 * (|R ω| ^ 4 + c ^ 4) := by
        nlinarith [sq_nonneg (|R ω| ^ 2 - c ^ 2)]
      have hp3 : (|R ω| + c) ^ 4 ≤ (2 * (|R ω| ^ 2 + c ^ 2)) ^ 2 := by
        rw [show (|R ω| + c) ^ 4 = ((|R ω| + c) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) hp1 2
      nlinarith
    calc ∫ ω, (|R ω| + c) ^ 4 ∂μ ≤ ∫ ω, (8 * 48 * σ ^ 4 * (exp (σ⁻¹ * |R ω|)) + 8 * c ^ 4) ∂μ :=
          integral_mono hR4i (((hexpabs σ⁻¹ (by positivity)).const_mul _).add (integrable_const _)) hpt
      _ = 8 * 48 * σ ^ 4 * ∫ ω, exp (σ⁻¹ * |R ω|) ∂μ + 8 * c ^ 4 := by
          rw [integral_add ((hexpabs σ⁻¹ (by positivity)).const_mul _) (integrable_const _),
            integral_const_mul]; simp
      _ ≤ 8 * 48 * σ ^ 4 * (2 * 2) + 8 * c ^ 4 := by
          have h := hmgfabs σ⁻¹ (by positivity)
          have e : σ⁻¹ ^ 2 * σ ^ 2 / 2 = 1 / 2 := by field_simp
          rw [e] at h
          have := exp_half_le_two
          gcongr
          linarith
      _ ≤ 1536 * S ^ 2 := by rw [hS]; nlinarith [sq_nonneg σ, sq_nonneg c, sq_nonneg (σ ^ 2), sq_nonneg (c ^ 2)]
  -- `T = \E[Z²e^{a|Z|}] ≤ 770 S e^{2λ²S}`
  have hTpt : ∀ ω, Z ω ^ 2 * exp (a * |Z ω|) ≤
      exp (a * c) * ((|R ω| + c) ^ 4 / S + S * exp (2 * a * |R ω|)) / 2 := fun ω => by
    have hd := hdom ω
    have h1 : Z ω ^ 2 ≤ (|R ω| + c) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have h2 : exp (a * |Z ω|) ≤ exp (a * c) * exp (a * |R ω|) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith)
    have hamgm : (|R ω| + c) ^ 2 * exp (a * |R ω|) ≤
        ((|R ω| + c) ^ 4 / S + S * exp (2 * a * |R ω|)) / 2 := by
      have e : exp (2 * a * |R ω|) = exp (a * |R ω|) ^ 2 := by rw [← exp_nat_mul]; ring_nf
      rw [e]
      have key : 0 ≤ ((|R ω| + c) ^ 2 - S * exp (a * |R ω|)) ^ 2 / S := by positivity
      have : ((|R ω| + c) ^ 2 - S * exp (a * |R ω|)) ^ 2 / S =
          (|R ω| + c) ^ 4 / S - 2 * ((|R ω| + c) ^ 2 * exp (a * |R ω|)) + S * exp (a * |R ω|) ^ 2 := by
        field_simp; ring
      linarith
    calc Z ω ^ 2 * exp (a * |Z ω|) ≤ (|R ω| + c) ^ 2 * (exp (a * c) * exp (a * |R ω|)) :=
          mul_le_mul h1 h2 (exp_pos _).le (sq_nonneg _)
      _ = exp (a * c) * ((|R ω| + c) ^ 2 * exp (a * |R ω|)) := by ring
      _ ≤ exp (a * c) * (((|R ω| + c) ^ 4 / S + S * exp (2 * a * |R ω|)) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (exp_pos _).le
      _ = _ := by ring
  have hdomi : Integrable (fun ω => exp (a * c) * ((|R ω| + c) ^ 4 / S + S * exp (2 * a * |R ω|)) / 2) μ :=
    (((hR4i.div_const S).add ((hexpabs (2 * a) (by positivity)).const_mul S)).const_mul _).div_const _
  have hTi : Integrable (fun ω => Z ω ^ 2 * exp (a * |Z ω|)) μ :=
    hdomi.mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hTpt ω)
  have hT : ∫ ω, Z ω ^ 2 * exp (a * |Z ω|) ∂μ ≤ 1538 * S * exp (2 * lam ^ 2 * S) := by
    have hm := hmgfabs (2 * a) (by positivity)
    have ha2 : a ^ 2 = lam ^ 2 := sq_abs lam
    calc ∫ ω, Z ω ^ 2 * exp (a * |Z ω|) ∂μ
        ≤ ∫ ω, exp (a * c) * ((|R ω| + c) ^ 4 / S + S * exp (2 * a * |R ω|)) / 2 ∂μ :=
          integral_mono hTi hdomi hTpt
      _ = exp (a * c) * ((∫ ω, (|R ω| + c) ^ 4 ∂μ) / S + S * ∫ ω, exp (2 * a * |R ω|) ∂μ) / 2 := by
          rw [integral_div, integral_const_mul, integral_add (hR4i.div_const S)
            ((hexpabs (2 * a) (by positivity)).const_mul S), integral_div, integral_const_mul]
      _ ≤ exp (a * c) * (1536 * S ^ 2 / S + S * (2 * exp ((2 * a) ^ 2 * σ ^ 2 / 2))) / 2 := by
          gcongr
      _ = exp (a * c) * S * (768 + exp (2 * lam ^ 2 * σ ^ 2)) := by
          rw [show (2 * a) ^ 2 * σ ^ 2 / 2 = 2 * lam ^ 2 * σ ^ 2 by rw [mul_pow, ha2]; ring]
          field_simp; ring
      _ ≤ (2 * exp (lam ^ 2 * c ^ 2 / 2)) * S * (769 * exp (2 * lam ^ 2 * σ ^ 2)) := by
          have hac : exp (a * c) ≤ 2 * exp (lam ^ 2 * c ^ 2 / 2) := by
            have : a * c ≤ 1 / 2 + lam ^ 2 * c ^ 2 / 2 := by
              nlinarith [sq_nonneg (a * c - 1), ha2]
            calc exp (a * c) ≤ exp (1 / 2 + lam ^ 2 * c ^ 2 / 2) := exp_le_exp.mpr this
              _ = exp (1 / 2) * exp (lam ^ 2 * c ^ 2 / 2) := exp_add _ _
              _ ≤ 2 * exp (lam ^ 2 * c ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_right exp_half_le_two (exp_pos _).le
          have h1 : 1 ≤ exp (2 * lam ^ 2 * σ ^ 2) := one_le_exp (by positivity)
          gcongr
          linarith
      _ = 1538 * S * exp (lam ^ 2 * c ^ 2 / 2 + 2 * lam ^ 2 * σ ^ 2) := by rw [exp_add]; ring
      _ ≤ 1538 * S * exp (2 * lam ^ 2 * S) := by
          gcongr; rw [hS]; nlinarith [sq_nonneg lam, sq_nonneg c]
  -- assemble: `\E e^{λZ} ≤ 1 + λ²T ≤ 1 + ye^y ≤ e^{2y}`
  have hZi : Integrable Z μ :=
    ((hexpabs 1 zero_le_one).add (integrable_const c)).mono' hZm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        have := hdom ω
        have : |R ω| ≤ exp (1 * |R ω|) := by rw [one_mul]; linarith [add_one_le_exp (|R ω|)]
        simp only [Pi.add_apply]; linarith)
  have hquad : ∀ ω, exp (lam * Z ω) ≤ 1 + lam * Z ω + lam ^ 2 * (Z ω ^ 2 * exp (a * |Z ω|)) := fun ω => by
    have h := exp_le_quad (lam * Z ω)
    rw [abs_mul] at h
    nlinarith [h]
  have hqi : Integrable (fun ω => 1 + lam * Z ω + lam ^ 2 * (Z ω ^ 2 * exp (a * |Z ω|))) μ :=
    ((integrable_const 1).add (hZi.const_mul lam)).add (hTi.const_mul _)
  have hEi : Integrable (fun ω => exp (lam * Z ω)) μ :=
    hqi.mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact hquad ω)
  have hy : 0 ≤ 1538 * lam ^ 2 * S := by positivity
  calc ∫ ω, exp (lam * Z ω) ∂μ ≤ ∫ ω, (1 + lam * Z ω + lam ^ 2 * (Z ω ^ 2 * exp (a * |Z ω|))) ∂μ :=
        integral_mono hEi hqi hquad
    _ = 1 + lam * ∫ ω, Z ω ∂μ + lam ^ 2 * ∫ ω, Z ω ^ 2 * exp (a * |Z ω|) ∂μ := by
        have i1 : Integrable (fun ω => 1 + lam * Z ω) μ := (integrable_const 1).add (hZi.const_mul lam)
        have i2 : Integrable (fun ω => lam ^ 2 * (Z ω ^ 2 * exp (a * |Z ω|))) μ := hTi.const_mul _
        rw [integral_add i1 i2, integral_add (integrable_const 1) (hZi.const_mul lam), integral_const_mul,
          integral_const_mul]; simp
    _ ≤ 1 + (1538 * lam ^ 2 * S) * exp (1538 * lam ^ 2 * S) := by
        rw [hZ0, mul_zero, add_zero]
        have : exp (2 * lam ^ 2 * S) ≤ exp (1538 * lam ^ 2 * S) :=
          exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
        nlinarith [hT, sq_nonneg lam, exp_pos (2 * lam ^ 2 * S)]
    _ ≤ exp (2 * (1538 * lam ^ 2 * S)) := one_add_mul_exp_le _ hy
    _ = exp (3076 * lam ^ 2 * S) := by ring_nf

end SurvivalDynamics.Chevet

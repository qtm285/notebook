import Decoupling.StrongFactor
import Decoupling.AssemblyC

/-!
# Strong factors give signal typicality `D_a ≲ σ₂`

Paper, `least-squares.tex` at `98c972e`, line 2303 (proof of
`theorem:summary-strong-factors`): "The same strong-factor row-space bound implies
`D_a ≲ σ₂`". Theorem 1 no longer assumes `D_a ≲ σ₂`; this file derives it.

With `R = (ρ/κ_sf)²` and `M = R/{(n + n_e) - n_e R} = R/(n[1 - (n_e/n)(R - 1)])`:

* `postAvg_sq_le`: for every `v`, the average of the post-treatment rows of `Āv` satisfies
  `(n_e⁻¹ 1'Ā_post v)² ≤ M ‖Ā_pre v‖²`. This is the row-space bound of
  Appendix `sec:sc-strong-factors-proof` plus Jensen, the argument of `strongFactorBias`
  for a general `v`.
* `ae_inner_sq_le`: taking `v = (δ, 0)` gives `(a_e'δ)² ≤ M ‖Aδ‖²` for every `δ ∈ ℝ^p`.
* `DaSq_le_of_inner`: that bound gives `D_a² ≤ M · nη²σ₂²`.
* `DaSq_le_strongFactors`: this is the paper's display,
  `D_a² ≤ η²(ρ/κ_sf)² / (1 - (n_e/n){(ρ/κ_sf)² - 1}) · σ₂²`.
* `Da_lesssim_of_strongFactors`: along the sequence, with `n_e` fixed, `κ_sf` bounded away
  from zero and `ρ` bounded, we get `D_a ≲ σ₂`.

**How the route differs from the paper.** The paper builds `w` with `A'w = a_e` and
`‖w‖² ≤ M`, then evaluates `D_a² = min_λ {‖a_e - A'λ‖² + nη²σ₂²‖λ‖²}` at `λ = w`.
Here the same bound comes from the dual side: `|a_e'δ| ≤ √M ‖Aδ‖` for all `δ` holds
exactly when such a `w` exists. We apply it at `δ = (I + A'A/(nη²σ₂²))⁻¹ a_e`. The
constant is the paper's.
-/

open Matrix Filter
open scoped RealInnerProductSpace Topology

namespace Decoupling

theorem factorStrengthSq_nonneg {m k : ℕ} (Abar : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ factorStrengthSq Abar :=
  div_nonneg (Real.sInf_nonneg fun _ hx ↦ hx.1.le) (by positivity)

theorem relPostSizeSq_nonneg' {n ne k : ℕ} (Abar : Matrix (Fin (n + ne)) (Fin k) ℝ) :
    0 ≤ relPostSizeSq Abar := by
  unfold relPostSizeSq; positivity

namespace StrongFactor

/-- **Row-space bound plus Jensen, for a general `v`.** If `Ā ≠ 0`, `n_e > 0` and
`{n_e/(n+n_e)}(ρ/κ_sf)² < 1`, then for every `v`,
`(n_e⁻¹ ∑_s (Āv)_{n+s})² ≤ R/{(n+n_e) - n_e R} · ∑_i (Āv)_i²` (pre-treatment rows),
where `R = (ρ/κ_sf)²`. -/
theorem postAvg_sq_le {n ne k : ℕ} (Ab : Matrix (Fin (n + ne)) (Fin k) ℝ) (hAb : Ab ≠ 0)
    (hne : 0 < ne)
    (hcond : ((ne : ℝ) / (n + ne)) * (relPostSizeSq Ab / factorStrengthSq Ab) < 1)
    (v : Fin k → ℝ) :
    ((ne : ℝ)⁻¹ * ∑ s : Fin ne, (Ab *ᵥ v) (Fin.natAdd n s)) ^ 2 ≤
      relPostSizeSq Ab / factorStrengthSq Ab /
          ((n + ne : ℝ) - ne * (relPostSizeSq Ab / factorStrengthSq Ab)) *
        ∑ i : Fin n, (Ab *ᵥ v) (Fin.castAdd ne i) ^ 2 := by
  set y := Ab *ᵥ v with hy
  set Qpre := ∑ i : Fin n, y (Fin.castAdd ne i) ^ 2 with hQpre
  set Qpost := ∑ s : Fin ne, y (Fin.natAdd n s) ^ 2 with hQpost
  have hQ : y ⬝ᵥ y = Qpre + Qpost := by
    simp only [dotProduct, Fin.sum_univ_add, hQpre, hQpost, sq]
  have hQpre0 : 0 ≤ Qpre := by positivity
  -- the projection onto the row space
  set w := proj Ab v with hw
  have hyw : Ab *ᵥ w = y := mulVec_proj Ab v
  set Fpost := ∑ s : Fin ne, ∑ j, Ab (Fin.natAdd n s) j ^ 2 with hFpost
  have hFpost0 : 0 ≤ Fpost := by positivity
  have hpost_le : Qpost ≤ Fpost * (w ⬝ᵥ w) := by
    have hww : w ⬝ᵥ w = ∑ j, w j ^ 2 := by simp [dotProduct, sq]
    rw [hww, hFpost, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← hyw]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Ab (Fin.natAdd n s) j) w
  obtain ⟨hs_pos, hs_le⟩ := smin2_pos_le Ab hAb
  have hlow : smin2 Ab * (w ⬝ᵥ w) ≤ y ⬝ᵥ y := by
    rw [← hyw]; exact lower_bound Ab v _ hs_le
  set c := Fpost / smin2 Ab with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hpost_c : Qpost ≤ c * (Qpre + Qpost) := by
    rw [hcdef, div_mul_eq_mul_div, le_div_iff₀ hs_pos, ← hQ]
    calc Qpost * smin2 Ab ≤ Fpost * (w ⬝ᵥ w) * smin2 Ab :=
          mul_le_mul_of_nonneg_right hpost_le hs_pos.le
      _ = Fpost * (smin2 Ab * (w ⬝ᵥ w)) := by ring
      _ ≤ Fpost * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_left hlow hFpost0
  -- Jensen
  have hne' : (0 : ℝ) < ne := by exact_mod_cast hne
  have hjensen : ((ne : ℝ)⁻¹ * ∑ s : Fin ne, y (Fin.natAdd n s)) ^ 2 ≤ (ne : ℝ)⁻¹ * Qpost := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun s : Fin ne ↦ y (Fin.natAdd n s))
    simp only [Finset.card_univ, Fintype.card_fin] at hsq
    calc ((ne : ℝ)⁻¹ * ∑ s : Fin ne, y (Fin.natAdd n s)) ^ 2
        = ((ne : ℝ)⁻¹) ^ 2 * (∑ s : Fin ne, y (Fin.natAdd n s)) ^ 2 := by ring
      _ ≤ ((ne : ℝ)⁻¹) ^ 2 * (ne * Qpost) := by gcongr
      _ = (ne : ℝ)⁻¹ * Qpost := by field_simp
  -- identify `R = ((n + n_e)/n_e) c`
  set R := relPostSizeSq Ab / factorStrengthSq Ab with hRdef
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, Ab i j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hAb (Matrix.ext hcon)
  have hk : (0 : ℝ) < (k : ℝ) := by
    have := j₀.pos; exact_mod_cast this
  have hm : (0 : ℝ) < (n : ℝ) + ne := by positivity
  have hF : 0 < ∑ i, ∑ j, Ab i j ^ 2 := by
    have h1 : Ab i₀ j₀ ^ 2 ≤ ∑ j, Ab i₀ j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ Ab i₀ j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
    have h2 : ∑ j, Ab i₀ j ^ 2 ≤ ∑ i, ∑ j, Ab i j ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, Ab i j ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ _)
    have h0 : 0 < Ab i₀ j₀ ^ 2 := by positivity
    linarith
  have hR : R = ((n + ne) / ne : ℝ) * c := by
    rw [hRdef, hcdef, relPostSizeSq, factorStrengthSq, hFpost]
    field_simp
  have hc1 : c < 1 := by
    have : (ne / (n + ne) : ℝ) * R = c := by rw [hR]; field_simp
    linarith
  have h1c : 0 < 1 - c := by linarith
  have hden : (n + ne : ℝ) - ne * R = (n + ne) * (1 - c) := by
    rw [hR]; field_simp
  have hQle : Qpre + Qpost ≤ Qpre / (1 - c) := by
    rw [le_div_iff₀ h1c]; nlinarith
  calc ((ne : ℝ)⁻¹ * ∑ s : Fin ne, y (Fin.natAdd n s)) ^ 2
      ≤ (ne : ℝ)⁻¹ * Qpost := hjensen
    _ ≤ (ne : ℝ)⁻¹ * (c * (Qpre + Qpost)) := by gcongr
    _ ≤ (ne : ℝ)⁻¹ * (c * (Qpre / (1 - c))) := by gcongr
    _ = R / ((n + ne : ℝ) - ne * R) * Qpre := by
        rw [hden, hR]; field_simp

end StrongFactor

open StrongFactor

/-- **`(a_e'δ)² ≤ M‖Aδ‖²`.** With `Ā` consistent with `A, a_e` (`FullSignal`), `Ā ≠ 0`,
`n_e > 0` and `{n_e/(n+n_e)}(ρ/κ_sf)² < 1`, every `δ ∈ ℝ^p` satisfies
`(a_e'δ)² ≤ R/{(n+n_e) - n_e R} ‖Aδ‖²` with `R = (ρ/κ_sf)²`. -/
theorem ae_inner_sq_le {n p ne : ℕ} (D : SCData n p)
    (Ab : Matrix (Fin (n + ne)) (Fin (p + D.pe)) ℝ) (hfull : FullSignal ne D Ab)
    (hAb : Ab ≠ 0) (hne : 0 < ne)
    (hcond : ((ne : ℝ) / (n + ne)) * (relPostSizeSq Ab / factorStrengthSq Ab) < 1) (δ : V p) :
    ⟪D.ae, δ⟫ ^ 2 ≤
      relPostSizeSq Ab / factorStrengthSq Ab /
          ((n + ne : ℝ) - ne * (relPostSizeSq Ab / factorStrengthSq Ab)) * ‖D.A δ‖ ^ 2 := by
  obtain ⟨hA, -, hae, -⟩ := hfull
  set v : Fin (p + D.pe) → ℝ := Fin.append (⇑δ) (fun _ ↦ 0) with hv
  have hrow : ∀ i, (Ab *ᵥ v) i = ∑ j : Fin p, Ab i (Fin.castAdd D.pe j) * δ j := by
    intro i
    simp [mulVec, dotProduct, Fin.sum_univ_add, hv]
  have hpre : ∑ i : Fin n, (Ab *ᵥ v) (Fin.castAdd ne i) ^ 2 = ‖D.A δ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, hrow, hA]
  have e1 : ⟪D.ae, δ⟫ = (ne : ℝ)⁻¹ * ∑ s : Fin ne, ∑ j : Fin p,
      Ab (Fin.natAdd n s) (Fin.castAdd D.pe j) * δ j := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hae,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpost : (ne : ℝ)⁻¹ * ∑ s : Fin ne, (Ab *ᵥ v) (Fin.natAdd n s) = ⟪D.ae, δ⟫ := by
    simp only [hrow]; rw [e1]
  have h := postAvg_sq_le Ab hAb hne hcond v
  rwa [hpost, hpre] at h

/-- **From `(a_e'δ)² ≤ M‖Aδ‖²` to `D_a² ≤ M · nη²σ₂²`.** Apply the hypothesis at
`δ = y = (I + A'A/c)⁻¹a_e`, `c = nη²σ₂²`: `D_a² = a_e'y = ‖y‖² + ‖Ay‖²/c`, so
`(D_a²)² ≤ M‖Ay‖² ≤ M c D_a²`. -/
theorem DaSq_le_of_inner {n p : ℕ} (D : SCData n p) (hc : 0 < (n : ℝ) * D.η ^ 2 * D.σ2sq)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ δ : V p, ⟪D.ae, δ⟫ ^ 2 ≤ M * ‖D.A δ‖ ^ 2) :
    D.DaSq ≤ M * ((n : ℝ) * D.η ^ 2 * D.σ2sq) := by
  set c := (n : ℝ) * D.η ^ 2 * D.σ2sq with hcdef
  set A' := ContinuousLinearMap.adjoint D.A
  set Mo : V p →L[ℝ] V p := 1 + c⁻¹ • (A' ∘L D.A) with hMo
  have hU := isUnit_one_add_gram D.A hc
  set y := Ring.inverse Mo D.ae with hy
  have hMy : Mo y = D.ae := by
    have := congrArg (fun T : V p →L[ℝ] V p ↦ T D.ae) (Ring.mul_inverse_cancel Mo hU)
    simpa [hy] using this
  have hMy' : y + c⁻¹ • A' (D.A y) = D.ae := by simpa [hMo] using hMy
  have e1 : D.DaSq = ⟪D.ae, y⟫ := rfl
  have e2 : ⟪D.ae, y⟫ = ‖y‖ ^ 2 + c⁻¹ * ‖D.A y‖ ^ 2 := by
    rw [← hMy', inner_add_left, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hD0 : 0 ≤ D.DaSq := by rw [e1, e2]; positivity
  have ht : ‖D.A y‖ ^ 2 ≤ c * D.DaSq := by
    rw [e1, e2, mul_add, mul_inv_cancel_left₀ hc.ne']
    have : 0 ≤ c * ‖y‖ ^ 2 := by positivity
    linarith
  have hsq : D.DaSq ^ 2 ≤ M * ‖D.A y‖ ^ 2 := by rw [e1]; exact h y
  have hsq' : D.DaSq ^ 2 ≤ M * c * D.DaSq := by
    calc D.DaSq ^ 2 ≤ M * ‖D.A y‖ ^ 2 := hsq
      _ ≤ M * (c * D.DaSq) := mul_le_mul_of_nonneg_left ht hM
      _ = M * c * D.DaSq := by ring
  rcases hD0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : D.DaSq * D.DaSq ≤ (M * c) * D.DaSq := by rw [← sq]; exact hsq'
    exact le_of_mul_le_mul_right this hpos

-- ---- \ref{theorem:summary-strong-factors} (proof: signal typicality) ----
-- > The same strong-factor row-space bound implies $D_a\lesssim\sigmatwo$:
-- > D_a^2\le n\eta^2\sigmatwo^2\norm{w}^2\le\frac{\eta^2(\rho/\kappa_{\mathrm{sf}})^2}{1-\frac{n_e}{n}\set{(\rho/\kappa_{\mathrm{sf}})^2-1}}\,\sigmatwo^2\lesssim\sigmatwo^2.
/-- **The paper's display** (`98c972e`, line 2303): under the strong-factor row-space
condition `{n_e/(n+n_e)}(ρ/κ_sf)² < 1`,
`D_a² ≤ η²(ρ/κ_sf)² / (1 - (n_e/n){(ρ/κ_sf)² - 1}) · σ₂²`. -/
theorem DaSq_le_strongFactors {n p ne : ℕ} (D : SCData n p)
    (Ab : Matrix (Fin (n + ne)) (Fin (p + D.pe)) ℝ) (hfull : FullSignal ne D Ab)
    (hAb : Ab ≠ 0) (hne : 0 < ne) (hn : 0 < n)
    (hcond : ((ne : ℝ) / (n + ne)) * (relPostSizeSq Ab / factorStrengthSq Ab) < 1)
    (hc : 0 < (n : ℝ) * D.η ^ 2 * D.σ2sq) :
    D.DaSq ≤ D.η ^ 2 * (relPostSizeSq Ab / factorStrengthSq Ab) /
      (1 - (ne / n : ℝ) * (relPostSizeSq Ab / factorStrengthSq Ab - 1)) * D.σ2sq := by
  set R := relPostSizeSq Ab / factorStrengthSq Ab with hRdef
  have hR0 : 0 ≤ R := div_nonneg (relPostSizeSq_nonneg' Ab) (factorStrengthSq_nonneg Ab)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (0 : ℝ) < n + ne := by positivity
  have hpos : 0 < (n + ne : ℝ) - ne * R := by
    have := (mul_lt_mul_iff_of_pos_left hm).2 hcond
    rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hm.ne', mul_one] at this
    linarith
  have hM0 : 0 ≤ R / ((n + ne : ℝ) - ne * R) := div_nonneg hR0 hpos.le
  have h := DaSq_le_of_inner D hc hM0 (ae_inner_sq_le D Ab hfull hAb hne hcond)
  have hden : 1 - (ne / n : ℝ) * (R - 1) = ((n + ne : ℝ) - ne * R) / n := by
    field_simp; ring
  refine h.trans (le_of_eq ?_)
  rw [hden]
  field_simp

/-- **Strong factors give `D_a ≲ σ₂`** (`98c972e`, line 2303). In the Common Setting, if
`n_e ≥ 1` is fixed, `Ā` is consistent with the data and nonzero, `κ_sf² ≥ c > 0` and
`ρ² ≤ C_ρ`, then for some constant `C`, eventually `D_a ≤ C σ₂`. -/
theorem Da_lesssim_of_strongFactors (S : SCSeq) (hreg : S.CommonRegime) {ne : ℕ} (hne : 1 ≤ ne)
    (Abar : (n : ℕ) → Matrix (Fin (n + ne)) (Fin (S.p n + (S.D n).pe)) ℝ)
    (hA : ∀ n, FullSignal ne (S.D n) (Abar n) ∧ Abar n ≠ 0) {c Cρ : ℝ} (hc : 0 < c)
    (hb : ∀ n, c ≤ factorStrengthSq (Abar n) ∧ relPostSizeSq (Abar n) ≤ Cρ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, Real.sqrt (S.D n).DaSq ≤ C * Real.sqrt (S.D n).σ2sq := by
  obtain ⟨_c0, _C0, η, hη1, hηn, hRg⟩ := hreg.regimeAt
  have hCρ : 0 ≤ Cρ := (relPostSizeSq_nonneg' (Abar 0)).trans (hb 0).2
  set B := Cρ / c with hBdef
  have hB0 : 0 ≤ B := div_nonneg hCρ hc.le
  have hη0 : 0 < η := by linarith
  refine ⟨η * Real.sqrt (2 * B), ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, 2 * ne * B ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop 1] with n hnB hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hne0 : (0 : ℝ) < ne := by exact_mod_cast hne
  have hσ := (hRg n).σ2sq_pos hn1
  set R := relPostSizeSq (Abar n) / factorStrengthSq (Abar n) with hRdef
  have hκ : 0 < factorStrengthSq (Abar n) := hc.trans_le (hb n).1
  have hR0 : 0 ≤ R := div_nonneg (relPostSizeSq_nonneg' _) hκ.le
  have hRB : R ≤ B :=
    (div_le_div_of_nonneg_left hCρ hc (hb n).1).trans'
      (div_le_div_of_nonneg_right (hb n).2 hκ.le)
  have hneR : (ne : ℝ) * R ≤ n / 2 := by nlinarith
  have hcond : ((ne : ℝ) / (n + ne)) * R < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  have hcη : 0 < (n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq := by
    rw [hηn n]; positivity
  have hDa := DaSq_le_strongFactors (S.D n) (Abar n) (hA n).1 (hA n).2 (by omega) (by omega)
    hcond hcη
  rw [← hRdef, hηn n] at hDa
  set den := 1 - (ne / n : ℝ) * (R - 1) with hden
  have hden2 : 1 / 2 ≤ den := by
    have : (ne / n : ℝ) * (R - 1) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn0]; nlinarith
    linarith
  have hRden : R / den ≤ 2 * B := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hDa2 : (S.D n).DaSq ≤ (η * Real.sqrt (2 * B)) ^ 2 * (S.D n).σ2sq := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (S.D n).DaSq ≤ η ^ 2 * R / den * (S.D n).σ2sq := hDa
      _ = η ^ 2 * (R / den) * (S.D n).σ2sq := by rw [mul_div_assoc]
      _ ≤ η ^ 2 * (2 * B) * (S.D n).σ2sq := by gcongr
  calc Real.sqrt (S.D n).DaSq
      ≤ Real.sqrt ((η * Real.sqrt (2 * B)) ^ 2 * (S.D n).σ2sq) := Real.sqrt_le_sqrt hDa2
    _ = η * Real.sqrt (2 * B) * Real.sqrt (S.D n).σ2sq := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end Decoupling

import VisitDEff
import CoreAnchor

/-!
# E4a at visits: the population anchor

* `LV_norm_le`: `‖L_Q h‖ ≤ 2(k+1)κ² Q(Ω)‖h‖`.
* `lift_V`: the print's `c(φ)𝟙`. For every `φ` there is `c ∈ span{𝟙}` (so `ρ(c) = 0`) with
  `‖L(φ − c)‖ ≤ 2C_L ρ(φ)`, since `ρ(φ) = \inf_c ‖φ − c𝟙‖` (`rhoV_eq_iInf`).
* `HpV`: the population problem satisfies `lem:bellman-duality` (`dualityHyp_const` at `\P`, as in
  `pop_core_min`), and its minimizer is `\tildeγ_n` (`eq_γhat_of_min`).
* `anchor_V`: `exists_anchor` at visits.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

variable {k : ℕ} {d : Fin (k + 1) → ℕ}
variable (s : ℝ) [Fact (1 / 2 < s)]

theorem LV_norm_le (Q : Measure (Obs k d)) [IsFiniteMeasure Q] (hQ : ∀ᵐ o ∂Q, InCube o)
    (h : GammaV s d) : ‖LV s Q hQ h‖ ≤ fBound s Q h := by
  have h0 : 0 ≤ fBound s Q h := by
    simp only [fBound]; have := (KV (d := d) s).kappa_pos; positivity
  show ‖(InnerProductSpace.toDual ℝ (GammaV s d)).symm (fCLM s Q hQ h)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ h0 _

theorem rhoV_smul_one (c : ℝ) : rhoV s (c • oneV (d := d) s) = 0 := by
  refine le_antisymm ?_ (apply_nonneg _ _)
  rw [rhoV_eq_iInf]
  refine (ciInf_le ⟨0, by rintro _ ⟨c', rfl⟩; exact norm_nonneg _⟩ c).trans ?_
  simp

/-- **The lift `c(φ)𝟙`.** -/
theorem lift_V (Q : Measure (Obs k d)) [IsFiniteMeasure Q] (hQ : ∀ᵐ o ∂Q, InCube o) (φ : GammaV s d) :
    ∃ c, rhoV s c = 0 ∧
      ‖LV s Q hQ (φ - c)‖ ≤ 2 * ((k + 1) * ((KV (d := d) s).κ * (2 * (KV (d := d) s).κ)) *
        (Q univ).toReal) * rhoV s φ := by
  set CL0 := (k + 1) * ((KV (d := d) s).κ * (2 * (KV (d := d) s).κ)) * (Q univ).toReal
  have hCL0 : 0 ≤ CL0 := by simp only [CL0]; have := (KV (d := d) s).kappa_pos; positivity
  have hb : ∀ h : GammaV s d, ‖LV s Q hQ h‖ ≤ CL0 * ‖h‖ := fun h =>
    (LV_norm_le s Q hQ h).trans (le_of_eq (by simp only [fBound, CL0]; ring))
  rcases eq_or_lt_of_le (apply_nonneg (rhoV (d := d) s) φ) with h0 | hpos
  · refine ⟨φ, h0.symm, ?_⟩
    rw [sub_self, map_zero, norm_zero, ← h0, mul_zero]
  · have hlt : ⨅ c : ℝ, ‖φ - c • oneV s‖ < 2 * rhoV s φ := by
      rw [← rhoV_eq_iInf]; linarith
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hlt
    refine ⟨c • oneV s, rhoV_smul_one s c, ?_⟩
    calc ‖LV s Q hQ (φ - c • oneV s)‖ ≤ CL0 * ‖φ - c • oneV s‖ := hb _
      _ ≤ CL0 * (2 * rhoV s φ) := mul_le_mul_of_nonneg_left hc.le hCL0
      _ = 2 * CL0 * rhoV s φ := by ring

variable (hd : Monotone d) {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω) {π : VisitFn k d}
  {χ : Dispersion}

/-- **The population duality hypotheses** (as in `pop_core_min`). -/
theorem HpV (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) (a : ℝ) (n : ℕ) :
    DualityHyp (DpV s hd M hA) (etaV a n)
      (withRidge (dispF (KV s) χ (mV M.obsLaw)) (etaV a n)) (2 * etaV a n) := by
  have hη := etaV_pos a n
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  have hp : 0 < M.P.real {ω | M.I (Fin.last k) ω} :=
    (pow_pos hc _).trans_le (risk_lower M hA hπm hπb hπ1 hc hpos)
  exact dualityHyp_const s M.obsLaw (ae_obsLaw_inCube M hA) (etaV a n) (2 * etaV a n) hη
    (by positivity) χ (M.P.real {ω | M.I (Fin.last k) ω})⁻¹
    (by rw [integral_ind_last, measure_univ, ENNReal.toReal_one, inv_mul_cancel₀ hp.ne'])
    (interior_subset (cstar_mem_interior M hA hC hπm hπb hπ1) : _ < ⊤).ne

/-- **The population anchor at visits**, at one `n`: given the local facts at `\tildeγ_n`
(subgradient `g`, `SupQuad`, `TaylorTwoPoint`), for every `τ > 0` there is `q` with
`ρ(q) ≤ R`, `‖L_\P q − u^⋆‖_{P,w,*} ≤ τ` and `bR − ℓ(q) ≤ τ`. -/
theorem anchor_V (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) (a : ℝ) (n : ℕ) {g : GammaV s d}
    (hg : IsSubgrad (dispF (KV s) χ (mV M.obsLaw)) (gammaTildeV M s hd hA hC hπm hπb hπ1 a n) g)
    {ε₀ α : ℝ} (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α)
    (hSQ : SupQuad (KV s).supn (curvQ (KV s) χ (mV M.obsLaw)
      (gammaTildeV M s hd hA hC hπm hπb hπ1 a n)) (KV (d := d) s).κ)
    (hT : TaylorTwoPoint (dispF (KV s) χ (mV M.obsLaw)) (gammaTildeV M s hd hA hC hπm hπb hπ1 a n)
      (KV s).supn (curvQ (KV s) χ (mV M.obsLaw) (gammaTildeV M s hd hA hC hπm hπb hπ1 a n)) ε₀ α)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ q, (DpV s hd M hA).ρ q ≤
        ((DpV s hd M hA).bias (gammaTildeV M s hd hA hC hπm hπb hπ1 a n)).toReal / (2 * etaV a n) ∧
      (∀ δ, ⟪δ, (DpV s hd M hA).L q - (g + etaV a n • gammaTildeV M s hd hA hC hπm hπb hπ1 a n)⟫_ℝ ≤
        τ * Real.sqrt (curvQ (KV s) χ (mV M.obsLaw) (gammaTildeV M s hd hA hC hπm hπb hπ1 a n) δ +
          etaV a n * ‖δ‖ ^ 2)) ∧
      ((DpV s hd M hA).bias (gammaTildeV M s hd hA hC hπm hπb hπ1 a n)).toReal *
          (((DpV s hd M hA).bias (gammaTildeV M s hd hA hC hπm hπb hπ1 a n)).toReal /
            (2 * etaV a n)) -
        (DpV s hd M hA).ell (gammaTildeV M s hd hA hC hπm hπb hπ1 a n) q ≤ τ := by
  have := isFiniteMeasure_mV M.obsLaw
  set Hp := HpV s hd M hA hC hπm hπb hπ1 a n
  have hγ : Hp.γhat = gammaTildeV M s hd hA hC hπm hπb hπ1 a n :=
    (eq_γhat_of_min Hp (gammaTildeV_min M s hd hA hC hπm hπb hπ1 a n)).symm
  have hb : (DpV s hd M hA).bias (gammaTildeV M s hd hA hC hπm hπb hπ1 a n) ≠ ⊤ := by
    rw [← hγ]; exact Hp.γhat_finite.2
  exact exists_anchor (DpV s hd M hA) (dispF_convex (KV s) χ (mV M.obsLaw))
    (dispF_lsc (KV s) χ (mV M.obsLaw)) (etaV_pos a n) hg hSQ hε₀ hα0 hT Hp hγ hb
    (lift_V s M.obsLaw (ae_obsLaw_inCube M hA)) hτ

-- ---- \ref{thm:bellman-balancing} (A3), the population rates ----
-- > $\|L_{\P}q - u^\star\|_{P,w,*} = o(\sqrt{\eta_\Gamma})$
-- > $b(\tilde\gamma)R - \ell_{\tilde\gamma,\P}(q) = o(\eta_\Gamma)$
/-- **`r1`, `r2`** with `e₁ = e₂ = η_n²` (`anchor_V` at `τ = η_n²`). -/
theorem anchor_rates {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => etaV a n ^ 2 / Real.sqrt (etaV a n)) atTop (𝓝 0) ∧
      Tendsto (fun n => etaV a n ^ 2 / etaV a n) atTop (𝓝 0) := by
  have h := etaV_tendsto ha
  constructor
  · have e : ∀ n, etaV a n ^ 2 / Real.sqrt (etaV a n) = etaV a n * Real.sqrt (etaV a n) := fun n => by
      have hη := etaV_pos a n
      rw [div_eq_iff (Real.sqrt_pos.mpr hη).ne', mul_assoc, Real.mul_self_sqrt hη.le, sq]
    simp_rw [e]
    simpa using h.mul (Real.continuous_sqrt.tendsto 0 |>.comp h)
  · have e : ∀ n, etaV a n ^ 2 / etaV a n = etaV a n := fun n => by
      rw [sq, mul_div_assoc, div_self (etaV_pos a n).ne', mul_one]
    simp_rw [e]; exact h

end VisitHilbert
end SurvivalDynamics

import MixSobSpace
import VisitTelescopingProb

/-!
# Regularity of the propensity, derived from the printed hypotheses (binder audit, D items)

The M1b/M1c lemmas carry `hπm` (`π_t` measurable), `hπb` (`π_t` bounded on the cube) and `hπ1`
(`π_t ≤ 1` on the cube). The audit (Skip's rule #10990551) asks that these be derived from the
printed model rather than stated. Here:

* `continuousOn_of_mixNorm`: printed (i) `π_t ∈ U_{s,t}` with `s > 1/2` gives `π_t` continuous on the
  cube. This is `lem:mixed-sobolev-properties`(1), via the mixsob bridge `mixNorm_lt_top_iff` and
  `continuous_evalH`, staged from `survival-mixsob` `cf0abd0`.
* `exists_bound_cube`: hence `|π_t| ≤ C_π` on the cube, which is compact.
* `piCube`: `π_t` on the cube and `0` off it. It is measurable, and `π_t(X_t) = piCube(X_t)`
  because `X_t ∈ [0,1]^{d_t}`.
* `pi_le_one`: `π_t ≤ 1` on the cube. It comes from the propensity identity, printed (ii) (the
  density of `m_t` is bounded below) and continuity.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal

noncomputable section

namespace SurvivalDynamics

/-- Printed (i) with `s > 1/2`: `U_s` functions are continuous on the cube. -/
theorem continuousOn_of_mixNorm {s : ℝ} (hs : 1 / 2 < s) {D : ℕ} {f : (Fin D → ℝ) → ℝ}
    (hf : mixNorm s D f < ⊤) : ContinuousOn f (cube D) := by
  have : Fact (1 / 2 < s) := ⟨hs⟩
  obtain ⟨g, hg⟩ := (MixSob.mixNorm_lt_top_iff s f).mp hf
  exact (MixSob.continuous_evalH s g).continuousOn.congr hg

theorem isCompact_cube (D : ℕ) : IsCompact (cube D) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem measurableSet_cube (D : ℕ) : MeasurableSet (cube D) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem exists_bound_cube {D : ℕ} {f : (Fin D → ℝ) → ℝ} (hf : ContinuousOn f (cube D)) :
    ∃ C, ∀ x ∈ cube D, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_cube D).exists_bound_of_continuousOn hf
  exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩

open scoped Classical in
/-- `f` on the cube, `0` off it. -/
def piCube {D : ℕ} (f : (Fin D → ℝ) → ℝ) : (Fin D → ℝ) → ℝ := (cube D).piecewise f 0

open scoped Classical in
theorem measurable_piCube {D : ℕ} {f : (Fin D → ℝ) → ℝ} (hf : ContinuousOn f (cube D)) :
    Measurable (piCube f) :=
  hf.measurable_piecewise continuousOn_const (measurableSet_cube D)

open scoped Classical in
theorem piCube_eq {D : ℕ} (f : (Fin D → ℝ) → ℝ) {x : Fin D → ℝ} (hx : x ∈ cube D) :
    piCube f x = f x := Set.piecewise_eq_of_mem _ _ _ hx

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem VisitModel.I_iff (M : VisitModel k d Ω) (t : Fin (k + 1)) (ω : Ω) :
    M.I t ω ↔ M.Iprev t ω ∧ M.D t ω = true := by
  constructor
  · intro h; exact ⟨fun j hj => h j hj.le, h t le_rfl⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases hj.lt_or_eq with hj | hj
    · exact h1 j hj
    · rw [hj]; exact h2

/-- A small box inside `ball(x₀, r) ∩ [0,1]^D` with positive volume. -/
theorem exists_box {D : ℕ} {x0 : Fin D → ℝ} (hx0 : x0 ∈ cube D) {r : ℝ} (hr : 0 < r) :
    ∃ a b : Fin D → ℝ, Icc a b ⊆ cube D ∧ (∀ y ∈ Icc a b, dist y x0 < r) ∧
      0 < volume (Icc a b) := by
  set δ := min (r / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  set a : Fin D → ℝ := fun i => if x0 i ≤ 1 / 2 then x0 i else x0 i - δ with ha
  refine ⟨a, fun i => a i + δ, ?_, ?_, ?_⟩
  · intro y hy
    simp only [cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at hx0 ⊢
    intro i
    have h1 := hy.1 i; have h2 := hy.2 i
    have hx := hx0 i
    simp only [ha] at h1 h2
    split_ifs at h1 h2 with hc <;> constructor <;> linarith
  · intro y hy
    refine lt_of_le_of_lt ((dist_pi_le_iff hδ0.le).mpr fun i => ?_) hδr
    have h1 := hy.1 i; have h2 := hy.2 i
    simp only [ha] at h1 h2
    rw [Real.dist_eq, abs_le]
    split_ifs at h1 h2 <;> constructor <;> linarith
  · rw [Real.volume_Icc_pi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    simp only [add_sub_cancel_left]
    exact (ENNReal.ofReal_pos.mpr hδ0).ne'

-- ---- \ref{prop:bellman-visits} (propensity ≤ 1, derived) ----
/-- **`π_t ≤ 1` on the cube**, from the propensity identity, printed (ii) and continuity. -/
theorem pi_le_one (M : VisitModel k d Ω) {hd : Monotone d} {π : VisitFn k d} {s : ℝ}
    {χ : Dispersion} (hA : VisitAssumptions M hd π) (hC : VisitConditions s M hd π χ)
    (t : Fin (k + 1)) (hcont : ContinuousOn (π t) (cube (d t))) :
    ∀ x ∈ cube (d t), π t x ≤ 1 := by
  have := M.prob
  intro x0 hx0
  by_contra hgt
  rw [not_le] at hgt
  set ε := (π t x0 - 1) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont x0 hx0) ε hε
  obtain ⟨a, b, hBc, hBr, hvol⟩ := exists_box hx0 hr
  set Bx := Icc a b
  have hBm : MeasurableSet Bx := measurableSet_Icc
  have hπB : ∀ y ∈ Bx, 1 + ε ≤ π t y := fun y hy => by
    have := hball (hBc hy) (hBr y hy)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  -- measurability and boundedness of `π_t(X_t)`
  obtain ⟨Cπ, hCπ⟩ := exists_bound_cube hcont
  have hπX : (fun ω => π t (M.X t ω)) = fun ω => piCube (π t) (M.X t ω) := funext fun ω =>
    (piCube_eq _ (hA.states_cube t ω)).symm
  have hπXm : Measurable fun ω => π t (M.X t ω) := by
    rw [hπX]; exact (measurable_piCube hcont).comp (M.mX t)
  -- the sets
  set S := {ω | M.Iprev t ω ∧ M.X t ω ∈ Bx}
  set SD := {ω | M.Iprev t ω ∧ M.X t ω ∈ Bx ∧ M.D t ω = true}
  have hSm : MeasurableSet S := (M.measurableSet_Iprev t).inter (M.mX t hBm)
  have hSDm : MeasurableSet SD :=
    (M.measurableSet_Iprev t).inter ((M.mX t hBm).inter (M.mD t (measurableSet_singleton true)))
  have hSD_eq : {ω | M.I t ω ∧ M.X t ω ∈ Bx} = SD := by
    ext ω
    show (M.I t ω ∧ M.X t ω ∈ Bx) ↔ (M.Iprev t ω ∧ M.X t ω ∈ Bx ∧ M.D t ω = true)
    rw [M.I_iff]; tauto
  -- (ii): `P(I_t, X_t ∈ Bx) > 0`
  obtain ⟨f, -, c, C, hc, hfb, hdens⟩ := hC.ii_density t
  have hpos : 0 < M.P SD := by
    rw [← hSD_eq, hdens Bx hBm, Set.inter_eq_left.mpr hBc]
    calc (0 : ℝ≥0∞) < ENNReal.ofReal c * volume Bx :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hvol.ne'
      _ = ∫⁻ _ in Bx, ENNReal.ofReal c := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in Bx, ENNReal.ofReal (f x) :=
          setLIntegral_mono' hBm fun x hx => ENNReal.ofReal_le_ofReal (hfb x (hBc hx)).1
  -- the propensity identity forces `P(S) = 0`
  have hprop := hA.propensity t Bx hBm
  have hint : IntegrableOn (fun ω => π t (M.X t ω)) S M.P :=
    (Integrable.of_bound hπXm.aestronglyMeasurable Cπ
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hCπ _ (hA.states_cube t ω))).integrableOn
  have hlow : (1 + ε) * M.P.real S ≤ ∫ ω in S, π t (M.X t ω) ∂M.P := by
    calc (1 + ε) * M.P.real S = ∫ _ in S, (1 + ε) ∂M.P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in S, π t (M.X t ω) ∂M.P :=
          setIntegral_mono_on (integrableOn_const) hint hSm fun ω hω => hπB _ hω.2
  have hup : M.P.real SD ≤ M.P.real S :=
    measureReal_mono (fun ω hω => ⟨hω.1, hω.2.1⟩)
  have hS0 : M.P.real S = 0 := by
    have h0 : 0 ≤ M.P.real S := measureReal_nonneg
    have : (1 + ε) * M.P.real S ≤ M.P.real S := by
      have := hprop; simp only [S, SD] at *; linarith
    nlinarith
  have hSDpos : 0 < M.P.real SD := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  linarith

end SurvivalDynamics

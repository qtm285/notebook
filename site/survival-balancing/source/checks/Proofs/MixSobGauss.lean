import MixSobBlocks
import SomeBounds.Vendor.SLT.MeasureInfrastructure
import SomeBounds.Gaussian.DualSudakov

/-!
# Gaussian tools for the `L_∞` covering of Part 3 (`\ref{lem:mixed-sobolev-properties}`)

* `gam ι`: the standard Gaussian law on `ι → ℝ`, the product of `N(0,1)`.
* `expected_max_lin`: `E max_{b ∈ s} ⟨A_b, G⟩ ≤ σ √(2 log |s|)` whenever `∑_i A_{b,i}² ≤ σ²`.
  The proof uses `expected_max_subGaussian` from the shared library (`SLT/MeasureInfrastructure`).
* `integral_l1_le`: `E ∑_i |G_i| ≤ 2 |ι|`.
* `DualSudakov`: the dual Sudakov minoration of Ledoux–Talagrand (1991), eq. (3.15), pp. 82–83,
  1st ed. This is a cited published input, stated as a hypothesis. For every norm `p` on `ℝ^ι` and
  every `ε > 0`, the Euclidean unit ball is covered by `N` translates of `{p ≤ ε}` with
  `ε² log N ≤ C² (E p(G))²`. The constant `C` is universal.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

variable {ι : Type} [Fintype ι]

variable (ι) in
/-- The standard Gaussian law on `ℝ^ι`. -/
def gam : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gam ι) := by unfold gam; infer_instance

/-- `⟨a, x⟩`. -/
def lin (a x : ι → ℝ) : ℝ := ∑ i, a i * x i

theorem continuous_lin (a : ι → ℝ) : Continuous (lin a) := by
  unfold lin; fun_prop

theorem exp_lin (a : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    Real.exp (t * lin a x) = ∏ i, Real.exp (t * a i * x i) := by
  rw [lin, Finset.mul_sum, Real.exp_sum]
  congr 1; ext i; ring_nf

theorem integrable_exp_lin (a : ι → ℝ) (t : ℝ) :
    Integrable (fun x => Real.exp (t * lin a x)) (gam ι) := by
  simp_rw [exp_lin]
  exact Integrable.fintype_prod (f := fun i y => Real.exp (t * a i * y))
    fun i => integrable_exp_mul_gaussianReal (t * a i)

theorem integral_exp_lin (a : ι → ℝ) (t : ℝ) :
    ∫ x, Real.exp (t * lin a x) ∂gam ι = Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2) := by
  simp_rw [exp_lin]
  rw [gam, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i y => Real.exp (t * a i * y))]
  have h1 : ∀ i, ∫ y, Real.exp (t * a i * y) ∂gaussianReal 0 1 =
      Real.exp ((t * a i) ^ 2 / 2) := by
    intro i
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * a i)
    simp only [mgf, id, zero_mul, zero_add, NNReal.coe_one, one_mul] at this
    exact this
  simp_rw [h1, ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  congr 1; ext i; ring

theorem integrable_lin (a : ι → ℝ) : Integrable (lin a) (gam ι) := by
  refine Integrable.mono' ((integrable_exp_lin a 1).add (integrable_exp_lin a (-1)))
    (continuous_lin a).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [one_mul, neg_mul, Real.norm_eq_abs, Pi.add_apply]
  rcases le_total 0 (lin a x) with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.add_one_le_exp (lin a x), Real.exp_pos (-lin a x)]
  · rw [abs_of_nonpos h]
    linarith [Real.add_one_le_exp (-lin a x), Real.exp_pos (lin a x)]

theorem cgf_lin (a : ι → ℝ) (t : ℝ) :
    cgf (lin a) (gam ι) t = t ^ 2 * (∑ i, a i ^ 2) / 2 := by
  rw [cgf, mgf, integral_exp_lin, Real.log_exp]

/-- The expected maximum of finitely many centered Gaussian linear functionals. -/
theorem expected_max_lin {β : Type*} (s : Finset β) (hs : s.Nonempty) (hcard : 2 ≤ s.card)
    (A : β → ι → ℝ) {σ : ℝ} (hσ : 0 < σ) (hA : ∀ b ∈ s, ∑ i, A b i ^ 2 ≤ σ ^ 2) :
    ∫ x, s.sup' hs (fun b => lin (A b) x) ∂gam ι ≤ σ * Real.sqrt (2 * Real.log s.card) := by
  refine expected_max_subGaussian hσ hs hcard (fun b _ => (continuous_lin _).measurable)
    (fun b _ => integrable_lin _) (fun b hb t => ?_) (fun b _ t => integrable_exp_lin _ t)
  rw [cgf_lin]
  have := hA b hb
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-- `E |G_i| ≤ 2`. -/
theorem integral_abs_coord_le (i : ι) : ∫ x, |x i| ∂gam ι ≤ 2 := by
  classical
  let A : Bool → ι → ℝ := fun b => if b then Pi.single i 1 else -Pi.single i 1
  have hs : (Finset.univ : Finset Bool).Nonempty := Finset.univ_nonempty
  have h := expected_max_lin (ι := ι) Finset.univ hs (by simp) A (σ := 1) one_pos (fun b _ => by
    cases b <;> simp [A, Pi.single_apply, Finset.sum_ite_eq'])
  have hsup : ∀ x : ι → ℝ, (Finset.univ : Finset Bool).sup' hs (fun b => lin (A b) x) = |x i| := by
    intro x
    have h1 : lin (A true) x = x i := by simp [A, lin, Pi.single_apply]
    have h2 : lin (A false) x = -x i := by simp [A, lin, Pi.single_apply]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b _ => ?_
      cases b
      · rw [h2]; exact neg_le_abs _
      · rw [h1]; exact le_abs_self _
    · rcases le_total 0 (x i) with hx | hx
      · rw [abs_of_nonneg hx, ← h1]; exact Finset.le_sup' (fun b => lin (A b) x) (Finset.mem_univ true)
      · rw [abs_of_nonpos hx, ← h2]
        exact Finset.le_sup' (fun b => lin (A b) x) (Finset.mem_univ false)
  simp_rw [hsup] at h
  refine h.trans ?_
  have hc : ((Finset.univ : Finset Bool).card : ℝ) = 2 := by simp
  rw [hc, one_mul]
  have hl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  calc Real.sqrt (2 * Real.log 2) ≤ Real.sqrt 4 :=
        Real.sqrt_le_sqrt (by linarith [Real.log_pos one_lt_two])
    _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem integrable_abs_coord (i : ι) : Integrable (fun x : ι → ℝ => |x i|) (gam ι) := by
  classical
  have : (fun x : ι → ℝ => x i) = lin (Pi.single i 1) := by
    ext x; simp [lin, Pi.single_apply]
  rw [show (fun x : ι → ℝ => |x i|) = fun x => |(fun x : ι → ℝ => x i) x| from rfl, this]
  exact (integrable_lin _).abs

/-- `E ∑_i |G_i| ≤ 2|ι|`. -/
theorem integral_l1_le : ∫ x, ∑ i, |x i| ∂gam ι ≤ 2 * Fintype.card ι := by
  rw [integral_finsetSum _ fun i _ => integrable_abs_coord i]
  calc ∑ i, ∫ x, |x i| ∂gam ι ≤ ∑ _i : ι, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => integral_abs_coord_le i
    _ = 2 * Fintype.card ι := by simp [mul_comm]

/-! ## The cited premise -/

-- ---- \ref{lem:mixed-sobolev-properties} (cited premise) ----
--> By dual Sudakov minoration \citep[eq.~(3.15), pp.~82--83, 1st ed.]{ledoux1991probability},
/-- **Cited premise** (Ledoux–Talagrand 1991, eq. (3.15), pp. 82–83, 1st ed.: dual Sudakov
minoration). There is a universal `C` such that for every finite-dimensional `ℝ^ι`, every norm `p`
(a seminorm that vanishes only at `0`) and every `ε > 0`, the Euclidean unit ball is covered by a
finite set `T` of `p`-balls of radius `ε` with `ε² log |T| ≤ C² (E p(G))²`, where `G` is standard
Gaussian. -/
def DualSudakov : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (p : Seminorm ℝ (ι → ℝ)), (∀ x, p x = 0 → x = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ T : Finset (ι → ℝ),
      (∀ x : ι → ℝ, ∑ i, x i ^ 2 ≤ 1 → ∃ t ∈ T, p (x - t) ≤ ε) ∧
      ε ^ 2 * Real.log T.card ≤ C ^ 2 * (∫ x, p x ∂gam ι) ^ 2

/-- Dual Sudakov minoration, proved in `SomeBounds.Gaussian.DualSudakov`. -/
theorem dualSudakov_proved : DualSudakov := _root_.DualSudakov.dualSudakov

end MixSob
end SurvivalDynamics

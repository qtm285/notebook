import SomeBounds.Gaussian.ChevetSymm

/-!
# Symmetrization for a countable class (M1d, step 2 of `\ref{lem:bellman-chevet}`)

`integral_iSup_le_of_partial`: for a bounded sequence of measurable functions `F_k`, the
expected supremum `\E\sup_kF_k` is the limit of the expected finite maxima `\E\max_{k≤N}F_k`
(monotone convergence). So a bound on every finite maximum bounds the supremum.

`symmetrization_countable`: the finite-class `symmetrization` passes to a countable class
`\{f_θ\}` enumerated by `e : ℕ → Θ`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace SurvivalDynamics.Chevet
open BanachChevet

/-- The maximum over `Fin (N+1)` is the maximum over `range (N+1)`. -/
theorem supθ_fin_eq (N : ℕ) (h : ℕ → ℝ) :
    supθ (fun j : Fin (N + 1) => h j.val) = (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one h := by
  refine le_antisymm (supθ_le fun j => Finset.le_sup' h (Finset.mem_range.mpr j.isLt)) ?_
  exact Finset.sup'_le _ _ fun k hk =>
    le_supθ (fun j : Fin (N + 1) => h j.val) ⟨k, Finset.mem_range.mp hk⟩

/-- **Monotone convergence for maxima**: if `|F_k| ≤ C` and every finite maximum has
`\E\max_{k≤N}F_k ≤ b`, then `\E\sup_kF_k ≤ b`. -/
theorem integral_iSup_le_of_partial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ} (hFm : ∀ k, Measurable (F k)) {C : ℝ}
    (hC : ∀ k ω, |F k ω| ≤ C) {b : ℝ}
    (hb : ∀ N, ∫ ω, supθ (fun j : Fin (N + 1) => F j ω) ∂μ ≤ b) :
    ∫ ω, ⨆ k, F k ω ∂μ ≤ b := by
  set G : ℕ → Ω → ℝ := fun N ω => partialSups (fun k => F k ω) N with hG
  have hGe : ∀ N ω, G N ω = supθ (fun j : Fin (N + 1) => F j ω) := fun N ω => by
    rw [supθ_fin_eq N (fun k => F k ω)]; exact partialSups_eq_sup'_range _ N
  have hbdd : ∀ ω, BddAbove (Set.range fun k => F k ω) := fun ω =>
    ⟨C, by rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (hC k ω)⟩
  have hGm : ∀ N, Measurable (G N) := fun N => by
    have e : G N = fun ω => supθ (fun j : Fin (N + 1) => F j ω) := funext (hGe N)
    rw [e]; exact measurable_supθ fun j => hFm j
  have hGb : ∀ N ω, |G N ω| ≤ C := fun N ω => by
    rw [hGe, supθ_fin_eq N (fun k => F k ω)]
    obtain ⟨k, -, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one (fun k => F k ω)
    rw [he]; exact hC k ω
  have hGi : ∀ N, Integrable (G N) μ := fun N =>
    Integrable.of_bound (hGm N).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGb N ω)
  have hSm : Measurable fun ω => ⨆ k, F k ω := Measurable.iSup hFm
  have hSb : ∀ ω, |⨆ k, F k ω| ≤ C := fun ω => by
    refine abs_le.mpr ⟨?_, ciSup_le fun k => (le_abs_self _).trans (hC k ω)⟩
    exact (neg_le.mpr ((neg_le_abs _).trans (hC 0 ω))).trans (le_ciSup (hbdd ω) 0) |>.trans' le_rfl
  have hSi : Integrable (fun ω => ⨆ k, F k ω) μ :=
    Integrable.of_bound hSm.aestronglyMeasurable C
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hSb ω)
  have htend : ∀ ω, Tendsto (fun N => G N ω) atTop (𝓝 (⨆ k, F k ω)) := fun ω => by
    have hb' : BddAbove (Set.range fun N => partialSups (fun k => F k ω) N) :=
      ⟨C, by rintro _ ⟨N, rfl⟩; exact partialSups_le _ N C fun k _ => (le_abs_self _).trans (hC k ω)⟩
    have := tendsto_atTop_ciSup (partialSups_monotone (fun k => F k ω)) hb'
    rwa [ciSup_partialSups_eq (hbdd ω)] at this
  refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hGi hSi
    (ae_of_all _ fun ω => partialSups_monotone (fun k => F k ω)) (ae_of_all _ htend)) fun N => ?_
  calc ∫ ω, G N ω ∂μ = ∫ ω, supθ (fun j : Fin (N + 1) => F j ω) ∂μ :=
        integral_congr_ae (ae_of_all _ (hGe N))
    _ ≤ b := hb N

variable {n : ℕ} {Z E Θ : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

omit [MeasurableSpace Z] [CompleteSpace E] in
theorem norm_signed_sum_le (f : Θ → Z → E) {B : ℝ} (hB : ∀ θ z, ‖f θ z‖ ≤ B)
    (ε : Fin n → Bool) (θ : Θ) (z : Fin n → Z) : ‖∑ i, sgnB (ε i) • f θ (z i)‖ ≤ n * B := by
  calc ‖∑ i, sgnB (ε i) • f θ (z i)‖ ≤ ∑ i, ‖sgnB (ε i) • f θ (z i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        have : ‖sgnB (ε i)‖ = 1 := by cases ε i <;> simp [sgnB]
        rw [this, one_mul]; exact hB θ _
    _ = n * B := by simp

omit [CompleteSpace E] in
theorem norm_centered_sum_le (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)] (f : Θ → Z → E)
    {B : ℝ}
    (hB : ∀ θ z, ‖f θ z‖ ≤ B) (θ : Θ) (z : Fin n → Z) :
    ‖∑ i, (f θ (z i) - ∫ x, f θ x ∂P i)‖ ≤ n * (2 * B) := by
  have hm : ∀ i, ‖∫ x, f θ x ∂P i‖ ≤ B := fun i => by
    calc ‖∫ x, f θ x ∂P i‖ ≤ B * ((P i) Set.univ).toReal :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall (hB θ))
      _ = B := by simp
  calc ‖∑ i, (f θ (z i) - ∫ x, f θ x ∂P i)‖ ≤ ∑ i, ‖f θ (z i) - ∫ x, f θ x ∂P i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, 2 * B := Finset.sum_le_sum fun i _ => by
        linarith [norm_sub_le (f θ (z i)) (∫ x, f θ x ∂P i), hB θ (z i), hm i]
    _ = n * (2 * B) := by simp

-- ---- \ref{lem:bellman-chevet} (proof, symmetrization over a countable class) ----
/-- **Symmetrization for a countable class** `\{f_{e(k)}\}`:
`\E\sup_θ‖∑_i(f_θ(z_i) - P_if_θ)‖ ≤ 2\,\E_ε\E\sup_θ‖∑_iε_if_θ(z_i)‖`. -/
theorem symmetrization_countable (P : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (P i)] (e : ℕ → Θ)
    (f : Θ → Z → E) (hf : ∀ θ, StronglyMeasurable (f θ)) {B : ℝ} (hB : ∀ θ z, ‖f θ z‖ ≤ B) :
    ∫ z, ⨆ k, ‖∑ i, (f (e k) (z i) - ∫ x, f (e k) x ∂P i)‖ ∂(Measure.pi P) ≤
      2 * (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
        ∫ z, ⨆ k, ‖∑ i, sgnB (ε i) • f (e k) (z i)‖ ∂(Measure.pi P)) := by
  set πP := Measure.pi P
  have hcoord : ∀ θ (i : Fin n), StronglyMeasurable fun z : Fin n → Z => f θ (z i) := fun θ i =>
    (hf θ).comp_measurable (measurable_pi_apply i)
  have hSm : ∀ (ε : Fin n → Bool) k,
      Measurable fun z : Fin n → Z => ‖∑ i, sgnB (ε i) • f (e k) (z i)‖ := fun ε k =>
    measurable_norm_sum fun i => (hcoord (e k) i).const_smul _
  have hbdd : ∀ (ε : Fin n → Bool) (z : Fin n → Z),
      BddAbove (Set.range fun k => ‖∑ i, sgnB (ε i) • f (e k) (z i)‖) := fun ε z =>
    ⟨n * B, by rintro _ ⟨k, rfl⟩; exact norm_signed_sum_le f hB ε (e k) z⟩
  refine integral_iSup_le_of_partial (C := n * (2 * B))
    (fun k => measurable_norm_sum fun i => (hcoord (e k) i).sub stronglyMeasurable_const)
    (fun k z => (abs_of_nonneg (norm_nonneg _)).le.trans (norm_centered_sum_le P f hB (e k) z))
    fun N => ?_
  have hsym := symmetrization (n := n) (Θ := Fin (N + 1)) P (fun j => f (e j.val)) (fun j => hf _)
    (fun j => hB _)
  have hle : ∀ ε : Fin n → Bool,
      ∫ z, supθ (fun j : Fin (N + 1) => ‖∑ i, sgnB (ε i) • f (e j.val) (z i)‖) ∂πP ≤
        ∫ z, ⨆ k, ‖∑ i, sgnB (ε i) • f (e k) (z i)‖ ∂πP := fun ε => by
    have hi1 : Integrable (fun z => supθ (fun j : Fin (N + 1) => ‖∑ i, sgnB (ε i) • f (e j.val) (z i)‖)) πP := by
      have hm : Measurable (fun z : Fin n → Z => supθ (fun j : Fin (N + 1) => ‖∑ i, sgnB (ε i) • f (e j.val) (z i)‖)) :=
        measurable_supθ (Θ := Fin (N + 1)) (α := Fin n → Z)
          (g := fun (j : Fin (N + 1)) (z : Fin n → Z) => ‖∑ i, sgnB (ε i) • f (e j.val) (z i)‖)
          fun j => hSm ε j.val
      refine Integrable.of_bound hm.aestronglyMeasurable (n * B)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (supθ_nonneg fun _ => norm_nonneg _)]
      exact supθ_le fun j => norm_signed_sum_le f hB ε _ z
    have hi2 : Integrable (fun z => ⨆ k, ‖∑ i, sgnB (ε i) • f (e k) (z i)‖) πP := by
      refine Integrable.of_bound (Measurable.iSup (hSm ε)).aestronglyMeasurable (n * B)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (le_ciSup (hbdd ε z) 0))]
      exact ciSup_le fun k => norm_signed_sum_le f hB ε (e k) z
    exact MeasureTheory.integral_mono hi1 hi2 fun z =>
      supθ_le fun j => le_ciSup (hbdd ε z) j.val
  refine hsym.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun ε _ => hle ε) (by positivity)) (by norm_num))

end SurvivalDynamics.Chevet

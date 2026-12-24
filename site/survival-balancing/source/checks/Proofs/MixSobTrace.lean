import MixSobCov

/-!
# The trace bound: `∫_{[0,1]^D} ⟪(Σ_{0,D} + η)^{-1} k_x, k_x⟫ dx ≤ effDim η`

The left side is the integral form of `tr{Σ(Σ + η)^{-1}}` that the core's `d_η` uses. The right side
is MixSob Part 3's `effDim`, a supremum over finite orthonormal families. No operator square root is
used.

* `U N` is the span of the Fourier generators `reRep k`, `imRep k` with `k ∈ [-N, N]^D`, with
  `P_N` the orthogonal projection onto it.
* For each `N`, `∫⟪B k_x, P_N k_x⟫ = ∑_j ⟪A b_j, b_j⟫ ≤ effDim`, where `B = (Σ + η)^{-1}`,
  `A = ΣB`, and `b_j` is an orthonormal basis of `U N` (`integral_proj_le`).
* `⋃_N U N` is dense, because the coordinates `a_k` separate points (`norm_toPerp`). So
  `P_N k_x → k_x` (`proj_tendsto`).
* The integrand is dominated by `‖B‖ ‖k_x‖² = ‖B‖ ∑_k w_k^{-1}` (`norm_kH`, a constant), and the cube
  has finite volume. Dominated convergence finishes the proof.
-/

open MeasureTheory Filter Topology Set InnerProductSpace Classical
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)] (D : ℕ) {η : ℝ} (hη : 0 < η)

/-- `B = (Σ + η)^{-1}`. -/
abbrev Bop : Hmix s D →L[ℝ] Hmix s D := ((shiftEquiv s D hη).symm : Hmix s D →L[ℝ] Hmix s D)

theorem Bop_symm (u v : Hmix s D) : ⟪Bop s D hη u, v⟫_ℝ = ⟪u, Bop s D hη v⟫_ℝ := by
  have hS : ∀ x y : Hmix s D, ⟪shiftEquiv s D hη x, y⟫_ℝ = ⟪x, shiftEquiv s D hη y⟫_ℝ := by
    intro x y
    rw [shiftEquiv_apply, shiftEquiv_apply, inner_add_left, inner_add_right, Sig_symm,
      real_inner_smul_left, real_inner_smul_right]
  obtain ⟨y, rfl⟩ := (shiftEquiv s D hη).surjective u
  obtain ⟨w, rfl⟩ := (shiftEquiv s D hη).surjective v
  show ⟪(shiftEquiv s D hη).symm (shiftEquiv s D hη y), _⟫_ℝ =
    ⟪_, (shiftEquiv s D hη).symm (shiftEquiv s D hη w)⟫_ℝ
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact (hS y w).symm

/-- The frequency box `[-N, N]^D`. -/
def fbox (N : ℕ) : Finset (Fin D → ℤ) := Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))

/-- `U N = span{reRep k, imRep k : k ∈ [-N, N]^D}`. -/
def Ubox (N : ℕ) : Submodule ℝ (Hmix s D) := Submodule.span ℝ (gens s D (fbox D N) : Set (Hmix s D))

instance (N : ℕ) : FiniteDimensional ℝ (Ubox s D N) := FiniteDimensional.span_finset ℝ _

theorem fbox_mono : Monotone (fbox D) := fun N M h k hk => by
  simp only [fbox, Finset.mem_Icc] at hk ⊢
  have h' : (N : ℤ) ≤ M := by exact_mod_cast h
  exact ⟨fun i => by have := hk.1 i; simp only at this ⊢; omega,
    fun i => by have := hk.2 i; simp only at this ⊢; omega⟩

theorem Ubox_mono : Monotone (Ubox s D) := fun N M h => Submodule.span_mono fun v hv => by
  simp only [gens, Finset.coe_union, Finset.coe_image, mem_union, mem_image,
    Finset.mem_coe] at hv ⊢
  rcases hv with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact Or.inl ⟨k, fbox_mono D h hk, rfl⟩
  · exact Or.inr ⟨k, fbox_mono D h hk, rfl⟩

theorem mem_fbox (k : Fin D → ℤ) : ∃ N, k ∈ fbox D N := by
  refine ⟨Finset.univ.sup fun i => (k i).natAbs, ?_⟩
  simp only [fbox, Finset.mem_Icc]
  have h : ∀ i, ((k i).natAbs : ℤ) ≤ ((Finset.univ.sup fun i => (k i).natAbs : ℕ) : ℤ) := fun i => by
    exact_mod_cast Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i)
  have ha : ∀ i, -((k i).natAbs : ℤ) ≤ k i ∧ k i ≤ (k i).natAbs := fun i =>
    abs_le.mp (le_of_eq (Int.abs_eq_natAbs (k i)))
  exact ⟨fun i => by have := h i; have := ha i; simp only; omega,
    fun i => by have := h i; have := ha i; simp only; omega⟩

/-- **The boxes are dense**: `(⨆_N U N)ᗮ = ⊥`, since the coordinates separate points. -/
theorem iSup_Ubox_orthogonal : (⨆ N, Ubox s D N)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hc : ∀ k, coord s D k g = 0 := fun k => by
    obtain ⟨N, hN⟩ := mem_fbox D k
    have hmem : ∀ v ∈ gens s D (fbox D N), ⟪v, g⟫_ℝ = 0 := fun v hv => by
      have hvU : v ∈ ⨆ N, Ubox s D N := Submodule.mem_iSup_of_mem N
        (Submodule.subset_span (Finset.mem_coe.mpr hv) : v ∈ Ubox s D N)
      exact Submodule.inner_right_of_mem_orthogonal hvU hg
    exact coord_eq_zero_of_perp s D hmem k hN
  have h0 : (toPerp s g : realSub D) = 0 := by
    ext k
    have := hc k
    rw [coord_apply] at this
    simpa using this
  rw [← norm_eq_zero, ← norm_toPerp]
  have : toPerp s g = 0 := Subtype.ext h0
  rw [this, norm_zero]

/-- **`P_N u → u`.** -/
theorem proj_tendsto (u : Hmix s D) :
    Tendsto (fun N => (Ubox s D N).starProjection u) atTop (𝓝 u) := by
  have hcl : (⨆ N, Ubox s D N).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr (iSup_Ubox_orthogonal s D)
  have h := Submodule.starProjection_tendsto_closure_iSup (Ubox s D) (Ubox_mono s D) u
  have hu : (⨆ N, Ubox s D N).topologicalClosure.starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [hcl]; trivial)
  rwa [hu] at h

/-- **Each projected integral is an orthonormal-family sum, so at most `effDim`.** -/
theorem integral_proj_le (N : ℕ) (hfin : effDim s D hη ≠ ⊤) :
    ∫ x in cube D, ⟪Bop s D hη (kH s x), (Ubox s D N).starProjection (kH s x)⟫_ℝ ≤
      (effDim s D hη).toReal := by
  set U := Ubox s D N
  set b := stdOrthonormalBasis ℝ U
  have hfix : ∀ y ∈ U, U.starProjection y = y := fun y hy => Submodule.starProjection_eq_self_iff.mpr hy
  have hpt : ∀ x ∈ cube D, ⟪Bop s D hη (kH s x), U.starProjection (kH s x)⟫_ℝ =
      ∑ j, evalH s (Bop s D hη (b j)) x * evalH s (b j) x := by
    intro x hx
    have e := b.sum_inner_mul_inner (U.orthogonalProjectionOnto (Bop s D hη (kH s x)))
      (U.orthogonalProjectionOnto (kH s x))
    have e1 : ∀ y : Hmix s D, ∀ j, ⟪U.orthogonalProjectionOnto y, b j⟫_ℝ = ⟪y, (b j : Hmix s D)⟫_ℝ :=
      fun y j => by
        rw [Submodule.coe_inner, ← Submodule.starProjection_apply,
          Submodule.inner_starProjection_left_eq_right, hfix _ (b j).2]
    have e2 : ⟪U.orthogonalProjectionOnto (Bop s D hη (kH s x)), U.orthogonalProjectionOnto (kH s x)⟫_ℝ =
        ⟪Bop s D hη (kH s x), U.starProjection (kH s x)⟫_ℝ := by
      rw [Submodule.coe_inner, ← Submodule.starProjection_apply, ← Submodule.starProjection_apply,
        Submodule.inner_starProjection_left_eq_right, hfix _ (Submodule.starProjection_apply U _ ▸
          (U.orthogonalProjectionOnto (kH s x)).2)]
    rw [← e2, ← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e1, real_inner_comm (U.orthogonalProjectionOnto (kH s x)) (b j), e1, Bop_symm, real_inner_comm, inner_kH s hx,
      real_inner_comm, inner_kH s hx]

  have hint : ∀ j, IntegrableOn (fun x => evalH s (Bop s D hη (b j)) x * evalH s (b j) x)
      (cube D) := fun j => integrableOn_cube s D _ _
  rw [setIntegral_congr_fun measurableSet_cube hpt, integral_finsetSum _ fun j _ => hint j]
  have hj : ∀ j, ∫ x in cube D, evalH s (Bop s D hη (b j)) x * evalH s (b j) x =
      ⟪Aop s D hη (b j), (b j : Hmix s D)⟫_ℝ := fun j => by
    rw [Aop, ContinuousLinearMap.comp_apply, inner_Sig]; rfl
  simp only [hj]
  have hon : Orthonormal ℝ fun j => (b j : Hmix s D) := b.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  have hle : ENNReal.ofReal (∑ j, ⟪Aop s D hη (b j), (b j : Hmix s D)⟫_ℝ) ≤ effDim s D hη :=
    le_iSup_of_le (Module.finrank ℝ U) <| le_iSup_of_le (fun j => (b j : Hmix s D)) <|
      le_iSup_of_le hon le_rfl
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> effective dimension $\operatorname{tr}\{\Sigma_{0,D}(\Sigma_{0,D} + \eta I)^{-1}\}$
/-- **The trace bound**: `∫_{[0,1]^D} ⟪(Σ + η)^{-1} k_x, k_x⟫ dx ≤ effDim η`. -/
theorem integral_resolvent_le (hfin : effDim s D hη ≠ ⊤) :
    ∫ x in cube D, ⟪Bop s D hη (kH s x), kH s x⟫_ℝ ≤ (effDim s D hη).toReal := by
  have : IsFiniteMeasure (volume.restrict (cube D)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_cube (D := D)).measure_lt_top⟩
  set κ2 := ∑' k : Fin D → ℤ, (mixWeight s k)⁻¹
  have hcont : ∀ N, Continuous fun x => ⟪Bop s D hη (kH s x), (Ubox s D N).starProjection (kH s x)⟫_ℝ :=
    fun N => ((Bop s D hη).continuous.comp (continuous_kH s)).inner
      ((Ubox s D N).starProjection.continuous.comp (continuous_kH s))
  have hlim : Tendsto (fun N => ∫ x in cube D,
      ⟪Bop s D hη (kH s x), (Ubox s D N).starProjection (kH s x)⟫_ℝ) atTop
      (𝓝 (∫ x in cube D, ⟪Bop s D hη (kH s x), kH s x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖Bop s D hη‖ * κ2)
      (fun N => (hcont N).aestronglyMeasurable) (integrable_const _) (fun N => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_cube).mpr (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_eq_abs]
      have hk : ‖kH s x‖ ^ 2 = κ2 := by
        rw [norm_kH s hx, Real.sq_sqrt (tsum_nonneg fun k => inv_nonneg.mpr (mixWeight_pos s k).le)]
      calc |⟪Bop s D hη (kH s x), (Ubox s D N).starProjection (kH s x)⟫_ℝ|
          ≤ ‖Bop s D hη (kH s x)‖ * ‖(Ubox s D N).starProjection (kH s x)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖Bop s D hη‖ * ‖kH s x‖) * ‖kH s x‖ :=
            mul_le_mul ((Bop s D hη).le_opNorm _) (Submodule.norm_starProjection_apply_le _ _)
              (norm_nonneg _) (by positivity)
        _ = ‖Bop s D hη‖ * κ2 := by rw [mul_assoc, ← sq, hk]
    · exact Eventually.of_forall fun x =>
        tendsto_const_nhds.inner (proj_tendsto s D (kH s x))
  exact le_of_tendsto' hlim fun N => integral_proj_le s D hη N hfin

end MixSob
end SurvivalDynamics

import CoreOffset

/-!
# `\ref{lem:bellman-ridge-deficit}`: exact ridge projection deficit (M1a)

Hilbert clause. `J : \mathcal A → L_2(m)` is the inclusion, written here as a bounded linear map
into a real Hilbert space `H`. `Σ = J^*J` and `C = Σ + η_{\mathcal A} I`. `‖C^{-1/2}u‖²` is written
`⟪u, C^{-1}u⟫`, with `C^{-1}` from Lax–Milgram. `L_\P h = J^*b` for `b = \mathcal B h`, by
`\ref{lem:bellman-telescoping}`(3).

* `ridge_deficit` is the identity (first display).
* `ridge_dual_bound` is the bound `‖C^{-1/2}L_\P h‖² ≤ max{C_χ, 1}‖L_\P h‖²_{P,w,*}`. Here
  `‖δ‖²_{P,w} = ⟪W Jδ, Jδ⟫ + η_{\mathcal A}‖δ‖²` with a weight operator `W ≤ C_χ`, and
  `‖u‖_{P,w,*} ≤ M` is stated as `⟪δ, u⟫ ≤ M ‖δ‖_{P,w}` for all `δ`.

The (A1) sentence is proved with `\ref{lem:bellman-sandwich}`, in `CoreSandwich`.
Narrower: Hilbert/RKHS instance used by the theorems. The Besov sentence is not formalized; no
in-scope theorem uses it.
-/

open Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace SurvivalDynamics

variable {𝒜 H : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `C = J^*J + η I`. -/
def ridgeOp (J : 𝒜 →L[ℝ] H) (η : ℝ) : 𝒜 →L[ℝ] 𝒜 :=
  (ContinuousLinearMap.adjoint J).comp J + η • ContinuousLinearMap.id ℝ 𝒜

theorem inner_ridgeOp (J : 𝒜 →L[ℝ] H) (η : ℝ) (v w : 𝒜) :
    ⟪ridgeOp J η v, w⟫ = ⟪J v, J w⟫ + η * ⟪v, w⟫ := by
  simp only [ridgeOp, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real]

theorem ridge_coercive (J : 𝒜 →L[ℝ] H) {η : ℝ} (hη : 0 < η) :
    IsCoercive ((innerSL ℝ).comp (ridgeOp J η)) := by
  refine ⟨η, hη, fun u => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_ridgeOp,
    real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖J u‖]

/-- `C^{-1}`. -/
def ridgeInv (J : 𝒜 →L[ℝ] H) {η : ℝ} (hη : 0 < η) : 𝒜 ≃L[ℝ] 𝒜 :=
  ((ridge_coercive J hη).continuousLinearEquivOfBilin).symm

theorem ridgeOp_ridgeInv (J : 𝒜 →L[ℝ] H) {η : ℝ} (hη : 0 < η) (u : 𝒜) (w : 𝒜) :
    ⟪J (ridgeInv J hη u), J w⟫ + η * ⟪ridgeInv J hη u, w⟫ = ⟪u, w⟫ := by
  have := (ridge_coercive J hη).continuousLinearEquivOfBilin_apply (ridgeInv J hη u) w
  simp only [ridgeInv, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_ridgeOp] at this
  exact this.symm

-- ---- \ref{lem:bellman-ridge-deficit} ----
--> In a Hilbert space $\Gamma$ with $J_\Gamma(\gamma) = \frac{\eta_\Gamma}{2}\|\gamma\|_\Gamma^2$
--> ($c_\Gamma = 1$), every $h \in \mathcal{S}$ with $b = \mathcal{B}h \in L_2(m)$ satisfies
--> \|b\|_m^2 - \|C^{-1/2}L_{\P}h\|_\Gamma^2
-->   = \inf_{v \in \Gamma}\bigl\{\|b - Jv\|_m^2 + \eta_\Gamma\|v\|_\Gamma^2\bigr\}
-->   =: e_{\eta_\Gamma}(b)^2,
/-- **`\ref{lem:bellman-ridge-deficit}`**, the identity. With `u = L_\P h = J^*b`, the infimum is
attained at `v = C^{-1}u`, and its value is `‖b‖² - ⟪u, C^{-1}u⟫`. -/
theorem ridge_deficit (J : 𝒜 →L[ℝ] H) {η : ℝ} (hη : 0 < η) (b : H) :
    let u := ContinuousLinearMap.adjoint J b
    IsLeast (range fun v : 𝒜 => ‖b - J v‖ ^ 2 + η * ‖v‖ ^ 2) (‖b‖ ^ 2 - ⟪u, ridgeInv J hη u⟫) := by
  intro u
  set v := ridgeInv J hη u
  have hv : ∀ w, ⟪J v, J w⟫ + η * ⟪v, w⟫ = ⟪b, J w⟫ := fun w => by
    rw [ridgeOp_ridgeInv, ContinuousLinearMap.adjoint_inner_left]
  have expand : ∀ v' : 𝒜, ‖b - J v'‖ ^ 2 + η * ‖v'‖ ^ 2 =
      ‖b‖ ^ 2 - 2 * ⟪b, J v'⟫ + (‖J v'‖ ^ 2 + η * ‖v'‖ ^ 2) := fun v' => by
    rw [@norm_sub_sq_real]; ring
  have hval : ⟪u, v⟫ = ⟪b, J v⟫ := ContinuousLinearMap.adjoint_inner_left J v b
  refine ⟨⟨v, ?_⟩, ?_⟩
  · simp only
    rw [expand, hval]
    have := hv v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    linarith
  · rintro _ ⟨v', rfl⟩
    simp only
    rw [expand, hval]
    -- `f(v') - f(v) = ‖J(v'-v)‖² + η‖v'-v‖² ≥ 0`.
    have h1 := hv v'
    have h2 := hv v
    have q : 0 ≤ ‖J (v' - v)‖ ^ 2 + η * ‖v' - v‖ ^ 2 := by positivity
    rw [map_sub, @norm_sub_sq_real, @norm_sub_sq_real] at q
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
    have e1 : ⟪J v', J v⟫ = ⟪J v, J v'⟫ := real_inner_comm _ _
    have e2 : ⟪v', v⟫ = ⟪v, v'⟫ := real_inner_comm _ _
    nlinarith

--> and $\|C^{-1/2}L_{\P}h\|_\Gamma^2 \le \max\{C_\chi, 1\}\,\|L_{\P}h\|_{P,w,*}^2$.
/-- **`\ref{lem:bellman-ridge-deficit}`**, the dual-norm bound. `W` is the curvature weight
`w_0 = \ddot χ(\tilde γ) ≤ C_χ` acting on `H = L_2(m)`, and `M` bounds `‖u‖_{P,w,*}`. -/
theorem ridge_dual_bound (J : 𝒜 →L[ℝ] H) {η : ℝ} (hη : 0 < η) (W : H →L[ℝ] H) {Cχ : ℝ}
    (hW : ∀ x, ⟪W x, x⟫ ≤ Cχ * ‖x‖ ^ 2) (u : 𝒜) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ δ : 𝒜, ⟪δ, u⟫ ≤ M * Real.sqrt (⟪W (J δ), J δ⟫ + η * ‖δ‖ ^ 2)) :
    ⟪u, ridgeInv J hη u⟫ ≤ max Cχ 1 * M ^ 2 := by
  set v := ridgeInv J hη u
  have hQ : ⟪u, v⟫ = ‖J v‖ ^ 2 + η * ‖v‖ ^ 2 := by
    have := ridgeOp_ridgeInv J hη u v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact this.symm
  set Q := ⟪u, v⟫
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hmax : 0 < max Cχ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnorm : ⟪W (J v), J v⟫ + η * ‖v‖ ^ 2 ≤ max Cχ 1 * Q := by
    rw [hQ]
    have h1 := hW (J v)
    have h2 : Cχ * ‖J v‖ ^ 2 ≤ max Cχ 1 * ‖J v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h3 : η * ‖v‖ ^ 2 ≤ max Cχ 1 * (η * ‖v‖ ^ 2) :=
      le_mul_of_one_le_left (by positivity) (le_max_right _ _)
    nlinarith
  have hb := hM v
  rw [real_inner_comm] at hb
  have hs : Real.sqrt (⟪W (J v), J v⟫ + η * ‖v‖ ^ 2) ≤ Real.sqrt (max Cχ 1 * Q) :=
    Real.sqrt_le_sqrt hnorm
  have : Q ≤ M * Real.sqrt (max Cχ 1 * Q) := hb.trans (mul_le_mul_of_nonneg_left hs hM0)
  rcases hQ0.lt_or_eq with hpos | hzero
  · have hsq : Q ^ 2 ≤ M ^ 2 * (max Cχ 1 * Q) := by
      have := pow_le_pow_left₀ hQ0 this 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
    nlinarith
  · rw [← hzero]; positivity

end SurvivalDynamics

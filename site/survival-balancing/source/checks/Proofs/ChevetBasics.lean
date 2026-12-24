import VisitAdjoint

/-!
# `\ref{lem:bellman-chevet}` at visits: deterministic pieces (M1d)

* `snapshot_identity`: the single-slot snapshot. With `U` uniform on `\{0,…,K-1\}`,
  `⟨δ, Λ_O(h)⟩ = \E_U[F_δ(O,U)H_h(O,U)]`, where `F_δ = R_{U+1}δ_U(X_U)` and
  `H_h = KR_{U+1}\{h_U(X_U) - h_{U+1}(X_{U+1})\}` (`R_{t+1} = I_t`). At visits `\E_U` is `\frac1K∑_t`.
* `sup_inner_ball`: in a real inner-product space, `\sup_{‖δ‖ ≤ 1}⟨δ, v⟩ = ‖v‖`, attained at
  `δ = v/‖v‖`. This is the `δ`-supremum of `Z_n` in closed form.
-/

open MeasureTheory

noncomputable section

namespace SurvivalDynamics

variable {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- `F_δ(O,t) = I_tδ_t(X_t)`. -/
def snapF (δ : VisitFn k d) (r : Obs k d) (t : Fin (k + 1)) : ℝ := ind (regB r t) * δ t (r.1 t)

/-- `H_h(O,t) = KI_t\{h_t(X_t) - h_{t+1}(X_{t+1})\}`. -/
def snapH (h : VisitFn k d) (r : Obs k d) (t : Fin (k + 1)) : ℝ :=
  ((k : ℝ) + 1) * ind (regB r t) * (h t (r.1 t) - nextVal h r t)

-- ---- \ref{lem:bellman-chevet} (proof, single-slot snapshot) ----
--> At discrete visits, draw $U_i \in \{0, \dots, K-1\}$ uniformly and independently across $i$ so $\inner{\delta}{\Lambda_{O_i}(h)} = \E_{U_i}[F_\delta(O_i, U_i) H_h(O_i, U_i)]$ with $F_\delta = R_{U+1}\delta_U(X_{[0,U]})$ and $H_h = K R_{U+1}\{h_U(X_{[0,U]}) - h_{U+1}(X_{[0,U+1]})\}$.
/-- **The single-slot snapshot identity**: `⟨δ, Λ_O(h)⟩ = \frac1K∑_tF_δ(O,t)H_h(O,t)`. -/
theorem snapshot_identity (δ h : VisitFn k d) (r : Obs k d) :
    lamTerm δ h r = ((k : ℝ) + 1)⁻¹ * ∑ t, snapF δ r t * snapH h r t := by
  have hK : ((k : ℝ) + 1) ≠ 0 := by positivity
  unfold lamTerm snapF snapH
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hi : ind (regB r t) * ind (regB r t) = ind (regB r t) := by
    unfold ind; split_ifs <;> simp
  calc δ t (r.1 t) * ind (regB r t) * (h t (r.1 t) - nextVal h r t)
      = ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) *
          ((ind (regB r t) * ind (regB r t)) * δ t (r.1 t) * (h t (r.1 t) - nextVal h r t)) := by
        rw [inv_mul_cancel₀ hK, hi]; ring
    _ = _ := by ring

-- ---- \ref{lem:bellman-chevet} (proof, Hilbert dual norm) ----
--> $\sup_{\delta \in \mathcal{G}} |n^{-1}\sum_{i=1}^n g_i F_\delta(i) H_h(i)| = n^{-1/2}\|G(h)\|_\Gamma$.
/-- **`\sup_{‖δ‖ ≤ 1}⟨δ, v⟩ = ‖v‖`** in a real inner-product space. -/
theorem sup_inner_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    sSup ((fun δ : E => inner ℝ δ v) '' Metric.closedBall 0 1) = ‖v‖ := by
  have hub : ∀ y ∈ (fun δ : E => inner ℝ δ v) '' Metric.closedBall 0 1, y ≤ ‖v‖ := by
    rintro _ ⟨δ, hδ, rfl⟩
    rw [mem_closedBall_zero_iff] at hδ
    calc inner ℝ δ v ≤ ‖δ‖ * ‖v‖ := real_inner_le_norm δ v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  refine le_antisymm (csSup_le ⟨_, 0, by simp, rfl⟩ hub) ?_
  by_cases hv : v = 0
  · subst hv
    rw [norm_zero]
    exact le_csSup ⟨0, by rintro _ ⟨δ, _, rfl⟩; simp⟩ ⟨0, by simp, by simp⟩
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine le_csSup ⟨‖v‖, hub⟩ ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · show inner ℝ (‖v‖⁻¹ • v) v = ‖v‖
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp

end SurvivalDynamics

import VisitRiesz

/-!
# `\ref{lem:bellman-telescoping}`(3) at discrete visits: the Feynman–Kac adjoint (M1b)

At visits (`\ref{sec:bellman-visits}`, App. F), `ν = \frac1K∑_t δ_{t+1}`, `R_{t+1} = I_t`, and
`m = \frac1K ∑_t δ_t ⊗ m_t` with `m_t(dx) = \P(I_t = 1, X_t ∈ dx)`. So
`⟨Jγ, b⟩_m = \frac1K ∑_t ∫_{\{I_t = 1\}} γ_t(X_t) b_t(X_t)\,d\P`.

* `lamTerm γ h` is `⟨γ, Λ_O(h)⟩ = ∑_t γ_t(X_t) I_t \{h_t(X_t) - h_{t+1}(X_{t+1})\}`, `h_K ≡ 0`;
  `imbalanceTerm γ h = h_0(X_0) - lamTerm γ h` holds by definition.
* `Bop T h` is `(\mathcal B h)_t = K\{h_t - \mathcal T_t h_{t+1}\}`, `(\mathcal B h)_{K-1} = K h_{K-1}`.
* `feynman_kac_adjoint`: `\P⟨γ, Λ_O(h)⟩ = ⟨Jγ, \mathcal B h⟩_m`.
* `bop_backward`, `bop_injective`: the backward recursion `h_t = \frac1K(\mathcal Bh)_t + \mathcal T_t h_{t+1}`
  inverts `\mathcal B`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace SurvivalDynamics

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- A transition-operator family `\mathcal T_t`, `t < K-1`. -/
abbrev TransOp (k : ℕ) (d : Fin (k + 1) → ℕ) :=
  (t : Fin (k + 1)) → (ht : t.val + 1 < k + 1) →
    ((Fin (d ⟨t.val + 1, ht⟩) → ℝ) → ℝ) → (Fin (d t) → ℝ) → ℝ

/-- `(\mathcal T_t h_{t+1})`, with `h_K ≡ 0`. -/
def nextT (T : TransOp k d) (h : VisitFn k d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) : ℝ :=
  if ht : t.val + 1 < k + 1 then T t ht (h ⟨t.val + 1, ht⟩) x else 0

/-- `(\mathcal B h)_t = K\{h_t - \mathcal T_t h_{t+1}\}`, `K = k + 1`. -/
def Bop (T : TransOp k d) (h : VisitFn k d) : VisitFn k d :=
  fun t x => ((k : ℝ) + 1) * (h t x - nextT T h t x)

/-- `⟨γ, Λ_O(h)⟩` at visits. -/
def lamTerm (γ h : VisitFn k d) (r : Obs k d) : ℝ :=
  ∑ t, γ t (r.1 t) * ind (regB r t) * (h t (r.1 t) - nextVal h r t)

theorem imbalanceTerm_eq (γ h : VisitFn k d) (r : Obs k d) :
    imbalanceTerm γ h r = h 0 (r.1 0) - lamTerm γ h r := rfl

/-- `⟨Jγ, b⟩_m = \frac1K ∑_t ∫ γ_t b_t\,dm_t`. -/
def mInner {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω) (γ b : VisitFn k d) : ℝ :=
  ((k : ℝ) + 1)⁻¹ * ∑ t, ∫ ω in {ω | M.I t ω}, γ t (M.X t ω) * b t (M.X t ω) ∂M.P

namespace VisitModel

variable {Ω : Type} [MeasurableSpace Ω]

theorem ind_regB_obs_I (M : VisitModel k d Ω) (ω : Ω) (t : Fin (k + 1)) :
    ind (regB (M.obs ω) t) = if M.I t ω then (1 : ℝ) else 0 := by
  by_cases hI : M.I t ω
  · have : regB (M.obs ω) t = true := by unfold regB; exact decide_eq_true hI
    simp [this, ind, hI]
  · have : regB (M.obs ω) t = false := by unfold regB; exact decide_eq_false hI
    simp [this, ind, hI]

end VisitModel

open VisitModel in
-- ---- \ref{lem:bellman-telescoping} (Part 3, at visits) ----
--> \item \emph{(Feynman--Kac adjoint representation.)} Under $\P$, $\inner{\gamma}{L_{\P}h} = \inner{J\gamma}{\mathcal{B}h}_m$, where
--> $(\mathcal{B}h)_t = K\{h_t - \E^\star[h_{t+1} \mid \mathcal{F}_{t,\mathrm{pre}}]\}$ is inverted by $h_t = \E^\star\bigl[\frac{1}{K}\sum_{j=t}^{K-1}(\mathcal{B}h)_j \mid \mathcal{F}_{t,\mathrm{pre}}\bigr]$ at visits,
-- (`1e6277d` wrote `K\{h_t(x) - (\mathcal T_th_{t+1})(x)\}`; at visits `X_t` is the full history, and with matched
-- transitions `(\mathcal T_th_{t+1})(X_t)` is a version of `\E^⋆[h_{t+1} | \mathcal F_{t,pre}]`; see `bop_inverse_condExp`.)
/-- **`\ref{lem:bellman-telescoping}`(3)** at visits, the adjoint identity
`⟨γ, L_\P h⟩ = \P⟨γ, Λ_O(h)⟩ = ⟨Jγ, \mathcal Bh⟩_m`. `T` satisfies the transition identity of
`VisitConditions`(iii) at `h_{t+1}`; `γ`, `h`, `T_t h_{t+1}` are measurable and bounded along the path. -/
theorem feynman_kac_adjoint {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω) (T : TransOp k d) {γ h : VisitFn k d}
    (hγm : ∀ t, Measurable (γ t)) {Cγ : ℝ} (hγb : ∀ t ω, |γ t (M.X t ω)| ≤ Cγ)
    (hhm : ∀ t, Measurable (h t)) {Ch : ℝ} (hhb : ∀ t ω, |h t (M.X t ω)| ≤ Ch)
    (hTm : ∀ t ht, Measurable (T t ht (h ⟨t.val + 1, ht⟩))) {CT : ℝ}
    (hTb : ∀ t ht ω, |T t ht (h ⟨t.val + 1, ht⟩) (M.X t ω)| ≤ CT)
    (hT : ∀ t ht (B : Set (Fin (d t) → ℝ)), MeasurableSet B →
      ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) ∂M.P =
        ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, T t ht (h ⟨t.val + 1, ht⟩) (M.X t ω) ∂M.P) :
    ∫ ω, lamTerm γ h (M.obs ω) ∂M.P = mInner M γ (Bop T h) := by
  have := M.prob
  set iI : Fin (k + 1) → Ω → ℝ := fun t ω => if M.I t ω then (1 : ℝ) else 0 with hiI
  set nv : Fin (k + 1) → Ω → ℝ := fun t ω => nextVal h (M.obs ω) t with hnv
  have hpt : (fun ω => lamTerm γ h (M.obs ω)) =
      fun ω => ∑ t, iI t ω * (γ t (M.X t ω) * (h t (M.X t ω) - nv t ω)) := by
    funext ω
    unfold lamTerm
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ind_regB_obs_I]
    simp only [hiI, hnv, VisitModel.obs]
    ring
  have hnvm : ∀ t, Measurable (nv t) := fun t => by
    simp only [hnv, nextVal]
    split_ifs with ht
    · exact (hhm _).comp (M.mX _)
    · exact measurable_const
  have hnvb : ∀ t ω, |nv t ω| ≤ max Ch 0 := fun t ω => by
    simp only [hnv, nextVal]
    split_ifs with ht
    · exact (hhb _ ω).trans (le_max_left _ _)
    · simp
  have hZ : ∀ t, Integrable (fun ω => γ t (M.X t ω) * (h t (M.X t ω) - nv t ω)) M.P := fun t =>
    Integrable.of_bound
      ((((hγm t).comp (M.mX t)).mul (((hhm t).comp (M.mX t)).sub (hnvm t))).aestronglyMeasurable)
      (Cγ * (Ch + max Ch 0)) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hγb t ω) ((abs_sub _ _).trans (add_le_add (hhb t ω) (hnvb t ω)))
          (abs_nonneg _) ((abs_nonneg _).trans (hγb t ω)))
  have hint : ∀ t, Integrable (fun ω => iI t ω * (γ t (M.X t ω) * (h t (M.X t ω) - nv t ω))) M.P :=
    fun t => (hZ t).bdd_mul (c := 1)
      ((Measurable.ite (M.measurableSet_I t) measurable_const measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by simp only [hiI]; split_ifs <;> simp)
  rw [hpt, MeasureTheory.integral_finsetSum _ fun t _ => hint t]
  unfold mInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  -- visit `t`
  have hind : (fun ω => iI t ω * (γ t (M.X t ω) * (h t (M.X t ω) - nv t ω))) =
      {ω | M.I t ω}.indicator (fun ω => γ t (M.X t ω) * (h t (M.X t ω) - nv t ω)) := by
    funext ω
    simp only [hiI, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [hind, MeasureTheory.integral_indicator (M.measurableSet_I t)]
  have hB : ∀ ω, γ t (M.X t ω) * Bop T h t (M.X t ω) =
      ((k : ℝ) + 1) * (γ t (M.X t ω) * (h t (M.X t ω) - nextT T h t (M.X t ω))) := fun ω => by
    unfold Bop; ring
  simp only [hB]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  -- `∫_{I_t} γ_t h_{t+1}(X_{t+1}) = ∫_{I_t} γ_t (T_t h_{t+1})(X_t)`
  have hγX : Integrable (fun ω => γ t (M.X t ω) * h t (M.X t ω)) (M.P.restrict {ω | M.I t ω}) :=
    Integrable.of_bound (((hγm t).comp (M.mX t)).mul ((hhm t).comp (M.mX t))).aestronglyMeasurable
      (Cγ * Ch) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hγb t ω) (hhb t ω) (abs_nonneg _) ((abs_nonneg _).trans (hγb t ω)))
  unfold nextT
  simp only [hnv, nextVal]
  split_ifs with ht
  · simp only [mul_sub]
    have hN : Integrable (fun ω => γ t (M.X t ω) * h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω))
        (M.P.restrict {ω | M.I t ω}) :=
      Integrable.of_bound
        (((hγm t).comp (M.mX t)).mul ((hhm _).comp (M.mX _))).aestronglyMeasurable
        (Cγ * Ch) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hγb t ω) (hhb _ ω) (abs_nonneg _) ((abs_nonneg _).trans (hγb t ω)))
    have hTX : Integrable (fun ω => γ t (M.X t ω) * T t ht (h ⟨t.val + 1, ht⟩) (M.X t ω))
        (M.P.restrict {ω | M.I t ω}) :=
      Integrable.of_bound (((hγm t).comp (M.mX t)).mul ((hTm t ht).comp (M.mX t))).aestronglyMeasurable
        (Cγ * CT) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hγb t ω) (hTb t ht ω) (abs_nonneg _) ((abs_nonneg _).trans (hγb t ω)))
    have htr := transition_fun M t ht (hhm _) (hhb _) (hTm t ht) (hTb t ht) (hT t ht) (hγm t) (hγb t)
    have e1 : (fun ω => (M.obs ω).1 ⟨t.val + 1, ht⟩) = M.X ⟨t.val + 1, ht⟩ := rfl
    simp only [VisitModel.obs] at *
    rw [integral_sub hγX hN, integral_sub hγX hTX, htr]
  · simp

/-- **The backward recursion**: `h_t = \frac1K(\mathcal B h)_t + \mathcal T_t h_{t+1}`
(`h_{K-1} = \frac1K(\mathcal Bh)_{K-1}`). -/
theorem bop_backward (T : TransOp k d) (h : VisitFn k d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) :
    h t x = ((k : ℝ) + 1)⁻¹ * Bop T h t x + nextT T h t x := by
  unfold Bop
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  ring

/-- **`\mathcal B` is inverted by the backward recursion**: if `\mathcal B h = \mathcal B h'`, then
`h = h'`. `T` must be determined by its argument, which holds for any operator. -/
theorem bop_injective (T : TransOp k d) {h h' : VisitFn k d} (hB : Bop T h = Bop T h') : h = h' := by
  -- backward induction on `K - 1 - t`
  have key : ∀ n : ℕ, ∀ t : Fin (k + 1), k - t.val = n → h t = h' t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t hn
      funext x
      rw [bop_backward T h t x, bop_backward T h' t x, hB]
      congr 1
      unfold nextT
      split_ifs with ht
      · rw [ih (k - (t.val + 1)) (by omega) ⟨t.val + 1, ht⟩ rfl]
      · rfl
  funext t
  exact key _ t rfl

end SurvivalDynamics

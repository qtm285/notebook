import VisitGFormula
import VisitAdjoint

/-!
# Discharging hypotheses of `\ref{lem:bellman-telescoping}` at visits (M1c)

The proof of `\ref{prop:bellman-visits}` verifies the lemma's hypotheses from
consistency, sequential exchangeability and positivity. Both results here follow from `ipw`.

* `target_domination`: `\mathrm{law}(X_t^\star) ≤ C_\star\,\P(I_t = 1, X_t ∈ ·)` for a finite `C_\star`.
  This is the `hdom` binder of `variance_domination` and `hnorm_le`.
* `matched_transition`: the on-regime transition `\mathcal T_t` of `VisitConditions`(iii) is also the
  `\P^\star` transition. This is the `hTS` binder.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

noncomputable section

namespace SurvivalDynamics

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {d : Fin (k + 1) → ℕ} {hd : Monotone d} {Ω : Type} [MeasurableSpace Ω]

/-- `γ_{\dot ψ,t}` is bounded on the cube. -/
theorem trueWeight_bound {π : VisitFn k d} {c : ℝ} (hc : 0 < c) (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x)
    (t : Fin (k + 1)) {x : Fin (d t) → ℝ} (hx : x ∈ cube (d t)) :
    |trueWeight hd π t x| ≤ (c ^ Fintype.card {j : Fin (k + 1) // j < t})⁻¹ * c⁻¹ := by
  have hπp : 0 < π t x := hc.trans_le (hpos t x hx)
  rw [trueWeight_split, abs_mul, abs_inv, abs_of_pos hπp]
  exact mul_le_mul (Gpre_bound hd hc hpos t hx) (inv_anti₀ hc (hpos t x hx))
    (inv_nonneg.mpr hπp.le) (inv_nonneg.mpr (pow_pos hc _).le)

/-- On `\{I_t = 1\}`, `X_u = X_u^\star` for `u ≤ t + 1`; in particular `Z^\star` restricted to visits
`≤ t+1` is observed. -/
theorem X_eq_Xs_of_I (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    {t : Fin (k + 1)} {ω : Ω} (hI : M.I t ω) (u : Fin (k + 1)) (hu : u.val ≤ t.val + 1) :
    M.X u ω = M.Xs u ω := hA.consistency_states t ω hI u hu

-- ---- \ref{prop:bellman-visits}, proof: target-marginal domination ----
--> $\int g\,d(m_s K_{s,u}^\star) … \le \E^\star\bigl[g(X_u)\bigr] = \E\bigl[I_u G_u(X_u)^{-1} g(X_u)\bigr] \le \underline{\pi}^{-K}\int g\,dm_u,$
--> verifying … target-marginal domination ($C_\star = \underline{\pi}^{-K}$) …
/-- **Target-marginal domination at visits**, from `ipw`: `\P^\star_t ≤ C_\star m_t`. With
`π_t ≥ \underline π` and `\underline π ≤ 1`, `C_\star = \underline π^{-K}` works; the statement takes the
per-visit bounds `\underline π^{-(t+1)}` and sums them, so it needs no `\underline π ≤ 1`. -/
theorem target_domination (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ) :
    ∃ Cs : ℝ≥0, ∀ t, M.P.map (M.Xs t) ≤ (Cs : ℝ≥0∞) • (M.P.restrict {ω | M.I t ω}).map (M.X t) := by
  have := M.prob
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  set bnd : Fin (k + 1) → ℝ := fun t => (c ^ Fintype.card {j : Fin (k + 1) // j < t})⁻¹ * c⁻¹ with hbnd
  have hbnd0 : ∀ t, 0 ≤ bnd t := fun t => by positivity
  set Cs : ℝ≥0 := ⟨∑ t, bnd t, Finset.sum_nonneg fun t _ => hbnd0 t⟩ with hCs
  have hCsr : (Cs : ℝ) = ∑ t, bnd t := rfl
  refine ⟨Cs, fun t => Measure.le_iff.mpr fun B hB => ?_⟩
  have hIt : MeasurableSet {ω | M.I t ω} := M.measurableSet_I t
  have hS : MeasurableSet (M.X t ⁻¹' B ∩ {ω | M.I t ω}) := (M.mX t hB).inter hIt
  rw [Measure.map_apply (M.mXs t) hB, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply (M.mX t) hB, Measure.restrict_apply (M.mX t hB)]
  -- `\P(X_t^⋆ ∈ B) = ∫_{\{X_t ∈ B, I_t = 1\}} γ_{\dot ψ,t}(X_t)`
  set F : CF k d → ℝ := fun z => B.indicator (fun _ => (1 : ℝ)) (z.1 t) with hF
  have hFm : Measurable F :=
    (measurable_const.indicator hB).comp ((measurable_pi_apply t).comp measurable_fst)
  have hipw := ipw M hA hπm hπb hFm t
  have e1 : ∫ ω, F (M.Zs ω) ∂M.P = M.P.real (M.Xs t ⁻¹' B) := by
    have : (fun ω => F (M.Zs ω)) = (M.Xs t ⁻¹' B).indicator 1 := by
      funext ω; by_cases hX : M.Xs t ω ∈ B <;> simp [hF, VisitModel.Zs, hX]
    rw [this, integral_indicator_one (M.mXs t hB)]
  have e2 : (fun ω => (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * F (M.Zs ω)) =
      (M.X t ⁻¹' B ∩ {ω | M.I t ω}).indicator (fun ω => trueWeight hd π t (M.X t ω)) := by
    funext ω
    by_cases hI : M.I t ω
    · have hX := X_eq_Xs_of_I M hA hI t (by omega)
      by_cases hB' : M.X t ω ∈ B
      · simp [hF, VisitModel.Zs, hI, ← hX, hB']
      · simp [hF, VisitModel.Zs, hI, ← hX, hB']
    · simp [hI]
  have hle : ∫ ω in M.X t ⁻¹' B ∩ {ω | M.I t ω}, trueWeight hd π t (M.X t ω) ∂M.P ≤
      M.P.real (M.X t ⁻¹' B ∩ {ω | M.I t ω}) * bnd t := by
    have hc' : M.P.real (M.X t ⁻¹' B ∩ {ω | M.I t ω}) * bnd t =
        ∫ ω in M.X t ⁻¹' B ∩ {ω | M.I t ω}, bnd t ∂M.P := by rw [setIntegral_const, smul_eq_mul]
    rw [hc']
    refine setIntegral_mono_on ?_ (integrableOn_const) hS fun ω _ => ?_
    · exact (Integrable.of_bound ((measurable_trueWeight hd hπm t).comp (M.mX t)).aestronglyMeasurable
        (bnd t) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact trueWeight_bound hc hpos t (hA.states_cube t ω))).integrableOn
    · exact (le_abs_self _).trans (trueWeight_bound hc hpos t (hA.states_cube t ω))
  have hreal : M.P.real (M.Xs t ⁻¹' B) ≤ (Cs : ℝ) * M.P.real (M.X t ⁻¹' B ∩ {ω | M.I t ω}) := by
    rw [← e1, ← hipw, e2, MeasureTheory.integral_indicator hS]
    refine hle.trans ?_
    rw [hCsr, mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hbnd0 j) (Finset.mem_univ t))
      measureReal_nonneg
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := M.P) (s := M.X t ⁻¹' B ∩ {ω | M.I t ω})]
  calc ENNReal.ofReal (M.P.real (M.Xs t ⁻¹' B))
      ≤ ENNReal.ofReal ((Cs : ℝ) * M.P.real (M.X t ⁻¹' B ∩ {ω | M.I t ω})) := ENNReal.ofReal_le_ofReal hreal
    _ = (Cs : ℝ≥0∞) * ENNReal.ofReal (M.P.real (M.X t ⁻¹' B ∩ {ω | M.I t ω})) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg Cs), ENNReal.ofReal_coe_nnreal]

-- ---- \ref{prop:bellman-visits}, proof: matched on-risk transitions ----
--> Under the consistency and sequential exchangeability assumptions of \cref{sec:bellman-main}, on-risk state transition laws match those under $\P^\star$ …
/-- **Matched on-risk transitions at visits**, from `ipw`: if `\mathcal T_t` satisfies the on-regime
transition identity of `VisitConditions`(iii) for `h_{t+1}`, it is also the `\P^\star` transition,
`\E^\star[1_B(X_t^\star)h_{t+1}(X_{t+1}^\star)] = \E^\star[1_B(X_t^\star)(\mathcal T_th_{t+1})(X_t^\star)]`.
`h` and `\mathcal T_th_{t+1}` are measurable and bounded along the observed path. -/
theorem matched_transition (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (T : TransOp k d) {h : VisitFn k d}
    (hTP : ∀ t ht (B : Set (Fin (d t) → ℝ)), MeasurableSet B →
      ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, h ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) ∂M.P =
        ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, T t ht (h ⟨t.val + 1, ht⟩) (M.X t ω) ∂M.P)
    (hhm : ∀ t, Measurable (h t)) (hTm : ∀ t ht, Measurable (T t ht (h ⟨t.val + 1, ht⟩))) {H : ℝ}
    (hHX : ∀ t ω, |h t (M.X t ω)| ≤ H) (hTX : ∀ t ht ω, |T t ht (h ⟨t.val + 1, ht⟩) (M.X t ω)| ≤ H) :
    ∀ t ht (B : Set (Fin (d t) → ℝ)), MeasurableSet B →
      ∫ ω in M.Xs t ⁻¹' B, h ⟨t.val + 1, ht⟩ (M.Xs ⟨t.val + 1, ht⟩ ω) ∂M.P =
        ∫ ω in M.Xs t ⁻¹' B, T t ht (h ⟨t.val + 1, ht⟩) (M.Xs t ω) ∂M.P := by
  intro t ht B hB
  have := M.prob
  obtain ⟨c, hc, hpos⟩ := hA.positivity
  set t1 : Fin (k + 1) := ⟨t.val + 1, ht⟩ with ht1
  set g := h t1
  set Tg := T t ht (h t1)
  have hIt : MeasurableSet {ω | M.I t ω} := M.measurableSet_I t
  set iB : (Fin (d t) → ℝ) → ℝ := B.indicator (fun _ => (1 : ℝ)) with hiB
  have hiBm : Measurable iB := measurable_const.indicator hB
  -- the two sides as `\E F(Z^⋆)`
  set F1 : CF k d → ℝ := fun z => iB (z.1 t) * g (z.1 t1) with hF1
  set F2 : CF k d → ℝ := fun z => iB (z.1 t) * Tg (z.1 t) with hF2
  have hF1m : Measurable F1 := (hiBm.comp ((measurable_pi_apply t).comp measurable_fst)).mul
    ((hhm t1).comp ((measurable_pi_apply t1).comp measurable_fst))
  have hF2m : Measurable F2 := (hiBm.comp ((measurable_pi_apply t).comp measurable_fst)).mul
    ((hTm t ht).comp ((measurable_pi_apply t).comp measurable_fst))
  have hL : ∫ ω in M.Xs t ⁻¹' B, g (M.Xs t1 ω) ∂M.P = ∫ ω, F1 (M.Zs ω) ∂M.P := by
    rw [← MeasureTheory.integral_indicator (M.mXs t hB)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hX : M.Xs t ω ∈ B <;> simp [hF1, hiB, VisitModel.Zs, hX, Set.indicator_apply]
  have hR : ∫ ω in M.Xs t ⁻¹' B, Tg (M.Xs t ω) ∂M.P = ∫ ω, F2 (M.Zs ω) ∂M.P := by
    rw [← MeasureTheory.integral_indicator (M.mXs t hB)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hX : M.Xs t ω ∈ B <;> simp [hF2, hiB, VisitModel.Zs, hX, Set.indicator_apply]
  show ∫ ω in M.Xs t ⁻¹' B, g (M.Xs t1 ω) ∂M.P = ∫ ω in M.Xs t ⁻¹' B, Tg (M.Xs t ω) ∂M.P
  rw [hL, hR, ← ipw M hA hπm hπb hF1m t, ← ipw M hA hπm hπb hF2m t]
  -- move to the observed path on `\{I_t = 1\}`
  set f : (Fin (d t) → ℝ) → ℝ := fun x => trueWeight hd π t x * iB x with hf
  have hfm : Measurable f := (measurable_trueWeight hd hπm t).mul hiBm
  have hfb : ∀ ω, |f (M.X t ω)| ≤ (c ^ Fintype.card {j : Fin (k + 1) // j < t})⁻¹ * c⁻¹ := fun ω => by
    have hw := trueWeight_bound (hd := hd) hc hpos t (hA.states_cube t ω)
    have hi : |iB (M.X t ω)| ≤ 1 := by
      simp only [hiB, Set.indicator_apply]; split_ifs <;> simp
    simp only [hf, abs_mul]
    calc |trueWeight hd π t (M.X t ω)| * |iB (M.X t ω)|
        ≤ ((c ^ Fintype.card {j : Fin (k + 1) // j < t})⁻¹ * c⁻¹) * 1 :=
          mul_le_mul hw hi (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have e1 : (fun ω => (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * F1 (M.Zs ω)) =
      {ω | M.I t ω}.indicator (fun ω => f (M.X t ω) * g (M.X t1 ω)) := by
    funext ω
    by_cases hI : M.I t ω
    · have h0 := X_eq_Xs_of_I M hA hI t (by omega)
      have h1 := X_eq_Xs_of_I M hA hI t1 (by simp [ht1])
      simp only [hF1, hf, VisitModel.Zs, hI, ↓reduceIte, one_mul, Set.indicator_apply,
        mem_ofPred_eq, ← h0, ← h1]
      ring
    · simp [hI]
  have e2 : (fun ω => (if M.I t ω then (1 : ℝ) else 0) * trueWeight hd π t (M.X t ω) * F2 (M.Zs ω)) =
      {ω | M.I t ω}.indicator (fun ω => f (M.X t ω) * Tg (M.X t ω)) := by
    funext ω
    by_cases hI : M.I t ω
    · have h0 := X_eq_Xs_of_I M hA hI t (by omega)
      simp only [hF2, hf, VisitModel.Zs, hI, ↓reduceIte, one_mul, Set.indicator_apply,
        mem_ofPred_eq, ← h0]
      ring
    · simp [hI]
  rw [e1, e2, MeasureTheory.integral_indicator hIt, MeasureTheory.integral_indicator hIt]
  exact transition_fun M t ht (hhm t1) (hHX t1) (hTm t ht) (hTX t ht) (hTP t ht) hfm hfb

-- ---- \ref{prop:bellman-visits}, proof: the weight range and `A_K` ----
--> $G_t = \prod_{j=0}^t \pi_j(X_j) \in [\underline{\pi}^K, 1]$.
--> Therefore $A_K = \sup_t \|(1 - \pi_t)/G_t^2\|_\infty \le \underline{\pi}^{-2K}$, $R_{t+1} = I_t \le I_t/G_t = \omega_t$,
/-- **`1 ≤ γ_{\dot ψ,t} ≤ \underline π^{-K}` on the cube**, i.e. `G_t ∈ [\underline π^K, 1]`. `π` is a version with
`\underline π ≤ π_t ≤ 1` on the cube (the convention, paper should state; the propensity identity
forces `π_t ≤ 1` only `m`-a.e.). -/
theorem trueWeight_range {π : VisitFn k d} {c : ℝ} (hc : 0 < c) (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) (t : Fin (k + 1)) {x : Fin (d t) → ℝ}
    (hx : x ∈ cube (d t)) :
    1 ≤ trueWeight hd π t x ∧ trueWeight hd π t x ≤ (c ^ (k + 1))⁻¹ := by
  have hc1 : c ≤ 1 := (hpos t x hx).trans (hπ1 t x hx)
  set P := ∏ j : {j : Fin (k + 1) // j ≤ t}, π j.1 (restr hd j.2 x) with hP
  have hP1 : P ≤ 1 := Finset.prod_le_one₀ (fun j _ => hc.le.trans (hpos j.1 _ (restr_cube hd _ hx)))
    (fun j _ => hπ1 j.1 _ (restr_cube hd _ hx))
  have hPc : c ^ (k + 1) ≤ P := by
    calc c ^ (k + 1) ≤ c ^ Fintype.card {j : Fin (k + 1) // j ≤ t} :=
          pow_le_pow_of_le_one hc.le hc1 (by
            have := Fintype.card_subtype_le (fun j : Fin (k + 1) => j ≤ t); simpa using this)
      _ = ∏ _j : {j : Fin (k + 1) // j ≤ t}, c := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ P := Finset.prod_le_prod₀ (fun _ _ => hc.le) (fun j _ => hpos j.1 _ (restr_cube hd _ hx))
  have hP0 : 0 < P := (pow_pos hc _).trans_le hPc
  refine ⟨?_, ?_⟩
  · show 1 ≤ P⁻¹
    rw [one_le_inv₀ hP0]; exact hP1
  · show P⁻¹ ≤ (c ^ (k + 1))⁻¹
    exact inv_anti₀ (pow_pos hc _) hPc

/-- **`A_K ≤ \underline π^{-2K}`**: `(1-π_t)/G_t^2 = (1-π_t)γ_{\dot ψ,t}^2 ≤ \underline π^{-2K}` on the cube. So
`variance_riesz` holds with `C_ω = K\underline π^{-2K}`. -/
theorem AK_bound {π : VisitFn k d} {c : ℝ} (hc : 0 < c) (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) (t : Fin (k + 1)) {x : Fin (d t) → ℝ}
    (hx : x ∈ cube (d t)) :
    (1 - π t x) * trueWeight hd π t x ^ 2 ≤ ((c ^ (k + 1))⁻¹) ^ 2 := by
  obtain ⟨h1, h2⟩ := trueWeight_range (hd := hd) hc hpos hπ1 t hx
  have hq : 0 ≤ 1 - π t x := sub_nonneg.mpr (hπ1 t x hx)
  have hq1 : 1 - π t x ≤ 1 := by linarith [hc.trans_le (hpos t x hx)]
  calc (1 - π t x) * trueWeight hd π t x ^ 2 ≤ 1 * ((c ^ (k + 1))⁻¹) ^ 2 :=
        mul_le_mul hq1 (pow_le_pow_left₀ (zero_le_one.trans h1) h2 2) (sq_nonneg _) zero_le_one
    _ = ((c ^ (k + 1))⁻¹) ^ 2 := one_mul _

/-- **`φ^\star` by backward recursion**: `φ^\star_{K-1} = \frac1K s_{K-1}`,
`φ^\star_t = \frac1K s_t + \mathcal T_tφ^\star_{t+1}`. In the proof of `\ref{prop:bellman-visits}`,
`s_t = \dot χ(γ_{\dot ψ,t})`. -/
def phiStar (T : TransOp k d) (s : VisitFn k d) : VisitFn k d := fun t =>
  Fin.reverseInduction (motive := fun t => (Fin (d t) → ℝ) → ℝ)
    (fun x => ((k : ℝ) + 1)⁻¹ * s (Fin.last k) x)
    (fun i φ x => ((k : ℝ) + 1)⁻¹ * s i.castSucc x + T i.castSucc (by simp) φ x) t

theorem phiStar_eq (T : TransOp k d) (s : VisitFn k d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) :
    phiStar T s t x = ((k : ℝ) + 1)⁻¹ * s t x + nextT T (phiStar T s) t x := by
  induction t using Fin.lastCases with
  | last =>
    simp only [phiStar, Fin.reverseInduction_last, nextT, Fin.val_last, lt_self_iff_false,
      ↓reduceDIte, add_zero]
  | cast i =>
    have hi : (i.castSucc : Fin (k + 1)).val + 1 < k + 1 := by simp
    simp only [phiStar, Fin.reverseInduction_castSucc, nextT, hi, ↓reduceDIte]
    rfl

-- ---- \ref{prop:bellman-visits}, proof: score source condition ----
--> Define $\phi^\star = (\phi_0^\star, \dots, \phi_{K-1}^\star)$ by backward recursion: …
--> and $(\mathcal{B}\phi^\star)_t = \dot\chi(\gamma_{\dot\psi,t})$ for every $t$, so $L_{\P}\phi^\star = J^*(\dot\chi(\griesz))$.
/-- **`\mathcal Bφ^\star = s`.** -/
theorem bop_phiStar (T : TransOp k d) (s : VisitFn k d) : Bop T (phiStar T s) = s := by
  funext t x
  show ((k : ℝ) + 1) * (phiStar T s t x - nextT T (phiStar T s) t x) = s t x
  rw [phiStar_eq T s t x]
  have hK : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- **`L_\P φ^\star = J^*(s)`**: `\P⟨γ, Λ_O(φ^\star)⟩ = ⟨Jγ, s⟩_m` for every bounded measurable `γ`.
The hypotheses on `φ^\star` (measurable, bounded along the path, and `\mathcal T_t` satisfying the
transition identity at `φ^\star_{t+1}`) follow from `φ^\star ∈ \mathcal S`. That membership is
**pending `lem:mixed-sobolev-properties`(2)** (`\dot χ(γ_{\dot ψ,t}) ∈ U_{s,t}`) and condition (iii). -/
theorem score_source {Ω : Type} [MeasurableSpace Ω] (M : VisitModel k d Ω) (T : TransOp k d)
    (s : VisitFn k d) {γ : VisitFn k d}
    (hγm : ∀ t, Measurable (γ t)) {Cγ : ℝ} (hγb : ∀ t ω, |γ t (M.X t ω)| ≤ Cγ)
    (hφm : ∀ t, Measurable (phiStar T s t)) {Cφ : ℝ} (hφb : ∀ t ω, |phiStar T s t (M.X t ω)| ≤ Cφ)
    (hTm : ∀ t ht, Measurable (T t ht (phiStar T s ⟨t.val + 1, ht⟩))) {CT : ℝ}
    (hTb : ∀ t ht ω, |T t ht (phiStar T s ⟨t.val + 1, ht⟩) (M.X t ω)| ≤ CT)
    (hT : ∀ t ht (B : Set (Fin (d t) → ℝ)), MeasurableSet B →
      ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, phiStar T s ⟨t.val + 1, ht⟩ (M.X ⟨t.val + 1, ht⟩ ω) ∂M.P =
        ∫ ω in {ω | M.I t ω ∧ M.X t ω ∈ B}, T t ht (phiStar T s ⟨t.val + 1, ht⟩) (M.X t ω) ∂M.P) :
    ∫ ω, lamTerm γ (phiStar T s) (M.obs ω) ∂M.P = mInner M γ s := by
  rw [feynman_kac_adjoint M T hγm hγb hφm hφb hTm hTb hT, bop_phiStar]

/-- `\P(I_{K-1} = 1) = \E G_{K-1}(X_{K-1}^\star) ≥ \underline π^K`, from `ipw`. -/
theorem risk_lower (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x) :
    c ^ (k + 1) ≤ M.P.real {ω | M.I (Fin.last k) ω} := by
  have := M.prob
  set L := Fin.last k
  set F : CF k d → ℝ := fun z => (trueWeight hd π L (z.1 L))⁻¹ with hF
  have hFm : Measurable F := ((measurable_trueWeight hd hπm L).comp
    ((measurable_pi_apply L).comp measurable_fst)).inv
  have hipw := ipw M hA hπm hπb hFm L
  have hIL : MeasurableSet {ω | M.I L ω} := M.measurableSet_I L
  have e1 : (fun ω => (if M.I L ω then (1 : ℝ) else 0) * trueWeight hd π L (M.X L ω) * F (M.Zs ω)) =
      {ω | M.I L ω}.indicator 1 := by
    funext ω
    by_cases hI : M.I L ω
    · have hX := X_eq_Xs_of_I M hA hI L (by omega)
      have hw := (trueWeight_range (hd := hd) hc hpos hπ1 L (hA.states_cube L ω)).1
      simp only [hF, VisitModel.Zs, hI, ↓reduceIte, one_mul, ← hX, Set.indicator_apply, mem_ofPred_eq,
        Pi.one_apply]
      exact mul_inv_cancel₀ (by linarith)
    · simp [hI]
  rw [e1, integral_indicator_one hIL] at hipw
  rw [hipw]
  have hlow : ∀ ω, c ^ (k + 1) ≤ F (M.Zs ω) := fun ω => by
    have h := (trueWeight_range (hd := hd) hc hpos hπ1 L (hA.states_cube_star L ω)).2
    have h1 := (trueWeight_range (hd := hd) hc hpos hπ1 L (hA.states_cube_star L ω)).1
    simp only [hF, VisitModel.Zs]
    rw [le_inv_comm₀ (pow_pos hc _) (by linarith)]
    exact h
  have hFb : ∀ ω, |F (M.Zs ω)| ≤ 1 := fun ω => by
    have h1 := (trueWeight_range (hd := hd) hc hpos hπ1 L (hA.states_cube_star L ω)).1
    simp only [hF, VisitModel.Zs]
    rw [abs_inv, abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ h1
  calc c ^ (k + 1) = ∫ _ω, c ^ (k + 1) ∂M.P := by simp
    _ ≤ ∫ ω, F (M.Zs ω) ∂M.P := integral_mono (integrable_const _)
        (Integrable.of_bound (hFm.comp M.measurable_Zs).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hFb ω)) hlow

-- ---- \ref{prop:bellman-visits}, proof: finite-cost feasibility ----
--> on the event $\{\hP I_{K-1} > 0\}$ (whose complement has probability at most $(1 - \underline{\pi}^K)^n$)
/-- **`\P(\hP I_{K-1} = 0) ≤ (1 - \underline π^K)^n`.** -/
theorem empty_risk_bound (M : VisitModel k d Ω) {π : VisitFn k d} (hA : VisitAssumptions M hd π)
    (hπm : ∀ t, Measurable (π t)) {Cπ : ℝ} (hπb : ∀ t, ∀ x ∈ cube (d t), |π t x| ≤ Cπ)
    (hπ1 : ∀ t, ∀ x ∈ cube (d t), π t x ≤ 1) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ t, ∀ x ∈ cube (d t), c ≤ π t x) (n : ℕ) :
    M.sampleLaw n {o | emptyRisk o} ≤ ENNReal.ofReal ((1 - c ^ (k + 1)) ^ n) := by
  have := M.prob
  set L := Fin.last k
  set S : Set (Obs k d) := {r | regB r L = false} with hS
  have hSm : MeasurableSet S := by
    have : Measurable fun r : Obs k d => regB r L :=
      (measurable_of_countable
        (fun b : Fin (k + 1) → Bool => decide (∀ j : Fin (k + 1), j ≤ L → b j = true))).comp
        (measurable_fst.comp measurable_snd)
    exact this (measurableSet_singleton false)
  have hset : {o : Fin n → Obs k d | emptyRisk o} = Set.univ.pi fun _ => S := by
    ext o
    simp only [emptyRisk, hS, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact Iff.rfl
  rw [hset, VisitModel.sampleLaw, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpre : M.obs ⁻¹' S = {ω | M.I L ω}ᶜ := by
    ext ω
    simp only [hS, mem_preimage, mem_ofPred_eq, mem_compl_iff]
    constructor
    · intro h hI
      have : regB (M.obs ω) L = true := by unfold regB; exact decide_eq_true hI
      rw [this] at h; exact Bool.noConfusion h
    · intro hI
      unfold regB; exact decide_eq_false hI
  have hlaw : M.obsLaw S = 1 - M.P {ω | M.I L ω} := by
    rw [VisitModel.obsLaw, Measure.map_apply M.measurable_obs hSm, hpre,
      prob_compl_eq_one_sub (M.measurableSet_I L)]
  rw [hlaw]
  have hlow := risk_lower M hA hπm hπb hπ1 hc hpos
  have hp1 : M.P.real {ω | M.I L ω} ≤ 1 := measureReal_le_one
  have h1 : 1 - M.P {ω | M.I L ω} = ENNReal.ofReal (1 - M.P.real {ω | M.I L ω}) := by
    rw [ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal]
  rw [h1, ← ENNReal.ofReal_pow (by linarith)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) n)

end SurvivalDynamics

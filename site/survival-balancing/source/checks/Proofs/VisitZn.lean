import VisitDual
import CoreWhiten
import ChevetZnSlots

/-!
# The printed `Z_n` of `\ref{lem:bellman-chevet}` at visits (M1e wiring)

With `U` uniform on the visits (`slotQ`), the whitened slot vector `v(O,t) = I_t \widetilde{k}_{(X_t,t)}`
(`\widetilde{·}` the `C_w⁻¹`-whitening of `CoreWhiten`) and `H_h(O,t) = K\{h_t(X_t) − h_{t+1}(X_{t+1})\}`
give `\E_U[H_h v] = \widetilde{Λ_O(h)}` (`slot_identity`), where `⟨g, Λ_O(h)⟩` is the printed
imbalance integrand (`inner_LamV`). The `δ`-supremum over `\{‖δ‖_{P,w} ≤ 1\}` is the whitened norm
(`dualNorm_eq`), and `\E‖v‖² = d_η` (`sq_norm_vZ_integral`).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob

instance instFinite_mV {k : ℕ} {d : Fin (k + 1) → ℕ} (Q : Measure (Obs k d)) [IsFiniteMeasure Q] :
    IsFiniteMeasure (mV Q) := isFiniteMeasure_mV Q

/-- `U` uniform on the visits `\{0,…,K-1\}`. -/
def slotQ (k : ℕ) : Measure (Fin (k + 1)) := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

theorem slotQ_singleton (k : ℕ) (t : Fin (k + 1)) : (slotQ k).real {t} = ((k : ℝ) + 1)⁻¹ := by
  simp only [Measure.real, slotQ, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; ring

instance (k : ℕ) : IsProbabilityMeasure (slotQ k) := by
  constructor
  have h : (slotQ k) univ = ∑ t : Fin (k + 1), (slotQ k) {t} := by
    rw [← measure_biUnion_finset (fun _ _ _ _ h => disjoint_singleton.mpr h)
      (fun _ _ => measurableSet_singleton _)]
    simp [Set.iUnion_of_singleton]
  rw [h]
  simp only [slotQ, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ENNReal.mul_inv_cancel ?_ ?_ <;> simp

theorem integral_slotQ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (f : Fin (k + 1) → E) : ∫ t, f t ∂(slotQ k) = ((k : ℝ) + 1)⁻¹ • ∑ t, f t := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  simp only [slotQ_singleton]

variable (s : ℝ) [Fact (1 / 2 < s)] {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- `Λ_O(h) = ∑_t I_t\{h_t(X_t) − h_{t+1}(X_{t+1})\} k_{(X_t,t)} ∈ Γ`. -/
def LamV (h : GammaV s d) (o : Obs k d) : GammaV s d := ∑ t, wV s h o t • featV s (stateZ t o)

theorem inner_LamV (g h : GammaV s d) {o : Obs k d} (ho : InCube o) :
    ⟪g, LamV s h o⟫_ℝ = Fint s h g o := by
  simp only [LamV, inner_sum, inner_smul_right, Fint]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : ⟪g, featV s (stateZ t o)⟫_ℝ = iota s g t (o.1 t) := ev_KV_pad s g t (ho t)
  rw [this, mul_comm]

variable (P : Measure (Obs k d)) [IsProbabilityMeasure P] (cw : CurvWeight (ZV d))

/-- The whitening for `‖·‖_{P,w}` under the on-risk measure of `P`. -/
abbrev PwV := cw.CinvPos (KV (d := d) s) (mV P)

/-- **`v(O,t) = I_t \widetilde{k}_{(X_t,t)}`**. -/
def vZ (z : Obs k d × Fin (k + 1)) : WSp (PwV s P cw) :=
  ind (regB z.1 z.2) • WSp.toW (PwV s P cw) (featV s (stateZ z.2 z.1))

/-- **`H_h(O,t) = K\{h_t(X_t) − h_{t+1}(X_{t+1})\}`**. -/
def HfZ (h : GammaV s d) (z : Obs k d × Fin (k + 1)) : ℝ :=
  ((k : ℝ) + 1) * (iota s h z.2 (z.1.1 z.2) - nextVal (iota s h) z.1 z.2)

/-- **The slot average is the whitened `Λ_O(h)`.** -/
theorem slot_identity (h : GammaV s d) (o : Obs k d) :
    ∫ t, HfZ s h (o, t) • vZ s P cw (o, t) ∂(slotQ k) = WSp.toW (PwV s P cw) (LamV s h o) := by
  rw [integral_slotQ, LamV, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [HfZ, vZ, wV, map_smul, smul_smul]
  congr 1
  have : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

omit [Fact (1 / 2 < s)] in
theorem continuous_padState (t : Fin (k + 1)) : Continuous (padState (d := d) t) := by
  refine continuous_pi fun j => ?_
  by_cases h : (j : ℕ) < d t
  · have e : (fun x : Fin (d t) → ℝ => padState t x j) = fun x => x ⟨j, h⟩ := by
      funext x; simp [padState, h]
    rw [e]; exact continuous_apply _
  · have e : (fun x : Fin (d t) → ℝ => padState t x j) = fun _ => 0 := by
      funext x; simp [padState, h]
    rw [e]; exact continuous_const

theorem continuous_featV_slot (t : Fin (k + 1)) :
    Continuous fun x : Fin (Dmax d) → ℝ => featV s (x, (t : ℕ)) := by
  have e : (fun x : Fin (Dmax d) → ℝ => featV s (x, (t : ℕ))) =
      fun x => WithLp.toLp 2 (Pi.single t (kH s (clampState t x)) :
        (t' : Fin (k + 1)) → Hmix s (d t')) := by
    funext x; unfold featV; rw [slotOf_val]; rfl
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_single t).comp
    ((continuous_kH s).comp (continuous_clampState t)))

/-- The whitened feature of visit `t`, as a function of the state. -/
theorem continuous_wfeat (t : Fin (k + 1)) :
    Continuous fun x : Fin (d t) → ℝ =>
      WSp.toW (PwV s P cw) (featV s (padState t x, (t : ℕ))) :=
  (WSp.toWL (PwV s P cw)).continuous.comp
    ((continuous_featV_slot s t).comp (continuous_padState t))

theorem stronglyMeasurable_vZ : StronglyMeasurable (vZ s P cw) := by
  have e : vZ s P cw = ∑ t : Fin (k + 1),
      Set.indicator {z : Obs k d × Fin (k + 1) | z.2 = t}
        (fun z => ind (regB z.1 t) • WSp.toW (PwV s P cw) (featV s (stateZ t z.1))) := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single z.2 (fun b _ hb => indicator_of_notMem (by
        show ¬ z.2 = b; exact fun h => hb h.symm) _) (fun h => absurd (Finset.mem_univ _) h),
      indicator_of_mem (show z.2 = z.2 from rfl)]
    rfl
  rw [e]
  refine Finset.stronglyMeasurable_sum _ fun t _ => ?_
  have hst : StronglyMeasurable fun o : Obs k d => o.1 t :=
    ((measurable_pi_apply t).comp measurable_fst).stronglyMeasurable
  have hg : StronglyMeasurable fun o : Obs k d =>
      ind (regB o t) • WSp.toW (PwV s P cw) (featV s (stateZ t o)) :=
    (measurable_ind_regB t).stronglyMeasurable.smul
      ((continuous_wfeat s P cw t).comp_stronglyMeasurable hst)
  exact (hg.comp_measurable measurable_fst).indicator
    (measurable_snd (measurableSet_singleton t))

/-- `φ(z) = ‖\widetilde{k}_z‖² = ⟪C_w⁻¹k_z, k_z⟫`. -/
def phiW (z : ZV d) : ℝ := ‖WSp.toW (PwV s P cw) (featV s z)‖ ^ 2

theorem continuous_wfeat_n (n : ℕ) :
    Continuous fun x : Fin (Dmax d) → ℝ => WSp.toW (PwV s P cw) (featV s (x, n)) := by
  have e : (fun x : Fin (Dmax d) → ℝ => WSp.toW (PwV s P cw) (featV s (x, n))) =
      fun x => WSp.toW (PwV s P cw) (featV s (x, ((slotOf k n : Fin (k + 1)) : ℕ))) := by
    funext x; unfold featV; rw [slotOf_val]
  rw [e]
  exact (WSp.toWL (PwV s P cw)).continuous.comp (continuous_featV_slot s (slotOf k n))

theorem measurable_phiW : Measurable (phiW s P cw) :=
  measurable_from_prod_countable_left fun n =>
    ((continuous_wfeat_n s P cw n).norm.pow 2).measurable

/-- `‖\widetilde{k}_z‖ ≤ √‖C_w⁻¹‖ κ`. -/
def Vbd : ℝ := Real.sqrt ‖(PwV s P cw).op‖ * (KV (d := d) s).κ

theorem norm_wfeat_le (z : ZV d) : ‖WSp.toW (PwV s P cw) (featV s z)‖ ≤ Vbd s P cw :=
  (WSp.norm_toW_le _ _).trans (mul_le_mul_of_nonneg_left ((KV (d := d) s).bound z)
    (Real.sqrt_nonneg _))

theorem phiW_le (z : ZV d) : |phiW s P cw z| ≤ Vbd s P cw ^ 2 := by
  rw [phiW, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_wfeat_le s P cw z) 2

theorem norm_vZ_le (z : Obs k d × Fin (k + 1)) : ‖vZ s P cw z‖ ≤ Vbd s P cw := by
  rw [vZ, norm_smul]
  have hi : ‖ind (regB z.1 z.2)‖ ≤ 1 := by unfold ind; split_ifs <;> simp
  calc ‖ind (regB z.1 z.2)‖ * ‖WSp.toW (PwV s P cw) (featV s (stateZ z.2 z.1))‖
      ≤ 1 * Vbd s P cw := mul_le_mul hi (norm_wfeat_le s P cw _) (norm_nonneg _) zero_le_one
    _ = Vbd s P cw := one_mul _

theorem sq_norm_vZ (o : Obs k d) (t : Fin (k + 1)) :
    ‖vZ s P cw (o, t)‖ ^ 2 = ind (regB o t) * phiW s P cw (stateZ t o) := by
  rw [vZ, norm_smul, mul_pow, phiW]
  congr 1
  unfold ind; split_ifs <;> simp

/-- **`d_η` by slots**: `d_η = K⁻¹∑_t \E[I_t ‖\widetilde{k}_{(X_t,t)}‖²]`. -/
theorem dEff_eq_slots :
    cw.dEff (KV s) (mV P) =
      ((k : ℝ) + 1)⁻¹ * ∑ t, ∫ o, ind (regB o t) * phiW s P cw (stateZ t o) ∂P := by
  have hφi : Integrable (phiW s P cw) (mV P) :=
    Integrable.of_bound (measurable_phiW s P cw).aestronglyMeasurable (Vbd s P cw ^ 2)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact phiW_le s P cw z)
  have e : cw.dEff (KV s) (mV P) = ∫ z, phiW s P cw z ∂(mV P) := by
    simp only [CurvWeight.dEff, phiW]
    congr 1; funext z
    exact (CurvWeight.norm_sq_feature (KV s) (mV P) cw z).symm
  have hfin : ∀ t : Fin (k + 1),
      Integrable (phiW s P cw) ((P.restrict {o | regB o t = true}).map (stateZ t)) := fun t =>
    Integrable.of_bound (measurable_phiW s P cw).aestronglyMeasurable (Vbd s P cw ^ 2)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact phiW_le s P cw z)
  rw [e, mV, integral_smul_measure, integral_finsetSum_measure fun t _ => hfin t, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_map (measurable_stateZ t).aemeasurable
      (measurable_phiW s P cw).aestronglyMeasurable,
    ← integral_indicator (measurableSet_regB t)]
  refine integral_congr_ae (Eventually.of_forall fun o => ?_)
  by_cases hr : regB o t = true
  · simp [indicator, hr, ind]
  · simp [indicator, hr, ind]


/-- **`\E‖v‖² = d_η`.** -/
theorem sq_norm_vZ_integral :
    ∫ z, ‖vZ s P cw z‖ ^ 2 ∂(P.prod (slotQ k)) = cw.dEff (KV s) (mV P) := by
  have hterm : ∀ t : Fin (k + 1), Integrable
      (fun o : Obs k d => ind (regB o t) * phiW s P cw (stateZ t o)) P := fun t =>
    Integrable.of_bound ((measurable_ind_regB t).mul
      ((measurable_phiW s P cw).comp (measurable_stateZ t))).aestronglyMeasurable
      (Vbd s P cw ^ 2) (Eventually.of_forall fun o => by
        rw [Real.norm_eq_abs, abs_mul]
        have hi : |ind (regB o t)| ≤ 1 := by unfold ind; split_ifs <;> simp
        calc |ind (regB o t)| * |phiW s P cw (stateZ t o)| ≤ 1 * Vbd s P cw ^ 2 :=
              mul_le_mul hi (phiW_le s P cw _) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _)
  -- the left side, by Fubini over the slot
  have hL : ∫ z, ‖vZ s P cw z‖ ^ 2 ∂(P.prod (slotQ k)) =
      ((k : ℝ) + 1)⁻¹ * ∑ t, ∫ o, ind (regB o t) * phiW s P cw (stateZ t o) ∂P := by
    have hint : Integrable (fun z => ‖vZ s P cw z‖ ^ 2) (P.prod (slotQ k)) :=
      Integrable.of_bound ((continuous_pow 2).comp_stronglyMeasurable
        (stronglyMeasurable_vZ s P cw).norm).aestronglyMeasurable (Vbd s P cw ^ 2)
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_vZ_le s P cw z) 2)
    rw [integral_prod _ hint]
    simp_rw [integral_slotQ, sq_norm_vZ, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum _ fun t _ => hterm t]
  rw [hL, dEff_eq_slots]

theorem measurable_HfZ (h : GammaV s d) : Measurable (HfZ s h (k := k)) :=
  measurable_from_prod_countable_left fun t =>
    measurable_const.mul ((measurable_iota_state s h t).sub (measurable_nextVal_iota s h t))

open Chevet BanachChevet in
-- ---- \ref{lem:bellman-chevet} (the `Z_n` bound, at visits, in the RKHS instance) ----
--> Then … $\frac{\E Z_n}{\sqrt{\eta_\Gamma}} \lesssim \sqrt{\frac{d_{\eta_\Gamma}}{n\eta_\Gamma}} + \dots$
/-- **The printed `Z_n` at visits.** For a countable class `h_j` with bounded envelope `|H_{h_j}| ≤ M`
(printed: "bounded envelopes for the observable trajectory factors") and uniform empirical covering
`≲ ε^{-2α}` (printed), `\E\sup_j‖∑_i(\widetilde{Λ_{O_i}(h_j)} − \E\widetilde{Λ(h_j)})‖ ≤ 2c⁻¹K√(n d_η)`, the
`‖·‖` being `‖·‖_{P,w,*}` (`dualNorm_eq`); dividing by `n` gives `\E Z_n ≤ 2c⁻¹K√(d_η/n)`. -/
theorem Zn_visits {n : ℕ} (hs : ℕ → GammaV s d) {M : ℝ} (hM : 0 < M)
    (hHb : ∀ j z, |HfZ s (hs j) z| ≤ M) {A α : ℝ} (hA : 0 ≤ A) (hα : α < 1)
    (hent : ∀ (z : Fin n → Obs k d × Fin (k + 1)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ∀ ε > 0,
        metricEntropy ε (wImageN (fun j => HfZ s (hs j)) z p) ≤ A * ε ^ (-(2 * α))) :
    ∫ o, ⨆ j, ‖∑ i, (WSp.toW (PwV s P cw) (LamV s (hs j) (o i)) -
        ∫ z, HfZ s (hs j) z • vZ s P cw z ∂(P.prod (slotQ k)))‖ ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * cAbs⁻¹ * Kgauss M A α * Real.sqrt (n * cw.dEff (KV s) (mV P)) := by
  have h := Zn_slots (fun _ : Fin n => P) (slotQ k) (vZ s P cw) (stronglyMeasurable_vZ s P cw)
    (norm_vZ_le s P cw) (fun j => HfZ s (hs j)) (fun j => measurable_HfZ s (hs j)) hM hHb hA hα
    hent
  simp only [slot_identity, sq_norm_vZ_integral, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem stronglyMeasurable_LamV (h : GammaV s d) : StronglyMeasurable (LamV s h (k := k)) := by
  have e : LamV s h (k := k) = ∑ t : Fin (k + 1), fun o => wV s h o t • featV s (stateZ t o) := by
    funext o; simp [LamV, Finset.sum_apply]
  rw [e]
  refine Finset.stronglyMeasurable_sum _ fun t _ => ?_
  have hst : StronglyMeasurable fun o : Obs k d => o.1 t :=
    ((measurable_pi_apply t).comp measurable_fst).stronglyMeasurable
  exact (measurable_wV s h t).stronglyMeasurable.smul
    (((continuous_featV_slot s t).comp (continuous_padState t)).comp_stronglyMeasurable hst)

theorem integrable_LamV (hP : ∀ᵐ o ∂P, InCube o) (h : GammaV s d) :
    Integrable (LamV s h) P :=
  Integrable.of_bound (stronglyMeasurable_LamV s h).aestronglyMeasurable
    ((k + 1) * (2 * ((KV (d := d) s).κ * ‖h‖) * (KV (d := d) s).κ))
    (hP.mono fun o ho => by
      calc ‖LamV s h o‖ ≤ ∑ t, ‖wV s h o t • featV s (stateZ t o)‖ := norm_sum_le _ _
        _ ≤ ∑ _t : Fin (k + 1), 2 * ((KV (d := d) s).κ * ‖h‖) * (KV (d := d) s).κ :=
            Finset.sum_le_sum fun t _ => by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (abs_wV_le s h ho t) ((KV (d := d) s).bound _) (norm_nonneg _)
                (by have := (KV (d := d) s).kappa_pos; positivity)
        _ = _ := by simp)

/-- The population term of `Zn_visits` is the whitened mean of `Λ`. -/
theorem integral_HfZ_vZ (hP : ∀ᵐ o ∂P, InCube o) (h : GammaV s d) :
    ∫ z, HfZ s h z • vZ s P cw z ∂(P.prod (slotQ k)) =
      WSp.toW (PwV s P cw) (∫ o, LamV s h o ∂P) := by
  have hint : Integrable (fun z => HfZ s h z • vZ s P cw z) (P.prod (slotQ k)) := by
    refine Integrable.of_bound ((measurable_HfZ s h).stronglyMeasurable.smul
      (stronglyMeasurable_vZ s P cw)).aestronglyMeasurable
      ((k + 1) * (2 * ((KV (d := d) s).κ * ‖h‖)) * Vbd s P cw) ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · exact hP.mono fun o ho => Eventually.of_forall fun t => by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul ?_ (norm_vZ_le s P cw _) (norm_nonneg _) (by
          have := (KV (d := d) s).kappa_pos; positivity)
        simp only [HfZ, abs_mul]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |iota s h t (o.1 t) - nextVal (iota s h) o t|
            ≤ |iota s h t (o.1 t)| + |nextVal (iota s h) o t| := abs_sub _ _
          _ ≤ _ := by linarith [abs_iota_le s h t (ho t), abs_nextVal_le s h ho t]
    · exact measurableSet_le (((measurable_HfZ s h).stronglyMeasurable.smul
        (stronglyMeasurable_vZ s P cw)).norm.measurable) measurable_const
  rw [integral_prod _ hint]
  simp_rw [slot_identity]
  exact ((WSp.toWL (PwV s P cw) : GammaV s d →L[ℝ] WSp (PwV s P cw)).integral_comp_comm
    (integrable_LamV s P hP h))

-- ---- \ref{lem:bellman-chevet} (`Z_n`'s `δ`-supremum) ----
--> $Z_n := \sup_{\delta \in \mathcal{G},\, h \in \mathcal{H}}|(\hP - \P)\inner{\delta}{\Lambda_O(h)}|$, $\mathcal{G} := \{\delta \in \Gamma : \|\delta\|_{P,w} \le 1\}$
/-- **The `δ`-supremum of the printed `Z_n`** at a sample `o` and `h`: `\sup_{‖δ‖_{P,w} ≤ 1}(\hP − \P)⟨δ, Λ_O(h)⟩`
is `n⁻¹` times the norm bounded in `Zn_visits`. (`𝒢` is symmetric, so this is also the supremum of the
absolute value.) -/
theorem Zn_delta_sup (hP : ∀ᵐ o ∂P, InCube o) {n : ℕ} (hn : 0 < n) (o : Fin n → Obs k d) (h : GammaV s d) :
    sSup ((fun δ : GammaV s d => (n : ℝ)⁻¹ * ∑ i, ⟪δ, LamV s h (o i)⟫_ℝ -
        ∫ x, ⟪δ, LamV s h x⟫_ℝ ∂P) '' {δ | cw.form (KV s) (mV P) δ δ ≤ 1}) =
      (n : ℝ)⁻¹ * ‖∑ i, (WSp.toW (PwV s P cw) (LamV s h (o i)) -
        ∫ z, HfZ s h z • vZ s P cw z ∂(P.prod (slotQ k)))‖ := by
  set u : GammaV s d := (n : ℝ)⁻¹ • ∑ i, LamV s h (o i) - ∫ x, LamV s h x ∂P
  have hf : (fun δ : GammaV s d => (n : ℝ)⁻¹ * ∑ i, ⟪δ, LamV s h (o i)⟫_ℝ -
      ∫ x, ⟪δ, LamV s h x⟫_ℝ ∂P) = fun δ => ⟪δ, u⟫_ℝ := by
    funext δ
    rw [integral_inner (integrable_LamV s P hP h) δ]
    simp only [u, inner_sub_right, inner_smul_right, inner_sum]
  rw [hf, CurvWeight.dualNorm_eq, integral_HfZ_vZ s P cw hP h]
  simp only [u, map_sub, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ)⁻¹ • ∑ i, WSp.toW (PwV s P cw) (LamV s h (o i)) -
      WSp.toW (PwV s P cw) (∫ x, LamV s h x ∂P) =
      (n : ℝ)⁻¹ • (∑ i, WSp.toW (PwV s P cw) (LamV s h (o i)) -
        n • WSp.toW (PwV s P cw) (∫ x, LamV s h x ∂P)) by
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul],
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by exact_mod_cast hn))]

theorem stronglyMeasurable_featV : StronglyMeasurable (featV s (d := d)) := by
  have hslot : ∀ z : ZV d, featV s z = featV s (z.1, ((slotOf k z.2 : Fin (k + 1)) : ℕ)) :=
    fun z => by unfold featV; rw [slotOf_val]
  have e : featV s (d := d) = ∑ t : Fin (k + 1),
      Set.indicator {z : ZV d | slotOf k z.2 = t} (fun z => featV s (z.1, (t : ℕ))) := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single (slotOf k z.2) (fun b _ hb => indicator_of_notMem
        (by show ¬ slotOf k z.2 = b; exact fun h => hb h.symm) _)
        (fun h => absurd (Finset.mem_univ _) h),
      indicator_of_mem (show slotOf k z.2 = slotOf k z.2 from rfl), hslot z]
  rw [e]
  exact Finset.stronglyMeasurable_sum _ fun t _ =>
    ((continuous_featV_slot s t).comp_stronglyMeasurable measurable_fst.stronglyMeasurable).indicator
      ((measurable_slotOf.comp measurable_snd) (measurableSet_singleton t))

open Chevet BanachChevet in
-- ---- \ref{lem:bellman-chevet}, with the printed (unweighted) `d_η` ----
/-- **`Zn_visits` with the printed `d_η = tr(ΣC⁻¹)`** (`c1`: `w ≡ 1`, `c1.c = η_Γ`), for curvature
`w₀ ∈ [a, W]`: the bound holds with `d_η^w ≤ max(a⁻¹, c₁/c)·d_η`. -/
theorem Zn_visits_print {n : ℕ} (c1 : CurvWeight (ZV d)) (h1 : ∀ z, c1.w z = 1) {a : ℝ}
    (ha : 0 < a) (hwa : ∀ z, a ≤ cw.w z)
    (hs : ℕ → GammaV s d) {M : ℝ} (hM : 0 < M)
    (hHb : ∀ j z, |HfZ s (hs j) z| ≤ M) {A α : ℝ} (hA : 0 ≤ A) (hα : α < 1)
    (hent : ∀ (z : Fin n → Obs k d × Fin (k + 1)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ∀ ε > 0,
        metricEntropy ε (wImageN (fun j => HfZ s (hs j)) z p) ≤ A * ε ^ (-(2 * α))) :
    ∫ o, ⨆ j, ‖∑ i, (WSp.toW (PwV s P cw) (LamV s (hs j) (o i)) -
        ∫ z, HfZ s (hs j) z • vZ s P cw z ∂(P.prod (slotQ k)))‖ ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * cAbs⁻¹ * Kgauss M A α *
        Real.sqrt (n * (max a⁻¹ (c1.c / cw.c) * c1.dEff (KV s) (mV P))) := by
  refine (Zn_visits s P cw hs hM hHb hA hα hent).trans ?_
  have hK : 0 ≤ 2 * cAbs⁻¹ * Kgauss M A α := by
    have := Kgauss_nonneg (A := A) hM.le hα
    have : 0 < cAbs := cAbs_pos
    positivity
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK
  exact mul_le_mul_of_nonneg_left
    (CurvWeight.dEff_two_sided (KV s) (mV P) (stronglyMeasurable_featV s).aestronglyMeasurable
      cw c1 ha hwa h1).2 (Nat.cast_nonneg n)

end VisitHilbert
end SurvivalDynamics

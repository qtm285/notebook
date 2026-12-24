import VisitEntropy
import VisitE4b

/-!
# E4b2b: `e₄`, `h3d` and `r34` at visits

* `separableSpace_GammaV`: `Γ = ⊕_t U_{s,t}` is separable. The single-slot Fourier generators
  `ι_t reRep_k`, `ι_t imRep_k` are countable, and their span is dense because the coordinates
  `a_k` separate points (`norm_toPerp`).
* `dense_ball_family`: a countable family `h_j` in the `(K+1)`-ball that is dense in the `K`-ball.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace VisitHilbert

open MixSob Chevet BanachChevet

variable (s : ℝ) [Fact (1 / 2 < s)] {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- The countable generating set `\{ι_t reRep_j, ι_t imRep_j\}`. -/
def genV : Set (GammaV s d) :=
  ⋃ t : Fin (k + 1), ⋃ j : Fin (d t) → ℤ,
    {PiLp.single 2 t (reRep s (d t) j), PiLp.single 2 t (imRep s (d t) j)}

theorem genV_countable : (genV (d := d) s).Countable :=
  countable_iUnion fun _ => countable_iUnion fun _ => (countable_singleton _).insert _

/-- **The generators' span is dense**: `(span genV)ᗮ = ⊥`. -/
theorem span_genV_orthogonal : (Submodule.span ℝ (genV (d := d) s))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hslot : ∀ t, v.ofLp t = 0 := fun t => by
    have hc : ∀ j, coord s (d t) j (v.ofLp t) = 0 := fun j => by
      have hre : ⟪reRep s (d t) j, v.ofLp t⟫_ℝ = 0 := by
        have := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
          (mem_iUnion₂.mpr ⟨t, j, Or.inl rfl⟩ : PiLp.single 2 t (reRep s (d t) j) ∈ genV s)) hv
        rwa [real_inner_comm, inner_single, real_inner_comm] at this
      have him : ⟪imRep s (d t) j, v.ofLp t⟫_ℝ = 0 := by
        have := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
          (mem_iUnion₂.mpr ⟨t, j, Or.inr rfl⟩ : PiLp.single 2 t (imRep s (d t) j) ∈ genV s)) hv
        rwa [real_inner_comm, inner_single, real_inner_comm] at this
      rw [inner_reRep] at hre; rw [inner_imRep] at him
      exact Complex.ext hre him
    have h0 : (toPerp s (v.ofLp t) : realSub (d t)) = 0 := by
      ext j; have := hc j; rw [coord_apply] at this; simpa using this
    rw [← norm_eq_zero, ← norm_toPerp]
    have : toPerp s (v.ofLp t) = 0 := Subtype.ext h0
    rw [this, norm_zero]
  ext t
  simp [hslot t]

/-- **`Γ` is separable.** -/
instance separableSpace_GammaV : TopologicalSpace.SeparableSpace (GammaV s d) := by
  have hsep : TopologicalSpace.IsSeparable
      ((Submodule.span ℝ (genV (d := d) s)).topologicalClosure : Set (GammaV s d)) := by
    rw [Submodule.topologicalClosure_coe]
    exact ((genV_countable s).isSeparable.span).closure
  rw [Submodule.topologicalClosure_eq_top_iff.mpr (span_genV_orthogonal s)] at hsep
  exact TopologicalSpace.isSeparable_univ_iff.mp (by simpa using hsep)

/-- **A countable family in the `(K+1)`-ball, dense in the `K`-ball.** -/
theorem dense_ball_family {K : ℝ} (hK : 0 ≤ K) :
    ∃ hs : ℕ → GammaV s d, (∀ j, ‖hs j‖ ≤ K + 1) ∧
      ∀ h : GammaV s d, ‖h‖ ≤ K → ∀ ε > 0, ε < 1 → ∃ j, ‖h - hs j‖ < ε := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (GammaV s d)
  classical
  refine ⟨fun j => if ‖u j‖ ≤ K + 1 then u j else 0, fun j => ?_, fun h hh ε hε hε1 => ?_⟩
  · dsimp only
    split_ifs with hj
    · exact hj
    · rw [norm_zero]; linarith
  · obtain ⟨j, hj⟩ := hu.exists_mem_open Metric.isOpen_ball ⟨h, Metric.mem_ball_self hε⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hj
    have hn : ‖u j‖ ≤ K + 1 := by
      have := norm_sub_le h (h - u j)
      rw [sub_sub_cancel] at this
      linarith
    exact ⟨j, by simp only [hn, ↓reduceIte]; exact hj⟩

/-! ## `(\hat L − L)h` as a centred sample mean -/

variable (P : Measure (Obs k d)) [IsProbabilityMeasure P] (cw : CurvWeight (ZV d))

/-- **On the cube, `(L_{\hP} − L_\P)h = n⁻¹∑_iΛ_{O_i}(h) − \PΛ(h)`.** -/
theorem L_diff_eq {n : ℕ} (o : Fin n → Obs k d) (ho : ∀ i, InCube (o i)) (hP : ∀ᵐ x ∂P, InCube x)
    (h : GammaV s d) :
    LV s (empQ o) (ae_empQ ho) h - LV s P hP h =
      (n : ℝ)⁻¹ • ∑ i, LamV s h (o i) - ∫ x, LamV s h x ∂P := by
  refine ext_inner_left ℝ fun δ => ?_
  rw [inner_sub_right, inner_LV, inner_LV, integral_empQ_eq, inner_sub_right, inner_smul_right,
    inner_sum, ← integral_inner (integrable_LamV s P hP h)]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => (inner_LamV s δ h (ho i)).symm
  · exact integral_congr_ae (hP.mono fun x hx => (inner_LamV s δ h hx).symm)

/-- **Whitened**: `‖(L_{\hP} − L_\P)h‖_{C_w⁻¹} = n⁻¹‖∑_i(\widetildeΛ_{O_i}(h) − \P[H_hv])‖`. -/
theorem norm_toW_Ldiff {n : ℕ} (hn : 0 < n) (o : Fin n → Obs k d) (ho : ∀ i, InCube (o i))
    (hP : ∀ᵐ x ∂P, InCube x) (h : GammaV s d) :
    ‖WSp.toW (PwV s P cw) (LV s (empQ o) (ae_empQ ho) h - LV s P hP h)‖ =
      (n : ℝ)⁻¹ * ‖∑ i, (WSp.toW (PwV s P cw) (LamV s h (o i)) -
        ∫ z, HfZ s h z • vZ s P cw z ∂(P.prod (slotQ k)))‖ := by
  rw [L_diff_eq s P o ho hP h, map_sub, map_smul, map_sum, integral_HfZ_vZ s P cw hP h]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← norm_smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  congr 1
  rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- **A supremum over a dense family controls the ball**: if `‖A x‖ ≤ C‖x‖` (`A` linear) and `h_j`
is dense in the `K`-ball, then `‖Ah‖ ≤ \sup_j ‖Ah_j‖` for `‖h‖ ≤ K`. -/
theorem le_iSup_of_dense {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ[ℝ] F) {C : ℝ} (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    (hs : ℕ → E) {K : ℝ} (hb : ∀ j, ‖hs j‖ ≤ K + 1)
    {h : E} (hd : ∀ ε > 0, ε < 1 → ∃ j, ‖h - hs j‖ < ε) :
    ‖A h‖ ≤ ⨆ j, ‖A (hs j)‖ := by
  have hbdd : BddAbove (range fun j => ‖A (hs j)‖) :=
    ⟨|C| * (K + 1), by
      rintro _ ⟨j, rfl⟩
      exact (hA _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hb j) (abs_nonneg C)))⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set C' := |C| + 1
  have hC' : 0 < C' := by positivity
  obtain ⟨j, hj⟩ := hd (min (ε / C') (1 / 2)) (lt_min (by positivity) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  have h1 : ‖A h‖ ≤ ‖A (hs j)‖ + ‖A (h - hs j)‖ := by
    rw [map_sub]; have := norm_sub_norm_le (A h) (A (hs j)); linarith
  have h2 : ‖A (h - hs j)‖ < ε := by
    refine (hA _).trans_lt ?_
    calc C * ‖h - hs j‖ ≤ C' * ‖h - hs j‖ :=
          mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by simp [C'])) (norm_nonneg _)
      _ < C' * (ε / C') := mul_lt_mul_of_pos_left (hj.trans_le (min_le_left _ _)) hC'
      _ = ε := by field_simp
  have h3 : ‖A (hs j)‖ ≤ ⨆ j, ‖A (hs j)‖ := le_ciSup hbdd j
  linarith

/-! ## The envelope on `𝒟_n − q_n` (constant extraction, as for `‖q_n‖`) -/

/-- **`‖φ − q‖` is bounded on `𝒟_n`**: `D_{Φ^*}(L_\Pφ, u^⋆) ≤ r₀`, `ρ(φ) ≤ M_ρ`, and the anchor's
`ρ(q) ≤ R` and `‖L_\P q − u^⋆‖_{P,w,*} ≤ τ` give
`‖φ − q‖ ≤ (M_ρ + R + 1) + ‖𝟙‖((\sqrt{2(1+α)r₀} + τ)\sqrt{N₂} + ‖𝟙‖C_L(M_ρ + R + 1))/p`. -/
theorem envelope_V (hP : ∀ᵐ x ∂P, InCube x) (hp : 0 < ∫ o, ind (regB o (Fin.last k)) ∂P)
    {F : GammaV s d → ℝ≥0∞} (hconv : StrongConvE 0 F) (hlsc : LowerSemicontinuous F) {η : ℝ}
    (hη : 0 < η) {γt g : GammaV s d} (hg : IsSubgrad F γt g) {supn Qc : GammaV s d → ℝ}
    {κ ε₀ α : ℝ} (hSQ : SupQuad supn Qc κ) (hε₀ : 0 < ε₀) (hα0 : 0 ≤ α)
    (hT : TaylorTwoPoint F γt supn Qc ε₀ α) {q φ : GammaV s d} {R Mρ τ N₂ : ℝ} (hτ : 0 ≤ τ)
    (hq : rhoV s q ≤ R)
    (h3a : ∀ δ, ⟪δ, LV s P hP q - (g + η • γt)⟫_ℝ ≤ τ * Real.sqrt (Qc δ + η * ‖δ‖ ^ 2))
    (hφD : bregConjAt (withRidge F η) γt (g + η • γt) (LV s P hP φ) ≤ ε₀ ^ 2 / (4 * κ ^ 2) * η)
    (hφρ : rhoV s φ ≤ Mρ) (hN : Qc (oneV s) + η * ‖oneV (d := d) s‖ ^ 2 ≤ N₂)
    (hNneg : Qc (-oneV s) = Qc (oneV s)) :
    ‖φ - q‖ ≤ (Mρ + R + 1) + ‖oneV (d := d) s‖ *
      (((Real.sqrt (2 * (1 + α) * (ε₀ ^ 2 / (4 * κ ^ 2) * η)) + τ) * Real.sqrt N₂ +
        ‖oneV (d := d) s‖ * (CLV s P * (Mρ + R + 1))) / ∫ o, ind (regB o (Fin.last k)) ∂P) := by
  have hκ := hSQ.kappa_pos
  set r₀ := ε₀ ^ 2 / (4 * κ ^ 2) * η
  have hr₀ : 0 < r₀ := by positivity
  set us := g + η • γt
  have hw : ∀ δ, ⟪δ, LV s P hP φ - us⟫_ℝ ≤ Real.sqrt (2 * (1 + α) * r₀) *
      Real.sqrt (Qc δ + η * ‖δ‖ ^ 2) := fun δ =>
    dualN_le hconv hlsc hη hg hSQ hε₀ hα0 hT (LV s P hP φ - us) hr₀
      (by rw [add_sub_cancel]; exact hφD) le_rfl δ
  have hsN : Real.sqrt (Qc (oneV s) + η * ‖oneV (d := d) s‖ ^ 2) ≤ Real.sqrt N₂ := Real.sqrt_le_sqrt hN
  have hρ : rhoV s (φ - q) ≤ Mρ + R :=
    (map_sub_le_add _ _ _).trans (add_le_add hφρ hq)
  refine norm_le_of_rho_inner s P hP hp hρ (abs_le.mpr ⟨?_, ?_⟩)
  · have h1 := hw (-oneV s)
    have h2 := h3a (oneV s)
    rw [inner_neg_left, hNneg, norm_neg] at h1
    rw [map_sub, inner_sub_right]
    have e : ⟪oneV (d := d) s, LV s P hP φ⟫_ℝ = ⟪oneV (d := d) s, LV s P hP φ - us⟫_ℝ +
        ⟪oneV (d := d) s, us⟫_ℝ := by rw [inner_sub_right]; ring
    have e' : ⟪oneV (d := d) s, LV s P hP q⟫_ℝ = ⟪oneV (d := d) s, LV s P hP q - us⟫_ℝ +
        ⟪oneV (d := d) s, us⟫_ℝ := by rw [inner_sub_right]; ring
    rw [e, e']
    have := mul_le_mul_of_nonneg_left hsN (Real.sqrt_nonneg (2 * (1 + α) * r₀))
    have := mul_le_mul_of_nonneg_left hsN hτ
    nlinarith
  · have h1 := hw (oneV s)
    have h2 := h3a (-oneV s)
    rw [inner_neg_left, hNneg, norm_neg] at h2
    rw [map_sub, inner_sub_right]
    have e : ⟪oneV (d := d) s, LV s P hP φ⟫_ℝ = ⟪oneV (d := d) s, LV s P hP φ - us⟫_ℝ +
        ⟪oneV (d := d) s, us⟫_ℝ := by rw [inner_sub_right]; ring
    have e' : ⟪oneV (d := d) s, LV s P hP q⟫_ℝ = ⟪oneV (d := d) s, LV s P hP q - us⟫_ℝ +
        ⟪oneV (d := d) s, us⟫_ℝ := by rw [inner_sub_right]; ring
    rw [e, e']
    have := mul_le_mul_of_nonneg_left hsN (Real.sqrt_nonneg (2 * (1 + α) * r₀))
    have := mul_le_mul_of_nonneg_left hsN hτ
    nlinarith

/-! ## The rate of `e₄` -/

theorem abs_wV_le_global (h : GammaV s d) (o : Obs k d) (t : Fin (k + 1)) :
    |wV s h o t| ≤ 2 * (kapStar s d * ‖h‖) := by
  unfold wV
  rw [abs_mul]
  have h1 := abs_iota_le_global s h t (o.1 t)
  have h2 : |nextVal (iota s h) o t| ≤ kapStar s d * ‖h‖ := by
    unfold nextVal; split_ifs
    · exact abs_iota_le_global s h _ _
    · rw [abs_zero]; exact mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (norm_nonneg _)
  have h3 : |iota s h t (o.1 t) - nextVal (iota s h) o t| ≤ 2 * (kapStar s d * ‖h‖) := by
    have := abs_sub (iota s h t (o.1 t)) (nextVal (iota s h) o t); linarith
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_ind_le _)).trans h3

theorem norm_toW_LamV_le (h : GammaV s d) (o : Obs k d) :
    ‖WSp.toW (PwV s P cw) (LamV s h o)‖ ≤
      (k + 1) * (2 * (kapStar s d * ‖h‖) * Vbd s P cw) := by
  unfold LamV
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ t : Fin (k + 1), ‖WSp.toW (PwV s P cw) (wV s h o t • featV s (stateZ t o))‖ ≤
      2 * (kapStar s d * ‖h‖) * Vbd s P cw := fun t => by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    have hκ : 0 ≤ kapStar s d := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    exact mul_le_mul (abs_wV_le_global s h o t) (norm_wfeat_le s P cw _) (norm_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg hκ (norm_nonneg _)))
  refine (Finset.sum_le_sum fun t _ => this t).trans (le_of_eq ?_)
  simp

/-- **`e₄` vanishes**: `n⁻¹\sup_j‖∑_i(\widetildeΛ_{O_i}(h_j) − \P[H_{h_j}v])‖/\sqrt{η_n} → 0` in
probability, for a countable family in a ball, when `d_η(1)/(nη_n) → 0`. -/
theorem Ldiff_vanish (hDS : DualSudakov) (hP : ∀ᵐ x ∂P, InCube x) (hs : ℕ → GammaV s d) {Kb : ℝ}
    (hKb : 0 < Kb) (hb : ∀ j, ‖hs j‖ ≤ Kb) {η : ℕ → ℝ} (hη : ∀ n, 0 < η n)
    (cw : ℕ → CurvWeight (ZV d)) {a₀ : ℝ} (ha₀ : 0 < a₀) (hwa : ∀ n z, a₀ ≤ (cw n).w z)
    (hc : ∀ n, (cw n).c = η n)
    (hrate : Tendsto (fun n : ℕ => (oneW (d := d) (hη n)).dEff (KV s) (mV P) / (n * η n)) atTop
      (𝓝 0)) :
    VanishesInProb (fun n => Measure.pi fun _ : Fin n => P) fun n o => ENNReal.ofReal
      ((n : ℝ)⁻¹ * (⨆ j, ‖∑ i, (WSp.toW (PwV s P (cw n)) (LamV s (hs j) (o i)) -
        ∫ z, HfZ s (hs j) z • vZ s P (cw n) z ∂(P.prod (slotQ k)))‖) / Real.sqrt (η n)) := by
  have := isFiniteMeasure_mV P
  have hs0 : 0 < s := by linarith [(Fact.out : 1 / 2 < s)]
  set α := (1 / (2 * s) + 1) / 2
  have hα1 : 1 / (2 * s) < α := by
    have : 1 / (2 * s) < 1 := by rw [div_lt_one (by positivity)]; linarith [(Fact.out : 1 / 2 < s)]
    simp only [α]; linarith
  have hα : α < 1 := by
    have : 1 / (2 * s) < 1 := by rw [div_lt_one (by positivity)]; linarith [(Fact.out : 1 / 2 < s)]
    simp only [α]; linarith
  obtain ⟨A, hA, hent⟩ := hent_V s hDS hKb hα1 (d := d)
  set M := 2 * ((k : ℝ) + 1) * kapStar s d * Kb + 1
  have hκ : 0 ≤ kapStar s d := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hM : 0 < M := by positivity
  have hHb : ∀ j z, |HfZ s (hs j) z| ≤ M := fun j z =>
    (abs_HfZ_le s (hs j) z).trans (by
      have := mul_le_mul_of_nonneg_left (hb j) (by positivity : (0:ℝ) ≤ 2 * ((k : ℝ) + 1) * kapStar s d)
      simp only [M]; linarith)
  set Kg := 2 * cAbs⁻¹ * Kgauss M A α
  have hKg : 0 ≤ Kg := by
    have := Kgauss_nonneg (A := A) hM.le hα; have : 0 < cAbs := cAbs_pos; positivity
  set L := max a₀⁻¹ 1
  set S := fun n (o : Fin n → Obs k d) (j : ℕ) =>
    ‖∑ i, (WSp.toW (PwV s P (cw n)) (LamV s (hs j) (o i)) -
      ∫ z, HfZ s (hs j) z • vZ s P (cw n) z ∂(P.prod (slotQ k)))‖
  set B := fun n : ℕ => (n : ℝ) * ((k + 1) * (2 * (kapStar s d * Kb) * Vbd s P (cw n)) +
    M * Vbd s P (cw n))
  have hSb : ∀ n o j, S n o j ≤ B n := fun n o j => by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖WSp.toW (PwV s P (cw n)) (LamV s (hs j) (o i)) -
        ∫ z, HfZ s (hs j) z • vZ s P (cw n) z ∂(P.prod (slotQ k))‖ ≤
        (k + 1) * (2 * (kapStar s d * Kb) * Vbd s P (cw n)) + M * Vbd s P (cw n) := fun i => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_toW_LamV_le s P (cw n) (hs j) (o i)).trans ?_
        have hV : 0 ≤ Vbd s P (cw n) := by
          unfold Vbd; have := (KV (d := d) s).kappa_pos; positivity
        gcongr; exact hb j
      · refine (norm_integral_le_of_norm_le_const (C := M * Vbd s P (cw n))
          (Eventually.of_forall fun z => ?_)).trans (le_of_eq (by simp))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hHb j z) (norm_vZ_le s P (cw n) z) (norm_nonneg _) hM.le
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]
  have hbdd : ∀ n o, BddAbove (range (S n o)) := fun n o => ⟨B n, by rintro _ ⟨j, rfl⟩; exact hSb n o j⟩
  have hSm : ∀ n j, Measurable fun o : Fin n → Obs k d => S n o j := fun n j => by
    have hx := (WSp.toWL (PwV s P (cw n))).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_LamV s (hs j))
    refine (StronglyMeasurable.norm ?_).measurable
    set c := ∫ z, HfZ s (hs j) z • vZ s P (cw n) z ∂(P.prod (slotQ k))
    have := Finset.stronglyMeasurable_sum
      (f := fun i (o : Fin n → Obs k d) => WSp.toW (PwV s P (cw n)) (LamV s (hs j) (o i)) - c)
      Finset.univ fun i _ => (hx.comp_measurable (measurable_pi_apply i)).sub stronglyMeasurable_const
    convert this using 1
    funext o; rw [Finset.sum_apply]
  set X := fun n (o : Fin n → Obs k d) => (n : ℝ)⁻¹ * (⨆ j, S n o j) / Real.sqrt (η n)
  have hsup0 : ∀ n o, 0 ≤ ⨆ j, S n o j := fun n o =>
    (norm_nonneg _).trans (le_ciSup (hbdd n o) 0)
  have hX0 : ∀ n o, 0 ≤ X n o := fun n o => by
    have := hsup0 n o; simp only [X]; positivity
  have hXi : ∀ n, Integrable (X n) (Measure.pi fun _ : Fin n => P) := fun n =>
    Integrable.of_bound
      ((measurable_const.mul (Measurable.iSup fun j => hSm n j)).div_const _).aestronglyMeasurable
      ((n : ℝ)⁻¹ * B n / Real.sqrt (η n)) (Eventually.of_forall fun o => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX0 n o)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ciSup_le fun j => hSb n o j) (by positivity)) (Real.sqrt_nonneg _))
  refine vanishes_of_integral _ hX0 hXi ?_
  have hlim : Tendsto (fun n : ℕ => Kg * Real.sqrt (L * ((oneW (d := d) (hη n)).dEff (KV s) (mV P) /
      (n * η n)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => L * ((oneW (d := d) (hη n)).dEff (KV s) (mV P) / (n * η n)))
        atTop (𝓝 0) := by simpa using hrate.const_mul L
    simpa using ((Real.continuous_sqrt.tendsto 0).comp h0).const_mul Kg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => integral_nonneg (hX0 n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : 0 ≤ (oneW (d := d) (hη n)).dEff (KV s) (mV P) := dEff_nonneg s _ _
  have hZ := Zn_visits_print_ae s P (cw n) (n := n) (oneW (hη n)) (fun _ => rfl) ha₀ (hwa n) hs hM
    hHb hA hα hP (fun z hz p hp hp1 ε hε => hent hs (fun j => hb j) (n := n) z hz p hp hp1 ε hε)
  have hcc : (oneW (d := d) (hη n)).c / (cw n).c = 1 := by rw [hc n]; exact div_self (hη n).ne'
  rw [hcc] at hZ
  have e : ∫ o, X n o ∂(Measure.pi fun _ : Fin n => P) =
      (n : ℝ)⁻¹ / Real.sqrt (η n) * ∫ o, ⨆ j, S n o j ∂(Measure.pi fun _ : Fin n => P) := by
    simp only [X]; rw [← integral_const_mul]; congr 1; funext o; ring
  rw [e]
  have hηn := hη n
  calc (n : ℝ)⁻¹ / Real.sqrt (η n) * ∫ o, ⨆ j, S n o j ∂(Measure.pi fun _ : Fin n => P)
      ≤ (n : ℝ)⁻¹ / Real.sqrt (η n) *
          (Kg * Real.sqrt (n * (L * (oneW (d := d) (hη n)).dEff (KV s) (mV P)))) :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = Kg * Real.sqrt (L * ((oneW (d := d) (hη n)).dEff (KV s) (mV P) / (n * η n))) := by
        have hL : 0 ≤ L := le_max_of_le_right zero_le_one
        rw [show ((n : ℝ))⁻¹ = (Real.sqrt n * Real.sqrt n)⁻¹ by rw [Real.mul_self_sqrt hn0.le],
          Real.sqrt_mul hn0.le, mul_div_assoc', Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ n * η n),
          Real.sqrt_mul hn0.le]
        have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
        have hsη : 0 < Real.sqrt (η n) := Real.sqrt_pos.mpr hηn
        field_simp

/-! ## `h3d` and `r34` -/

/-- **Sums of vanishing sequences vanish**: `P(X + Y ≥ ε) ≤ P(X ≥ ε/2) + P(Y ≥ ε/2)`. -/
theorem vanishes_add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Pn : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → ℝ} (hX0 : ∀ n ω, 0 ≤ X n ω) (hY0 : ∀ n ω, 0 ≤ Y n ω)
    (hX : VanishesInProb Pn fun n ω => ENNReal.ofReal (X n ω))
    (hY : VanishesInProb Pn fun n ω => ENNReal.ofReal (Y n ω)) :
    VanishesInProb Pn fun n ω => ENNReal.ofReal (X n ω + Y n ω) := by
  intro ε hε
  have hε2 : (0 : ℝ≥0) < ε / 2 := by positivity
  have hsub : ∀ n, {ω | (ε : ℝ≥0∞) ≤ ENNReal.ofReal (X n ω + Y n ω)} ⊆
      {ω | ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (X n ω)} ∪
        {ω | ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (Y n ω)} := fun n ω hω => by
    simp only [mem_ofPred_eq, mem_union, ← ENNReal.ofReal_coe_nnreal] at hω ⊢
    rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (hX0 n ω) (hY0 n ω))] at hω
    rw [ENNReal.ofReal_le_ofReal_iff (hX0 n ω), ENNReal.ofReal_le_ofReal_iff (hY0 n ω)]
    by_contra h
    push Not at h
    have : ((ε / 2 : ℝ≥0) : ℝ) = (ε : ℝ) / 2 := by simp
    rw [this] at h
    linarith [h.1, h.2]
  have h := (hX _ hε2).add (hY _ hε2)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)

-- ---- \ref{thm:bellman-balancing} (A3), the `\mathcal D_n` fluctuation ----
-- > \sup_{\phi \in \mathcal{D}_n}\bigl\|(L_{\hP} - L_{\P})(\phi - q)\bigr\|_{P,w,*}
/-- **`h3d` with `e₄ = \sup_j‖(L̂ − L)h_j‖_{C_w⁻¹}`**: for every `h` in the `K`-ball (`h = φ − q`,
by `envelope_V`) and every `δ`, `⟪δ, (L̂ − L)h⟫ ≤ e₄·\sqrt{Q(δ) + η‖δ‖²}` on the tube. -/
theorem h3d_V {χ : Dispersion} {cχ Cχ Lχ : ℝ} {U₁ : Set ℝ} (hχ : ChiNear χ U₁ cχ Cχ Lχ)
    {γt : GammaV s d} {η : ℝ} (hη : 0 < η) (hU : ∀ z, (KV s).ev γt z ∈ U₁)
    (Δ : GammaV s d →ₗ[ℝ] GammaV s d) {C : ℝ} (hΔ : ∀ x, ‖Δ x‖ ≤ C * ‖x‖)
    (hs : ℕ → GammaV s d) {K : ℝ} (hb : ∀ j, ‖hs j‖ ≤ K + 1) {h : GammaV s d}
    (hd : ∀ ε > 0, ε < 1 → ∃ j, ‖h - hs j‖ < ε) (δ : GammaV s d) :
    ⟪δ, Δ h⟫_ℝ ≤ (⨆ j, ‖WSp.toW (PwV s P (curvW s hχ γt hη)) (Δ (hs j))‖) *
      Real.sqrt (curvQ (KV s) χ (mV P) γt δ + η * ‖δ‖ ^ 2) := by
  have := isFiniteMeasure_mV P
  set Pw := PwV s P (curvW s hχ γt hη)
  have hA : ∀ x, ‖((WSp.toW Pw).toLinearMap ∘ₗ Δ) x‖ ≤ (Real.sqrt ‖Pw.op‖ * C) * ‖x‖ := fun x => by
    show ‖WSp.toW Pw (Δ x)‖ ≤ _
    refine (WSp.norm_toW_le Pw _).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hΔ x) (Real.sqrt_nonneg _)
  have hle := le_iSup_of_dense ((WSp.toW Pw).toLinearMap ∘ₗ Δ) hA hs hb hd
  refine (h3c_V s P hχ hη hU (Δ h) δ).trans ?_
  exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)

end VisitHilbert
end SurvivalDynamics

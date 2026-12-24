import VisitAnchor

/-!
# E4b (i): a uniform bound on `‖q_n‖`

The print (L5104) bounds `‖q_n‖_{\mathcal S} ≲ ‖\mathcal B q_n‖_m + ρ(q_n) = O(1)`. Here the same
`O(1)` comes from the two pieces of `q`:
* the `ρ`-part: `ρ(q_n) ≤ R_n ≤ \sqrt{½‖γψ‖² + ρ(φ^⋆)²}` (`population_bounds`);
* the constant part: `⟪𝟙, L(c𝟙)⟫ = c·\P(I_{K-1})` (`inner_one_L_one`, from `ell_const_one`), and
  `⟪𝟙, Lq_n⟫` is within `τN(𝟙)` of `⟪𝟙, u^⋆⟫` (`h3a` at `δ = ±𝟙`).

`norm_le_of_rho_inner`: `ρ(q) ≤ R` and `|⟪𝟙, Lq⟫| ≤ A` give
`‖q‖ ≤ (R + 1) + ‖𝟙‖(A + ‖𝟙‖C_L(R + 1))/p`, where `p = Q[I_{K-1}] > 0`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace CurvWeight

variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  {Z : Type*} [MeasurableSpace Z] (K : FeatureMap 𝒜 Z) (μ : Measure Z) [IsFiniteMeasure μ]
  (cw : CurvWeight Z)

/-- **Cauchy–Schwarz for the printed dual norm**: `⟪δ, u⟫ ≤ ‖u‖_{P,w,*}‖δ‖_{P,w}`, with
`‖u‖_{P,w,*} = ‖u‖_{C_w⁻¹}` (`dualNorm_eq`). -/
theorem inner_le_whiten (u δ : 𝒜) :
    ⟪δ, u⟫_ℝ ≤ ‖WSp.toW (cw.CinvPos K μ) u‖ * Real.sqrt (cw.form K μ δ δ) := by
  set a := (cw.Cw K μ).symm u
  have hu : cw.Cw K μ a = u := (cw.Cw K μ).apply_symm_apply u
  set P := cw.CwPos K μ
  have h1 : ⟪δ, u⟫_ℝ = ⟪WSp.toW P a, WSp.toW P δ⟫_ℝ := by
    rw [WSp.inner_def]
    show _ = ⟪cw.Cw K μ a, δ⟫_ℝ
    rw [hu, real_inner_comm]
  have h2 : ‖WSp.toW P a‖ = ‖WSp.toW (cw.CinvPos K μ) u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (WSp.toW P a)), ← Real.sqrt_sq (norm_nonneg
      (WSp.toW (cw.CinvPos K μ) u)), WSp.norm_sq, WSp.norm_sq]
    show Real.sqrt ⟪cw.Cw K μ a, a⟫_ℝ = Real.sqrt ⟪(cw.Cw K μ).symm u, u⟫_ℝ
    rw [hu, real_inner_comm]
  have h3 : ‖WSp.toW P δ‖ = Real.sqrt (cw.form K μ δ δ) := by
    rw [← Real.sqrt_sq (norm_nonneg (WSp.toW P δ)), WSp.norm_sq]
    show Real.sqrt ⟪cw.Cw K μ δ, δ⟫_ℝ = _
    rw [Cw_inner]
  rw [h1, ← h2, ← h3]
  exact real_inner_le_norm _ _

end CurvWeight

/-- **Markov**: nonnegative integrable `X_n` with `\E X_n → 0` vanish in probability. -/
theorem vanishes_of_integral {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n))
    [∀ n, IsFiniteMeasure (P n)]
    {X : (n : ℕ) → Ω n → ℝ} (hX0 : ∀ n ω, 0 ≤ X n ω) (hXi : ∀ n, Integrable (X n) (P n))
    (hE : Tendsto (fun n => ∫ ω, X n ω ∂(P n)) atTop (𝓝 0)) :
    VanishesInProb P fun n ω => ENNReal.ofReal (X n ω) := by
  intro ε hε
  have hεr : (0 : ℝ) < ε := hε
  have hb : ∀ n, P n {ω | (ε : ℝ≥0∞) ≤ ENNReal.ofReal (X n ω)} ≤
      ENNReal.ofReal ((∫ ω, X n ω ∂(P n)) / ε) := fun n => by
    have hset : {ω | (ε : ℝ≥0∞) ≤ ENNReal.ofReal (X n ω)} = {ω | (ε : ℝ) ≤ X n ω} := by
      ext ω
      simp only [mem_ofPred_eq, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal_iff (hX0 n ω)
    rw [hset]
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hX0 n)) (hXi n) (ε : ℝ)
    rw [ENNReal.ofReal_div_of_pos hεr, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [← ENNReal.ofReal_mul hεr.le]
      exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real] using hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hb
  simpa using ENNReal.tendsto_ofReal (hE.div_const (ε : ℝ))

namespace VisitHilbert

open MixSob

variable {k : ℕ} {d : Fin (k + 1) → ℕ}
variable (s : ℝ) [Fact (1 / 2 < s)]
variable (Q : Measure (Obs k d)) [IsFiniteMeasure Q] (hQ : ∀ᵐ o ∂Q, InCube o)

/-- `C_L` with `‖L_Q h‖ ≤ C_L‖h‖`. -/
def CLV : ℝ := (k + 1) * ((KV (d := d) s).κ * (2 * (KV (d := d) s).κ)) * (Q univ).toReal

theorem CLV_nonneg : 0 ≤ CLV (d := d) s Q := by
  simp only [CLV]; have := (KV (d := d) s).kappa_pos; positivity

theorem LV_le (h : GammaV s d) : ‖LV s Q hQ h‖ ≤ CLV s Q * ‖h‖ :=
  (LV_norm_le s Q hQ h).trans (le_of_eq (by simp only [fBound, CLV]; ring))

/-- `⟪𝟙, L(c𝟙)⟫ = c·Q[I_{K-1}]`. -/
theorem inner_one_L_one (c : ℝ) :
    ⟪oneV (d := d) s, LV s Q hQ (c • oneV s)⟫_ℝ = c * ∫ o, ind (regB o (Fin.last k)) ∂Q := by
  have h := ell_const_one s Q hQ 1
  simp only [DualData.ell, DualV, one_smul, one_mul] at h
  have h0 : ∫ o, iota s (oneV (d := d) s) 0 (o.1 0) ∂Q = (Q univ).toReal := by
    rw [show (Q univ).toReal = ∫ _o, (1 : ℝ) ∂Q by simp [Measure.real]]
    exact integral_congr_ae (hQ.mono fun o ho => iota_oneV s 0 (ho 0))
  have h1 : ⟪oneV (d := d) s, LV s Q hQ (oneV s)⟫_ℝ = ∫ o, ind (regB o (Fin.last k)) ∂Q := by
    have : (ℓ0V s Q hQ) (oneV s) = (Q univ).toReal := h0
    change (ℓ0V s Q hQ) (oneV s) - _ = _ at h
    rw [this] at h; linarith
  rw [map_smul, inner_smul_right, h1]

/-- **`‖q‖` from `ρ(q)` and `⟪𝟙, Lq⟫`.** -/
theorem norm_le_of_rho_inner (hp : 0 < ∫ o, ind (regB o (Fin.last k)) ∂Q) {q : GammaV s d}
    {R A : ℝ} (hR : rhoV s q ≤ R) (hA : |⟪oneV (d := d) s, LV s Q hQ q⟫_ℝ| ≤ A) :
    ‖q‖ ≤ (R + 1) + ‖oneV (d := d) s‖ *
      ((A + ‖oneV (d := d) s‖ * (CLV s Q * (R + 1))) / ∫ o, ind (regB o (Fin.last k)) ∂Q) := by
  set p := ∫ o, ind (regB o (Fin.last k)) ∂Q
  have hlt : ⨅ c : ℝ, ‖q - c • oneV s‖ < R + 1 := by rw [← rhoV_eq_iInf]; linarith
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hlt
  have hsplit : ⟪oneV (d := d) s, LV s Q hQ q⟫_ℝ =
      ⟪oneV (d := d) s, LV s Q hQ (q - c • oneV s)⟫_ℝ + c * p := by
    rw [← inner_one_L_one s Q hQ c, ← inner_add_right, ← map_add, sub_add_cancel]
  have hrest : |⟪oneV (d := d) s, LV s Q hQ (q - c • oneV s)⟫_ℝ| ≤
      ‖oneV (d := d) s‖ * (CLV s Q * (R + 1)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((LV_le s Q hQ _).trans (mul_le_mul_of_nonneg_left hc.le (CLV_nonneg s Q))) (norm_nonneg _))
  have hcp : |c| * p ≤ A + ‖oneV (d := d) s‖ * (CLV s Q * (R + 1)) := by
    have : c * p = ⟪oneV (d := d) s, LV s Q hQ q⟫_ℝ -
        ⟪oneV (d := d) s, LV s Q hQ (q - c • oneV s)⟫_ℝ := by linarith
    rw [← abs_of_pos hp, ← abs_mul, this]
    exact (abs_sub _ _).trans (add_le_add hA hrest)
  have hc' : |c| ≤ (A + ‖oneV (d := d) s‖ * (CLV s Q * (R + 1))) / p := by
    rw [le_div_iff₀ hp]; exact hcp
  calc ‖q‖ = ‖(q - c • oneV s) + c • oneV s‖ := by rw [sub_add_cancel]
    _ ≤ ‖q - c • oneV s‖ + |c| * ‖oneV (d := d) s‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (R + 1) + ((A + ‖oneV (d := d) s‖ * (CLV s Q * (R + 1))) / p) * ‖oneV (d := d) s‖ :=
        add_le_add hc.le (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))
    _ = _ := by ring

/-- **The anchor's norm**: `ρ(q) ≤ R`, `‖Lq − u‖_{P,w,*} ≤ τ`, `|⟪𝟙, u⟫| ≤ U` and
`N(𝟙)² ≤ N₂` give `‖q‖ ≤ (R+1) + ‖𝟙‖(U + τ\sqrt{N₂} + ‖𝟙‖C_L(R+1))/p`. -/
theorem anchor_norm_le (hp : 0 < ∫ o, ind (regB o (Fin.last k)) ∂Q) {q u : GammaV s d}
    {Qc : GammaV s d → ℝ} {η R τ U N₂ : ℝ} (hτ : 0 ≤ τ) (hR : rhoV s q ≤ R)
    (h3a : ∀ δ, ⟪δ, LV s Q hQ q - u⟫_ℝ ≤ τ * Real.sqrt (Qc δ + η * ‖δ‖ ^ 2))
    (hU : |⟪oneV (d := d) s, u⟫_ℝ| ≤ U)
    (hN : Qc (oneV s) + η * ‖oneV (d := d) s‖ ^ 2 ≤ N₂) (hNneg : Qc (-oneV s) = Qc (oneV s)) :
    ‖q‖ ≤ (R + 1) + ‖oneV (d := d) s‖ * ((U + τ * Real.sqrt N₂ +
      ‖oneV (d := d) s‖ * (CLV s Q * (R + 1))) / ∫ o, ind (regB o (Fin.last k)) ∂Q) := by
  refine norm_le_of_rho_inner s Q hQ hp hR (abs_le.mpr ⟨?_, ?_⟩)
  · have h := h3a (-oneV s)
    rw [inner_neg_left, inner_sub_right, hNneg, norm_neg] at h
    have hs : τ * Real.sqrt (Qc (oneV s) + η * ‖oneV (d := d) s‖ ^ 2) ≤ τ * Real.sqrt N₂ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) hτ
    have := neg_abs_le ⟪oneV (d := d) s, u⟫_ℝ
    linarith
  · have h := h3a (oneV s)
    rw [inner_sub_right] at h
    have hs : τ * Real.sqrt (Qc (oneV s) + η * ‖oneV (d := d) s‖ ^ 2) ≤ τ * Real.sqrt N₂ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN) hτ
    have := le_abs_self ⟪oneV (d := d) s, u⟫_ℝ
    linarith

/-! ## (ii) `Δ_n(q)` as a centred sample mean -/

/-- `h_{t+1}(X_{t+1})` through the (clamped) feature map; `0` at the last visit. -/
def nextEv (q : GammaV s d) (o : Obs k d) (t : Fin (k + 1)) : ℝ :=
  if ht : t.val + 1 < k + 1 then (KV s).ev q (stateZ ⟨t.val + 1, ht⟩ o) else 0

/-- The slot coefficient `a_t(O) = q_t(X_t) − q_{t+1}(X_{t+1}) − (k+1)^{-1}\dotχ(\tildeγ_t(X_t))`
(through the clamped feature map, so it is bounded everywhere). -/
def aCoef (q : GammaV s d) (dχ : ZV d → ℝ) (t : Fin (k + 1)) (o : Obs k d) : ℝ :=
  (KV s).ev q (stateZ t o) - nextEv s q o t - ((k : ℝ) + 1)⁻¹ * dχ (stateZ t o)

/-- `ξ(O) = ∑_t I_t a_t(O) k_{(X_t,t)}`. -/
def xiRaw (q : GammaV s d) (dχ : ZV d → ℝ) (o : Obs k d) : GammaV s d :=
  ∑ t, (ind (regB o t) * aCoef s q dχ t o) • featV s (stateZ t o)

theorem inner_xiRaw (q : GammaV s d) (dχ : ZV d → ℝ) (δ : GammaV s d) (o : Obs k d) :
    ⟪δ, xiRaw s q dχ o⟫_ℝ =
      ∑ t, ind (regB o t) * aCoef s q dχ t o * (KV s).ev δ (stateZ t o) := by
  simp only [xiRaw, inner_sum, inner_smul_right]
  rfl

theorem measurable_nextEv (q : GammaV s d) (t : Fin (k + 1)) :
    Measurable fun o : Obs k d => nextEv s q o t := by
  unfold nextEv
  split_ifs with ht
  · exact ((KV s).meas q).comp (measurable_stateZ _)
  · exact measurable_const

theorem measurable_aCoef (q : GammaV s d) {dχ : ZV d → ℝ} (hdχ : Measurable dχ) (t : Fin (k + 1)) :
    Measurable fun o : Obs k d => aCoef s q dχ t o :=
  ((((KV s).meas q).comp (measurable_stateZ t)).sub (measurable_nextEv s q t)).sub
    (measurable_const.mul (hdχ.comp (measurable_stateZ t)))

theorem abs_aCoef_le (q : GammaV s d) {dχ : ZV d → ℝ} {B : ℝ} (hB : ∀ z, |dχ z| ≤ B)
    (t : Fin (k + 1)) (o : Obs k d) :
    |aCoef s q dχ t o| ≤ 2 * ((KV (d := d) s).κ * ‖q‖) + B := by
  have h1 := (KV s).abs_ev_le q (stateZ t o)
  have h2 : |nextEv s q o t| ≤ (KV (d := d) s).κ * ‖q‖ := by
    unfold nextEv; split_ifs
    · exact (KV s).abs_ev_le q _
    · rw [abs_zero]; exact mul_nonneg (KV (d := d) s).kappa_pos.le (norm_nonneg _)
  have h3 : |((k : ℝ) + 1)⁻¹ * dχ (stateZ t o)| ≤ B := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
    have hk : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (stateZ t o))
    calc ((k : ℝ) + 1)⁻¹ * |dχ (stateZ t o)| ≤ 1 * B :=
          mul_le_mul hk (hB _) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  unfold aCoef
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **On the cube, `Fint` minus the gradient integrand is `⟪δ, ξ(O)⟫`.** -/
theorem Fint_sub_grad {o : Obs k d} (ho : InCube o) (q δ : GammaV s d) (dχ : ZV d → ℝ) :
    Fint s q δ o - ((k : ℝ) + 1)⁻¹ * ∑ t, ind (regB o t) * (dχ (stateZ t o) * (KV s).ev δ (stateZ t o)) =
      ⟪δ, xiRaw s q dχ o⟫_ℝ := by
  rw [inner_xiRaw, Finset.mul_sum, Fint, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hev : ∀ (g : GammaV s d) (t' : Fin (k + 1)), (KV s).ev g (stateZ t' o) = iota s g t' (o.1 t') :=
    fun g t' => ev_KV_pad s g t' (ho t')
  have hnext : nextVal (iota s q) o t = nextEv s q o t := by
    unfold nextVal nextEv; split_ifs with ht
    · exact (hev q _).symm
    · rfl
  simp only [wV, aCoef, hev, hnext]
  ring

theorem measurable_xiRaw (q : GammaV s d) {dχ : ZV d → ℝ} (hdχ : Measurable dχ) :
    StronglyMeasurable (xiRaw s q dχ) := by
  have := Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin (k + 1))) fun t _ =>
    ((measurable_ind_regB t).mul (measurable_aCoef s q hdχ t)).stronglyMeasurable.smul
      ((stronglyMeasurable_featV s).comp_measurable (measurable_stateZ t))
  convert this using 1
  funext o; rw [Finset.sum_apply]; rfl

theorem norm_xiRaw_le (q : GammaV s d) {dχ : ZV d → ℝ} {B : ℝ} (hB : ∀ z, |dχ z| ≤ B) (o : Obs k d) :
    ‖xiRaw s q dχ o‖ ≤ (k + 1) * ((2 * ((KV (d := d) s).κ * ‖q‖) + B) * (KV (d := d) s).κ) := by
  unfold xiRaw
  refine (norm_sum_le _ _).trans ?_
  have : ∀ t : Fin (k + 1), ‖(ind (regB o t) * aCoef s q dχ t o) • featV s (stateZ t o)‖ ≤
      (2 * ((KV (d := d) s).κ * ‖q‖) + B) * (KV (d := d) s).κ := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (abs_ind_le _)).trans
      (abs_aCoef_le s q hB t o)) ((KV s).bound _) (norm_nonneg _)
      ((abs_nonneg _).trans (abs_aCoef_le s q hB t o))
  refine (Finset.sum_le_sum fun t _ => this t).trans (le_of_eq ?_)
  simp

theorem integrable_xiRaw (Q : Measure (Obs k d)) [IsFiniteMeasure Q] (q : GammaV s d)
    {dχ : ZV d → ℝ} (hdχ : Measurable dχ) {B : ℝ} (hB : ∀ z, |dχ z| ≤ B) :
    Integrable (xiRaw s q dχ) Q :=
  Integrable.of_bound (measurable_xiRaw s q hdχ).aestronglyMeasurable _
    (Eventually.of_forall (norm_xiRaw_le s q hB))

/-- **`⟪δ, L_Q q − g_Q⟫ = ∫⟪δ, ξ⟫ dQ`**, for any `g_Q` with `⟪g_Q, δ⟫ = ∫\dotχ(\tildeγ)δ dm_Q`. -/
theorem inner_L_sub_grad (q : GammaV s d) {dχ : ZV d → ℝ} (hdχ : Measurable dχ) {B : ℝ}
    (hB : ∀ z, |dχ z| ≤ B) {gQ : GammaV s d}
    (hg : ∀ δ, ⟪gQ, δ⟫_ℝ = ∫ z, dχ z * (KV s).ev δ z ∂(mV Q)) (δ : GammaV s d) :
    ⟪δ, LV s Q hQ q - gQ⟫_ℝ = ∫ o, ⟪δ, xiRaw s q dχ o⟫_ℝ ∂Q := by
  have hfm : Measurable fun z => dχ z * (KV s).ev δ z := hdχ.mul ((KV s).meas δ)
  have hfb : ∀ z, |dχ z * (KV s).ev δ z| ≤ B * ((KV (d := d) s).κ * ‖δ‖) := fun z => by
    rw [abs_mul]
    exact mul_le_mul (hB z) ((KV s).abs_ev_le δ z) (abs_nonneg _)
      ((abs_nonneg _).trans (hB z))
  have hsum : ∀ t : Fin (k + 1), Integrable (fun o => ind (regB o t) *
      (dχ (stateZ t o) * (KV s).ev δ (stateZ t o))) Q := fun t =>
    Integrable.of_bound ((measurable_ind_regB t).mul (hfm.comp (measurable_stateZ t))).aestronglyMeasurable
      (B * ((KV (d := d) s).κ * ‖δ‖)) (Eventually.of_forall fun o => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_ind_le _)).trans (hfb _))
  rw [inner_sub_right, inner_LV, real_inner_comm, hg, integral_mV Q hfm hfb,
    ← integral_finsetSum _ fun t _ => hsum t, ← integral_const_mul,
    ← integral_sub (integrable_Fint s Q hQ q δ) ((integrable_finsetSum _ fun t _ => hsum t).const_mul _)]
  exact integral_congr_ae (hQ.mono fun o ho => Fint_sub_grad s ho q δ dχ)

/-- `∫ f d\hat P = n⁻¹∑_i f(O_i)`. -/
theorem integral_empQ_eq {n : ℕ} (o : Fin n → Obs k d) (f : Obs k d → ℝ) :
    ∫ x, f x ∂(empQ o) = (n : ℝ)⁻¹ * ∑ i, f (o i) := by
  rw [empQ, integral_smul_measure,
    integral_finsetSum_measure fun i _ => integrable_dirac_any f (o i)]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- **The `Δ_n(q)` identity**: on the cube,
`(L_{\hP}q − \hat g) − (L_\P q − g) = n⁻¹∑_i ξ(O_i) − \P ξ`. -/
theorem Delta_eq {n : ℕ} (o : Fin n → Obs k d) (ho : ∀ i, InCube (o i))
    (P : Measure (Obs k d)) [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, InCube x)
    (q : GammaV s d) {dχ : ZV d → ℝ} (hdχ : Measurable dχ) {B : ℝ} (hB : ∀ z, |dχ z| ≤ B)
    {gh g : GammaV s d}
    (hgh : ∀ δ, ⟪gh, δ⟫_ℝ = ∫ z, dχ z * (KV s).ev δ z ∂(mV (empQ o)))
    (hg : ∀ δ, ⟪g, δ⟫_ℝ = ∫ z, dχ z * (KV s).ev δ z ∂(mV P)) :
    (LV s (empQ o) (ae_empQ ho) q - gh) - (LV s P hP q - g) =
      (n : ℝ)⁻¹ • ∑ i, xiRaw s q dχ (o i) - ∫ x, xiRaw s q dχ x ∂P := by
  refine ext_inner_left ℝ fun δ => ?_
  rw [inner_sub_right, inner_L_sub_grad s (empQ o) (ae_empQ ho) q hdχ hB hgh,
    inner_L_sub_grad s P hP q hdχ hB hg, integral_empQ_eq, inner_sub_right, inner_smul_right,
    inner_sum, integral_inner (integrable_xiRaw s P q hdχ hB)]

/-! ## (ii) the whitened mean and its expectation (`Delta_visits`) -/

variable (P : Measure (Obs k d)) [IsProbabilityMeasure P] (cw : CurvWeight (ZV d))

theorem toW_xiRaw (q : GammaV s d) (dχ : ZV d → ℝ) (o : Obs k d) :
    WSp.toW (PwV s P cw) (xiRaw s q dχ o) = xiV s P cw (fun t o => aCoef s q dχ t o) o := by
  simp only [xiRaw, xiV, map_sum, map_smul]

theorem toW_integral_xiRaw (q : GammaV s d) (dχ : ZV d → ℝ) :
    WSp.toW (PwV s P cw) (∫ x, xiRaw s q dχ x ∂P) =
      ∫ x, xiV s P cw (fun t o => aCoef s q dχ t o) x ∂P := by
  have h := (WSp.toWL (PwV s P cw)).integral_comp_comm (xiRaw s q dχ) (μ := P)
  simp_rw [← toW_xiRaw s P cw q dχ]
  exact h.symm

/-- **`Δ_n` whitened**: on the cube,
`‖Δ_n(q)‖_{P,w,*} = n⁻¹‖∑_i(\widetilde ξ(O_i) − \P\widetilde ξ)‖`. -/
theorem norm_toW_Delta {n : ℕ} (hn : 0 < n) (o : Fin n → Obs k d) (ho : ∀ i, InCube (o i))
    (hP : ∀ᵐ x ∂P, InCube x) (q : GammaV s d) {dχ : ZV d → ℝ} (hdχ : Measurable dχ) {B : ℝ}
    (hB : ∀ z, |dχ z| ≤ B) {gh g : GammaV s d}
    (hgh : ∀ δ, ⟪gh, δ⟫_ℝ = ∫ z, dχ z * (KV s).ev δ z ∂(mV (empQ o)))
    (hg : ∀ δ, ⟪g, δ⟫_ℝ = ∫ z, dχ z * (KV s).ev δ z ∂(mV P)) :
    ‖WSp.toW (PwV s P cw) ((LV s (empQ o) (ae_empQ ho) q - gh) - (LV s P hP q - g))‖ =
      (n : ℝ)⁻¹ * ‖∑ i, (xiV s P cw (fun t o => aCoef s q dχ t o) (o i) -
        ∫ x, xiV s P cw (fun t o => aCoef s q dχ t o) x ∂P)‖ := by
  rw [Delta_eq s o ho P hP q hdχ hB hgh hg, map_sub, map_smul, map_sum,
    toW_integral_xiRaw s P cw q dχ]
  simp_rw [toW_xiRaw s P cw q dχ]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← norm_smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  congr 1
  rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- **`e₃` vanishes**: `n⁻¹‖∑_i(\widetilde ξ_n(O_i) − \P\widetilde ξ_n)‖/\sqrt{η_n} → 0` in probability,
when `‖q_n‖` and `\dotχ(\tildeγ_n)` are bounded and `d_η(w_n)/(nη_n) → 0`. -/
theorem Delta_vanish {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) (q : ℕ → GammaV s d) {Kq : ℝ}
    (hq : ∀ n, ‖q n‖ ≤ Kq) (dχ : ℕ → ZV d → ℝ) (hdχ : ∀ n, Measurable (dχ n)) {B : ℝ}
    (hB : ∀ n z, |dχ n z| ≤ B) (cw : ℕ → CurvWeight (ZV d))
    (hrate : Tendsto (fun n : ℕ => (cw n).dEff (KV s) (mV P) / (n * η n)) atTop (𝓝 0)) :
    VanishesInProb (fun n => Measure.pi fun _ : Fin n => P) fun n o => ENNReal.ofReal
      ((n : ℝ)⁻¹ * ‖∑ i, (xiV s P (cw n) (fun t o => aCoef s (q n) (dχ n) t o) (o i) -
        ∫ x, xiV s P (cw n) (fun t o => aCoef s (q n) (dχ n) t o) x ∂P)‖ / Real.sqrt (η n)) := by
  have := isFiniteMeasure_mV P
  set M' := 2 * ((KV (d := d) s).κ * Kq) + B
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Classical.arbitrary _))
  have hab : ∀ n t o, |aCoef s (q n) (dχ n) t o| ≤ M' := fun n t o =>
    (abs_aCoef_le s (q n) (hB n) t o).trans (by
      have := mul_le_mul_of_nonneg_left (hq n) (KV (d := d) s).kappa_pos.le; simp only [M']; linarith)
  have hM' : 0 ≤ M' := (abs_nonneg _).trans (hab 0 0 (Classical.arbitrary _))
  set a := fun n => fun t o => aCoef s (q n) (dχ n) t o
  have ham : ∀ n t, Measurable (a n t) := fun n t => measurable_aCoef s (q n) (hdχ n) t
  set S := fun n (o : Fin n → Obs k d) =>
    ∑ i, (xiV s P (cw n) (a n) (o i) - ∫ x, xiV s P (cw n) (a n) x ∂P)
  have hSm : ∀ n, Measurable fun o : Fin n → Obs k d => ‖S n o‖ := fun n => by
    have hx := stronglyMeasurable_xiV s P (cw n) (a n) (ham n)
    refine (StronglyMeasurable.norm ?_).measurable
    set c := ∫ x, xiV s P (cw n) (a n) x ∂P
    have := Finset.stronglyMeasurable_sum
      (f := fun i (o : Fin n → Obs k d) => xiV s P (cw n) (a n) (o i) - c) Finset.univ
      fun i _ => (hx.comp_measurable (measurable_pi_apply i)).sub stronglyMeasurable_const
    convert this using 1
    funext o; rw [Finset.sum_apply]
  set Cx := fun n => (k + 1) * M' * Vbd s P (cw n)
  have hSb : ∀ n o, ‖S n o‖ ≤ n * (2 * Cx n) := fun n o => by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i, ‖xiV s P (cw n) (a n) (o i) - ∫ x, xiV s P (cw n) (a n) x ∂P‖ ≤ 2 * Cx n := fun i => by
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_xiV_le s P (cw n) (a n) hM' (hab n) (o i)
      have h2 : ‖∫ x, xiV s P (cw n) (a n) x ∂P‖ ≤ Cx n :=
        (norm_integral_le_of_norm_le_const (Eventually.of_forall
          (norm_xiV_le s P (cw n) (a n) hM' (hab n)))).trans (by simp [Cx])
      linarith
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    simp
  set X := fun n (o : Fin n → Obs k d) => (n : ℝ)⁻¹ * ‖S n o‖ / Real.sqrt (η n)
  have hX0 : ∀ n o, 0 ≤ X n o := fun n o => by simp only [X]; positivity
  have hXi : ∀ n, Integrable (X n) (Measure.pi fun _ : Fin n => P) := fun n =>
    Integrable.of_bound ((measurable_const.mul (hSm n)).div_const _).aestronglyMeasurable
      ((n : ℝ)⁻¹ * (n * (2 * Cx n)) / Real.sqrt (η n))
      (Eventually.of_forall fun o => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX0 n o)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hSb n o) (by positivity))
          (Real.sqrt_nonneg _))
  refine vanishes_of_integral _ hX0 hXi ?_
  have hlim : Tendsto (fun n : ℕ => (k + 1) * M' *
      Real.sqrt ((cw n).dEff (KV s) (mV P) / (n * η n))) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hrate).const_mul ((k + 1) * M')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => integral_nonneg (hX0 n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : 0 ≤ (cw n).dEff (KV s) (mV P) := dEff_nonneg s _ _
  have hDv := Delta_visits s P (cw n) (a n) (ham n) hM' (hab n) n
  have e : ∫ o, X n o ∂(Measure.pi fun _ : Fin n => P) =
      (n : ℝ)⁻¹ / Real.sqrt (η n) * ∫ o, ‖S n o‖ ∂(Measure.pi fun _ : Fin n => P) := by
    simp only [X]; rw [← integral_const_mul]; congr 1; funext o; ring
  rw [e]
  calc (n : ℝ)⁻¹ / Real.sqrt (η n) * ∫ o, ‖S n o‖ ∂(Measure.pi fun _ : Fin n => P)
      ≤ (n : ℝ)⁻¹ / Real.sqrt (η n) * ((k + 1) * M' * Real.sqrt (n * (cw n).dEff (KV s) (mV P))) :=
        mul_le_mul_of_nonneg_left hDv (by positivity)
    _ = (k + 1) * M' * Real.sqrt ((cw n).dEff (KV s) (mV P) / (n * η n)) := by
        have hηn := hη n
        have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
        have hsη : 0 < Real.sqrt (η n) := Real.sqrt_pos.mpr hηn
        rw [show ((n : ℝ))⁻¹ = (Real.sqrt n * Real.sqrt n)⁻¹ by rw [Real.mul_self_sqrt hn0.le],
          Real.sqrt_mul hn0.le, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ n * η n),
          Real.sqrt_mul hn0.le]
        field_simp

/-- **On the tube, the whitening form is the printed `‖δ‖²_{P,w} = Q(δ) + η‖δ‖²`.** -/
theorem form_curvW {χ : Dispersion} {cχ Cχ Lχ : ℝ} {U₁ : Set ℝ} (hχ : ChiNear χ U₁ cχ Cχ Lχ)
    {γt : GammaV s d} {η : ℝ} (hη : 0 < η) (hU : ∀ z, (KV s).ev γt z ∈ U₁) (δ : GammaV s d) :
    (curvW s hχ γt hη).form (KV s) (mV P) δ δ = curvQ (KV s) χ (mV P) γt δ + η * ‖δ‖ ^ 2 := by
  rw [← Qf_eq_curvQ s hχ hη hU P δ]
  simp only [CurvWeight.form, Qf, real_inner_self_eq_norm_sq]
  rfl

-- ---- \ref{thm:bellman-balancing} (A3), `Δ_n(q)` ----
-- > such that, writing $\Delta_n(q) := (L_{\hP} - L_{\P})q - (\nabla\hat F(\tilde\gamma) - \nabla F(\tilde\gamma))$,
/-- **`h3c` with `e₃ = ‖Δ_n(q)‖_{P,w,*}`**: for every vector `v` (here `Δ_n(q)`),
`⟪δ, v⟫ ≤ ‖v‖_{C_w⁻¹}·\sqrt{Q(δ) + η‖δ‖²}` on the tube. -/
theorem h3c_V {χ : Dispersion} {cχ Cχ Lχ : ℝ} {U₁ : Set ℝ} (hχ : ChiNear χ U₁ cχ Cχ Lχ)
    {γt : GammaV s d} {η : ℝ} (hη : 0 < η) (hU : ∀ z, (KV s).ev γt z ∈ U₁) (v δ : GammaV s d) :
    ⟪δ, v⟫_ℝ ≤ ‖WSp.toW (PwV s P (curvW s hχ γt hη)) v‖ *
      Real.sqrt (curvQ (KV s) χ (mV P) γt δ + η * ‖δ‖ ^ 2) := by
  have := isFiniteMeasure_mV P
  rw [← form_curvW s P hχ hη hU δ]
  exact CurvWeight.inner_le_whiten (KV s) (mV P) _ v δ

/-- **`|⟪𝟙, u^⋆⟫|` is bounded**: `u^⋆ = g + η\tildeγ` with `⟪g, δ⟫ = ∫\dotχ(\tildeγ)δ dm`,
`|\dotχ(\tildeγ)| ≤ B`. -/
theorem inner_one_ustar_le {g γt : GammaV s d} {dχ : ZV d → ℝ} {B : ℝ} (hB : ∀ z, |dχ z| ≤ B)
    (hg : ∀ δ, ⟪g, δ⟫_ℝ = ∫ z, dχ z * (KV s).ev δ z ∂(mV P)) {η Γ : ℝ}
    (hη : 0 ≤ η) (hγ : ‖γt‖ ≤ Γ) :
    |⟪oneV (d := d) s, g + η • γt⟫_ℝ| ≤
      B * ((KV (d := d) s).κ * ‖oneV (d := d) s‖) * (mV P univ).toReal + η * (‖oneV (d := d) s‖ * Γ) := by
  have := isFiniteMeasure_mV P
  rw [inner_add_right, inner_smul_right, real_inner_comm, hg]
  have h1 : |∫ z, dχ z * (KV s).ev (oneV s) z ∂(mV P)| ≤
      B * ((KV (d := d) s).κ * ‖oneV (d := d) s‖) * (mV P univ).toReal := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (C := B * ((KV (d := d) s).κ * ‖oneV (d := d) s‖))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB z) ((KV s).abs_ev_le _ z) (abs_nonneg _) ((abs_nonneg _).trans (hB z)))
  have h2 : |η * ⟪oneV (d := d) s, γt⟫_ℝ| ≤ η * (‖oneV (d := d) s‖ * Γ) := by
    rw [abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hγ (norm_nonneg _))) hη
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **`N(𝟙)²` is bounded**: `Q(𝟙) + η‖𝟙‖² ≤ C_χκ²‖𝟙‖²m(Z) + η‖𝟙‖²` on the tube. -/
theorem N_one_le {χ : Dispersion} {cχ Cχ Lχ : ℝ} {U₁ : Set ℝ} (hχ : ChiNear χ U₁ cχ Cχ Lχ)
    {γt : GammaV s d} (hU : ∀ z, (KV s).ev γt z ∈ U₁) {η : ℝ} :
    curvQ (KV s) χ (mV P) γt (oneV s) + η * ‖oneV (d := d) s‖ ^ 2 ≤
      Cχ * ((KV (d := d) s).κ * ‖oneV (d := d) s‖) ^ 2 * (mV P univ).toReal +
        η * ‖oneV (d := d) s‖ ^ 2 := by
  have := isFiniteMeasure_mV P
  have h : curvQ (KV s) χ (mV P) γt (oneV s) ≤
      Cχ * ((KV (d := d) s).κ * ‖oneV (d := d) s‖) ^ 2 * (mV P univ).toReal := by
    simp only [curvQ]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (C := Cχ * ((KV (d := d) s).κ * ‖oneV (d := d) s‖) ^ 2)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ.cpos.le.trans (hχ.lower _ (hU z))),
          abs_of_nonneg (sq_nonneg _)]
        have hC : 0 ≤ Cχ := hχ.cpos.le.trans ((hχ.lower _ (hU z)).trans (hχ.upper _ (hU z)))
        have he : (KV s).ev (oneV s) z ^ 2 ≤ ((KV (d := d) s).κ * ‖oneV (d := d) s‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((KV s).abs_ev_le _ z) 2
        exact mul_le_mul (hχ.upper _ (hU z)) he (sq_nonneg _) hC)
  linarith

end VisitHilbert
end SurvivalDynamics

import LocClosure.StoppingAtoms
import LocClosure.GrowingGrid
import LocClosure.CohortCoupling

/-!
# Partial Reader Links for `LocClosure` (`main.tex`)

The three quotations identify where these results enter the paper. Each declaration
proves the step described below the quotation under its stated hypotheses.
-/

open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace Matrix
open Filter MeasureTheory ProbabilityTheory Set

namespace BanditInference.LocClosure.Reader

open BanditInference BanditInference.Cohort BanditInference.LocClosure Localized

-- ---- \ref{prop:stopped-pinning} (i) Doob L₂ and quantile bounds for a statistic dominated by a Gaussian grid pivot ----
-- > \[
-- > \E\!\left[\max_{\ell : s_\ell \ge s_{\min}}\abs{T_{\ell,k}^{\calG_L}(\Delta_k)}^2\right]
-- > \le \frac{4(v_k^* + \Sigma_{X,kk}^* + v_0^* + \Sigma_{X,00}^*)}{s_{\min}^2\epsilon^2\underline{\sigma}^2},
-- > \]
-- > so $q_{1-\alpha,L}^{\mathrm{stop}}(\Delta_k, \boldsymbol{\Delta}_{-k}; \Lambda) \le 2\bigl\{(v_k^* + \Sigma_{X,kk}^* + v_0^* + \Sigma_{X,00}^*)/(\alpha s_{\min}^2\epsilon^2\underline{\sigma}^2)\bigr\}^{1/2}$ for every $\alpha \in (0, 1)$.
-- Exact Doob L₂ maximal factor-4 moment bound and L-uniform stopped quantile bound on a Gaussian grid
-- for any common activation mask, predictable propensities in [ε, 1], and any measurable T_stop dominated
-- pointwise by the studentized pivot at some prefix m ∈ [s_min L, L]. Shift invariance, part (ii),
-- coverage, and width recovery are not covered by this declaration.
theorem thm_stopped_validity_doob_L2 {L K : ℕ} [NeZero L]
    {ε s_min σmin vk_max v0_max α : ℝ}
    (hε : 0 < ε) (hs_min : 0 < s_min) (hσ : 0 < σmin) (hα0 : 0 < α) (hα1 : α < 1)
    {vk v0 : Fin L → ℝ}
    (hvk_lo : ∀ b, σmin ^ 2 ≤ vk b) (hv0_lo : ∀ b, σmin ^ 2 ≤ v0 b)
    (active : Fin L → Bool) (L_X : Fin K → Fin K → ℝ) (k j0 : Fin K)
    (hvk_hi : ∀ b, vk b + (∑ r : Fin K, (load active L_X b k r) ^ 2) ≤
      vk_max + ∑ r : Fin K, (L_X k r) ^ 2)
    (hv0_hi : ∀ b, v0 b + (∑ r : Fin K, (load active L_X b j0 r) ^ 2) ≤
      v0_max + ∑ r : Fin K, (L_X j0 r) ^ 2)
    {πk π0 : Fin L → (GaussInnovIdx L K → ℝ) → ℝ}
    (hpred_k : IsPredictableProp πk) (hpred_0 : IsPredictableProp π0)
    (hπk_lo : ∀ b g, ε ≤ πk b g) (hπk_hi : ∀ b g, πk b g ≤ 1)
    (hπ0_lo : ∀ b g, ε ≤ π0 b g) (hπ0_hi : ∀ b g, π0 b g ≤ 1)
    (T_stop : (GaussInnovIdx L K → ℝ) → ℝ) (hT_meas : AEMeasurable T_stop (stdGaussianFintype (GaussInnovIdx L K)))
    (hdom : ∀ g, ∃ m : ℕ, m ≤ L ∧ s_min * (L : ℝ) ≤ (m : ℝ) ∧
      let Sk := ∑ b : Fin L, if b.val < m then πk b g else 0
      let S0 := ∑ b : Fin L, if b.val < m then π0 b g else 0
      let Vk := (∑ b : Fin L, if b.val < m then πk b g * vk b else 0) / Sk ^ 2
      let V0 := (∑ b : Fin L, if b.val < m then π0 b g * v0 b else 0) / S0 ^ 2
      let V := Vk + V0 +
        ∑ b : Fin L, if b.val < m then ∑ r : Fin K,
          ((πk b g / Sk) * load active L_X b k r - (π0 b g / S0) * load active L_X b j0 r) ^ 2
        else 0
      |T_stop g| ≤ |maskedBatchSum vk active L_X k πk m g / Sk -
                     maskedBatchSum v0 active L_X j0 π0 m g / S0| / Real.sqrt V) :
    let μ := stdGaussianFintype (GaussInnovIdx L K)
    let V_bd := 4 * (vk_max + (∑ r : Fin K, (L_X k r) ^ 2) +
                     v0_max + (∑ r : Fin K, (L_X j0 r) ^ 2)) / (s_min ^ 2 * ε ^ 2 * σmin ^ 2)
    Integrable (fun g ↦ (T_stop g) ^ 2) μ ∧
    (∫ g, (T_stop g) ^ 2 ∂μ) ≤ V_bd ∧
    absQuantile μ T_stop (1 - α) ≤ Real.sqrt (V_bd / α) :=
  stopped_euler_doob_L2_and_quantile hε hs_min hσ hα0 hα1 hvk_lo hv0_lo active L_X k j0
    hvk_hi hv0_hi hpred_k hpred_0 hπk_lo hπk_hi hπ0_lo hπ0_hi T_stop hT_meas hdom

-- ---- \ref{thm:localized-validity} (ii) Simulator quantile pinning on growing grids for separated deterministic drifts ----
-- > Then for every $R>0$ the critical value approaches the normal quantile uniformly within $R$ standard errors of the truth,
-- > \[
-- > \sup_{\abs{\Delta-\Delta_k(P_n)}\le R\sqrt{\widehat V_{k,0}}}
-- > \abs{c_n^*(\Delta)-z_{1-\alpha/2}}\to_p0, \]
-- Simulator quantile pinning q_{1-α_n}(|T_n|) → z_{1-α/2} (and N(0, 1) limit) for terminal Euler pivots
-- on growing grids L_n → ∞ with deterministic drifts and variances, o(1) inactive mask fraction, schedule
-- lower bound c_b ρ^κ (κ > 0, weaker than κ > 1/2), and divergent separation gaps for arms k and j0
-- (nuisance ties allowed). Does not cover the supremum over U_n, the random window around Δ, plug-in Λ̂,
-- fixed L = T, translating the paper's √n-gap/ℓ_n condition into Localized.Separated, coverage, or width.
theorem thm_localized_validity_growing_grid {K : ℕ}
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    {ε c_b κ σmin vmax : ℝ} (hε : 0 < ε) (hk : (K : ℝ) * ε ≤ 1)
    (hc_b : 0 < c_b) (hκ : 0 < κ) (hσ : 0 < σmin)
    (active : ∀ n, Fin (L n) → Bool)
    (hmask : Tendsto (fun n ↦
      ((Finset.univ.filter (fun b : Fin (L n) ↦ active n b = false)).card : ℝ) / (L n : ℝ))
      atTop (𝓝 0))
    (v : ∀ n, Fin (L n) → Fin K → ℝ) (v_inf : Fin K → ℝ)
    (hv_lo : ∀ n b r, σmin ^ 2 ≤ v n b r) (hv_hi : ∀ n b r, v n b r ≤ vmax)
    (hv_inf_lo : ∀ r, σmin ^ 2 ≤ v_inf r)
    (hv_conv : ∀ r, Tendsto (fun n ↦ (∑ b : Fin (L n), |v n b r - v_inf r|) / (L n : ℝ)) atTop (𝓝 0))
    (L_X : ℕ → Fin K → Fin K → ℝ) (L_X_inf : Fin K → Fin K → ℝ)
    (hLX_conv : ∀ j r, Tendsto (fun n ↦ L_X n j r) atTop (𝓝 (L_X_inf j r)))
    (sched : ℕ → ℕ → ℝ)
    (hsched : ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∀ᶠ n in atTop, ∀ i < L n,
      ρ * (L n : ℝ) ≤ (i : ℝ) → c_b * ρ ^ κ ≤ sched n i)
    (d : ℕ → Fin K → ℝ) {k j0 : Fin K} (hk0 : k ≠ j0)
    (wins_k wins_0 : Bool)
    (hsep_k : ∀ D : ℝ, ∀ᶠ n in atTop, Localized.Separated (d n) k wins_k D)
    (hsep_0 : ∀ D : ℝ, ∀ᶠ n in atTop, Localized.Separated (d n) j0 wins_0 D) :
    let μ := fun n ↦ stdGaussianFintype (GaussInnovIdx (L n) K)
    let πk := fun n ↦ eulerRollout ε (active n) (v n) (L_X n) (sched n) (d n) k
    let π0 := fun n ↦ eulerRollout ε (active n) (v n) (L_X n) (sched n) (d n) j0
    let T_n := fun n g ↦ masked_gaussStudentizedOnStd (fun b ↦ v n b k) (fun b ↦ v n b j0)
      (active n) (L_X n) k j0 (fun b ↦ πk n b g) (fun b ↦ π0 n b g) g
    TendstoInDistribution T_n atTop id μ (gaussianReal 0 1) ∧
    (∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n ↦ (μ n).real {g | |T_n n g| ≤ z}) atTop (𝓝 (2 * InferenceToolkit.Φ z - 1))) ∧
    (∀ (αs : ℕ → ℝ) (α z : ℝ), Tendsto αs atTop (𝓝 α) → 0 < z →
      2 * InferenceToolkit.Φ z - 1 = 1 - α →
      Tendsto (fun n ↦ absQuantile (μ n) (T_n n) (1 - αs n)) atTop (𝓝 z)) :=
  euler_growing_grid_normal_and_quantile hL hε hk hc_b hκ hσ active hmask v v_inf hv_lo hv_hi
    hv_inf_lo hv_conv L_X L_X_inf hLX_conv sched hsched d hk0 wins_k wins_0 hsep_k hsep_0

-- ---- \ref{subsec:gaussian-experiment} Cohort grid (L_n = T) Kolmogorov coupling under exact representations, Lipschitz continuations and atomless limits ----
-- > In both designs \Cref{thm:gaussian-coupling} holds with $L_n=T$.
-- Fixed-stage cohort (L_n = T) uniform unconditional Kolmogorov coupling given exact cohort-sum
-- representations (hrep_P, hrep_G), conditional independent centered summands with common bounded PSD
-- covariance and a uniform third moment bound (hcohort), bounded Lipschitz Gaussian continuations
-- (hV_bd, hV_lip, for deterministic Λ rather than a studentized plug-in denominator), sequential
-- compactness (hK), and subsequence weak convergence to atomless limiting laws (hG_lim with
-- [NullSingletonClass]). Does not cover online grids L_n → ∞, ridge/variance plug-in remainders,
-- proving hG_lim or atomlessness of ν e_inf, or conditional Λ̂ coupling.
theorem thm_gaussian_coupling_cohort {K T : ℕ}
    {Θ E : Type*} [TopologicalSpace E] {K_param : Set E} (hK : IsSeqCompact K_param)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    {M_2 M_3 : ℝ} (hM2 : 0 ≤ M_2) (hM3 : 0 ≤ M_3)
    (μP μG : ℕ → Θ → ℕ → List (EuclideanSpace ℝ (Fin K)) → Measure (EuclideanSpace ℝ (Fin K)))
    [∀ n P b h, IsProbabilityMeasure (μP n P b h)]
    [∀ n P b h, IsProbabilityMeasure (μG n P b h)]
    (ΩP ΩG : ℕ → Θ → Type*)
    [∀ n P, MeasurableSpace (ΩP n P)] [∀ n P, MeasurableSpace (ΩG n P)]
    (PP : (n : ℕ) → (P : Θ) → Measure (ΩP n P)) [∀ n P, IsProbabilityMeasure (PP n P)]
    (PG : (n : ℕ) → (P : Θ) → Measure (ΩG n P)) [∀ n P, IsProbabilityMeasure (PG n P)]
    (TP : (n : ℕ) → (P : Θ) → ΩP n P → ℝ) (hTP_meas : ∀ n P, AEMeasurable (TP n P) (PP n P))
    (TG : (n : ℕ) → (P : Θ) → ΩG n P → ℝ) (hTG_meas : ∀ n P, AEMeasurable (TG n P) (PG n P))
    (φ_of : (ℝ → ℝ) → List (EuclideanSpace ℝ (Fin K)) → ℝ)
    (hrep_P : ∀ n P h_fn, (∀ x, |h_fn x| ≤ 1) → Continuous h_fn →
      (∫ ω, h_fn |TP n P ω| ∂PP n P) =
        seqExpect (fun b h f ↦ ∫ z, f z ∂μP n P b h) T [] (φ_of h_fn))
    (hrep_G : ∀ n P h_fn, (∀ x, |h_fn x| ≤ 1) → Continuous h_fn →
      (∫ ω, h_fn |TG n P ω| ∂PG n P) =
        seqExpect (fun b h f ↦ ∫ z, f z ∂μG n P b h) T [] (φ_of h_fn))
    (hcohort : ∀ n P b, b < T → ∀ h : List (EuclideanSpace ℝ (Fin K)), h.length = b →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
        (d : Fin (m n) → Ω → EuclideanSpace ℝ (Fin K)) (S : Matrix (Fin K) (Fin K) ℝ),
        S.PosSemidef ∧ (∀ j k, |S j k| ≤ M_2) ∧
        μP n P b h = Q.map (fun ω ↦ (Real.sqrt (m n : ℝ))⁻¹ • ∑ j : Fin (m n), d j ω) ∧
        μG n P b h = multivariateGaussian 0 S ∧
        iIndepFun d Q ∧
        (∀ j, Integrable (fun ω ↦ ‖d j ω‖ ^ 3) Q) ∧
        (∀ j, MemLp (d j) 2 Q) ∧
        (∀ j, (∫ ω, ‖d j ω‖ ^ 3 ∂Q) ≤ M_3) ∧
        (∀ j (t : EuclideanSpace ℝ (Fin K)), (∫ ω, ⟪d j ω, t⟫ ∂Q) = 0) ∧
        (∀ j (t : EuclideanSpace ℝ (Fin K)), (∫ ω, ⟪d j ω, t⟫ ^ 2 ∂Q) = t ⬝ᵥ S *ᵥ t))
    (hP_int : ∀ n P (L_h : NNReal) (h_fn : ℝ → ℝ), (∀ x, |h_fn x| ≤ 1) → LipschitzWith L_h h_fn →
      ∀ b < T, ∀ h : List (EuclideanSpace ℝ (Fin K)), h.length = b →
      Integrable (fun y ↦ seqExpect (fun b' h' f ↦ ∫ z, f z ∂μP n P b' h')
        (T - 1 - b) (h ++ [y]) (φ_of h_fn)) (μP n P b h))
    (L_cont : NNReal → ℕ → NNReal)
    (hV_bd : ∀ n P (L_h : NNReal) (h_fn : ℝ → ℝ), (∀ x, |h_fn x| ≤ 1) → LipschitzWith L_h h_fn →
      ∀ b < T, ∀ h : List (EuclideanSpace ℝ (Fin K)), h.length = b →
      ∀ y, |seqExpect (fun b' h' f ↦ ∫ z, f z ∂μG n P b' h')
        (T - 1 - b) (h ++ [y]) (φ_of h_fn)| ≤ 1)
    (hV_lip : ∀ n P (L_h : NNReal) (h_fn : ℝ → ℝ), (∀ x, |h_fn x| ≤ 1) → LipschitzWith L_h h_fn →
      ∀ b < T, ∀ h : List (EuclideanSpace ℝ (Fin K)), h.length = b →
      LipschitzWith (L_cont L_h b) (fun y ↦ seqExpect (fun b' h' f ↦ ∫ z, f z ∂μG n P b' h')
        (T - 1 - b) (h ++ [y]) (φ_of h_fn)))
    (param : ℕ → Θ → E) (hmem : ∀ n P, param n P ∈ K_param)
    (ν : E → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)] [∀ e, NullSingletonClass (ν e)]
    (hG_lim : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (P_seq : ℕ → Θ) (e_inf : E),
      e_inf ∈ K_param → Tendsto (fun k ↦ param (φ k) (P_seq k)) atTop (𝓝 e_inf) →
      TendstoInDistribution (fun k ↦ TG (φ k) (P_seq k)) atTop id
        (fun k ↦ PG (φ k) (P_seq k)) (ν e_inf)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (P : Θ) (t : ℝ),
      |(PP n P).real {ω | |TP n P ω| ≤ t} - (PG n P).real {ω | |TG n P ω| ≤ t}| ≤ ε :=
  cohort_gaussian_coupling hK m hm hM2 hM3 μP μG ΩP ΩG PP PG TP hTP_meas TG hTG_meas φ_of
    hrep_P hrep_G hcohort hP_int L_cont hV_bd hV_lip param hmem ν hG_lim

end BanditInference.LocClosure.Reader

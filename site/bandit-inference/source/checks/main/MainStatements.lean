module

public import BatchLinDR
public import SequentialLinDR
public import LocationInvariance
public import BoundaryPinning
public import CohortMoment
public import CohortTests
public import LindebergBatch
public import CompactPolya
public import RKHSContextual

/-!
# Reader-Facing Verified Statements and Reductions (`main.tex`)

Each active header identifies a paper statement. The quotation gives the paper's claim.
The declaration that follows specifies which parts are proved and which premises it takes
as inputs. See checks/main/README.md for the scope of each declaration.
-/

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory Set

@[expose] public section

namespace BanditInference

-- ---- \ref{lem:seq-dr-equivariance} Centering, pooled shift and increment identity. The sum shift is in seqSum_shift_outcomes. ----
-- > \begin{lemma}[Centering, shifts and the score decomposition]
-- > \label{lem:seq-dr-equivariance}
-- > For each arm $k$ the following identities hold.
-- > \begin{enumerate}
-- > \item[(i)] Adding a constant to $\hat\mu_{t-1,k}$ leaves $\tilde g_{t-1,k}$ unchanged for $t\ge2$.
-- > \item[(ii)] Hold assignments, probabilities and centered predictors fixed. Adding $\delta_j$ to each $Y_t(j)$ adds $N_k\delta_k$ to $\sum_{t=1}^n u_{t,k}$ and, if $N_k>0$, adds $\delta_k$ to $\hat\theta_k^{\mathrm{DR}}$.
-- > \item[(iii)] Let $d_{t,k}=u_{t,k}-\ind{A_t=k}\theta_k$. For any reference function $\tilde\mu_k^*:\mathcal X\to\R$, write $R_{t,k}^*=Y_t(k)-\theta_k-\tilde\mu_k^*(X_t)$. Then
-- > \begin{equation}
-- > \label{eq:seq-martingale-decomp}
-- > d_{t,k}
-- > = \ind{A_t = k}R_{t,k}^* + \pi_{t,k}\tilde{\mu}_k^*(X_t)
-- >   - \bigl(\ind{A_t = k} - \pi_{t,k}\bigr)\bigl\{\tilde{g}_{t-1,k}(X_t) - \tilde{\mu}_k^*(X_t)\bigr\}.
-- > \end{equation}
-- > \end{enumerate}
-- > \end{lemma}
/-- Finite-sample intercept invariance under empirical covariate centering, exact realized-count
shift equivariance of `θhat_k^DR` whenever `N_k > 0`, and unit-level martingale decomposition. -/
theorem lem_seq_dr_equivariance {n m K : ℕ} [NeZero m]
    (μcur : ℝ) (μprev : Fin m → ℝ) (c : ℝ)
    (A : Fin n → Fin K) (π Y gtilde : Fin n → Fin K → ℝ) (δ : Fin K → ℝ) (k : Fin K)
    (hN : 0 < seqPullCount A k)
    (a : Fin K) (πt Yt gt μstar θ : Fin K → ℝ) :
    empCenter (μcur + c) (fun s ↦ μprev s + c) = empCenter μcur μprev ∧
    seqPooledMean A π (fun t j ↦ Y t j + δ j) gtilde k =
      seqPooledMean A π Y gtilde k + δ k ∧
    seqMartingaleDiff a πt Yt gt θ k =
      seqProjDiff a πt (fun j ↦ Yt j - θ j - μstar j) μstar k -
        (armInd a k - πt k) * (gt k - μstar k) :=
  ⟨empCenter_add_const μcur μprev c,
   seqPooledMean_shift_outcomes A π Y gtilde δ k hN,
   seqMartingaleDiff_decomp a πt Yt gt μstar θ k⟩

-- ---- \ref{lem:seq-dr-moments} Categorical averages at fixed history given integrability and projection orthogonality ----
-- > \begin{lemma}[Conditional moments of the scores]
-- > \label{lem:seq-dr-moments}
-- > Suppose $Y_t(k)$ and $\tilde g_{t-1,k}(X_t)$ are square integrable for every $k$ and $t$.
-- > Under the assignment rule in \Cref{sec:setup}, the scores have the following conditional moments.
-- > \begin{enumerate}
-- > \item[(i)] $\E_P[d_{t,k} \mid \calF_{t-1}] = 0$ for every $t \ge 1$ under arbitrary misspecification of $\tilde{g}_{t-1,k}$.
-- > \item[(ii)] For any deterministic $\tilde{\mu}_k^* \in L_2(P_X)$, the regression-error difference $r_{t,k} = (\ind{A_t = k} - \pi_{t,k})\{\tilde{g}_{t-1,k}(X_t) - \tilde{\mu}_k^*(X_t)\}$ satisfies $\E_P[r_{t,k} \mid \calF_{t-1}, X_t] = 0$ and
-- > \[
-- > \E_P[r_{t,k}^2 \mid \calF_{t-1}]
-- > = \pi_{t,k}(1 - \pi_{t,k})\norm{\tilde{g}_{t-1,k} - \tilde{\mu}_k^*}_{L_2(P_X)}^2
-- > \le \frac{1}{4}\norm{\tilde{g}_{t-1,k} - \tilde{\mu}_k^*}_{L_2(P_X)}^2.
-- > \]
-- > \item[(iii)] Project each $Y(k)$ onto the same closed linear subspace $\calH\subset L_2(P_X)$ containing the constants.
-- > Write $\mu_k^*(X)$ for its projection, and set $\tilde{\mu}_k^*(x) = \mu_k^*(x) - \theta_k$ and $d_{t,k}^* = \ind{A_t = k}R_{t,k}^* + \pi_{t,k}\tilde{\mu}_k^*(X_t)$. Then $\E_P[d_t^* \mid \calF_{t-1}] = 0$ and
-- > \begin{equation}
-- > \label{eq:exact-seq-cov}
-- > \begin{aligned}
-- > &\Cov_P(d_t^* \mid \calF_{t-1})
-- > = \Diag(\pi_t \odot v^*) + (\pi_t\pi_t^\top) \odot \Sigma_X^* \\
-- > &\qwhere
-- > v_k^* = \Var_P\bigl(Y(k) - \mu_k^*(X)\bigr)
-- > \qand
-- > \Sigma_{X,jk}^* = \Cov_P\bigl(\mu_j^*(X), \mu_k^*(X)\bigr),
-- > \end{aligned}
-- > \end{equation}
-- > while at any unadjusted step with $\tilde{g}_{t-1} \equiv 0$, $\Cov_P(d_t \mid \calF_{t-1}) = \Diag(\pi_t \odot \sigma_Y^2)$ with $\sigma_{Y,k}^2 = v_k^* + \Sigma_{X,kk}^*$.
-- > \end{enumerate}
-- > \end{lemma}
/-- Exact `Categorical(π_t)` conditional martingale unbiasedness under arbitrary misspecification,
propensity-free `(1/4) L_2^2` estimation-error remainder bound, and predictable projection
covariance `Diag(π ⊙ v*) + (π πᵀ) ⊙ Σ_X*`. -/
theorem lem_seq_dr_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} {π : Fin K → ℝ} (hπ : IsProbVec π)
    (Y gtilde Rstar μstar : Ω → Fin K → ℝ) (θ : Fin K → ℝ) (j k : Fin K)
    (hIntY : Integrable (fun ω ↦ Y ω k - θ k) P)
    (hmeanY : (∫ ω, (Y ω k - θ k) ∂P) = 0)
    (hIntSq : Integrable (fun ω ↦ (gtilde ω k - μstar ω k) ^ 2) P)
    (hIntRR : Integrable (fun ω ↦ Rstar ω j * Rstar ω k) P)
    (hIntRμ₁ : Integrable (fun ω ↦ Rstar ω j * μstar ω k) P)
    (hIntRμ₂ : Integrable (fun ω ↦ μstar ω j * Rstar ω k) P)
    (hIntμμ : Integrable (fun ω ↦ μstar ω j * μstar ω k) P)
    (horth₁ : (∫ ω, Rstar ω j * μstar ω k ∂P) = 0)
    (horth₂ : (∫ ω, μstar ω j * Rstar ω k ∂P) = 0) :
    (∫ ω, catExpect π (fun a ↦ seqMartingaleDiff a π (Y ω) (gtilde ω) θ k) ∂P) = 0 ∧
    ((∫ ω, catExpect π (fun a ↦ ((armInd a k - π k) * (gtilde ω k - μstar ω k)) ^ 2) ∂P) =
        π k * (1 - π k) * (∫ ω, (gtilde ω k - μstar ω k) ^ 2 ∂P) ∧
      (∫ ω, catExpect π (fun a ↦ ((armInd a k - π k) * (gtilde ω k - μstar ω k)) ^ 2) ∂P) ≤
        (1 / 4 : ℝ) * (∫ ω, (gtilde ω k - μstar ω k) ^ 2 ∂P)) ∧
    (∫ ω, catExpect π (fun a ↦
        seqProjDiff a π (Rstar ω) (μstar ω) j * seqProjDiff a π (Rstar ω) (μstar ω) k) ∂P) =
      (if j = k then π k * (∫ ω, Rstar ω j * Rstar ω k ∂P) else 0) +
        π j * π k * (∫ ω, μstar ω j * μstar ω k ∂P) :=
  ⟨expected_seqMartingaleDiff_eq_zero P hπ Y gtilde θ k hIntY hmeanY,
   expected_seqRemSq_eq_and_le P hπ gtilde μstar k hIntSq,
   expected_seqProjCov_eq P hπ Rstar μstar j k hIntRR hIntRμ₁ hIntRμ₂ hIntμμ horth₁ horth₂⟩

-- ---- \ref{prop:location-invariance} ----
-- > \begin{proposition}[Reduction to contrasts]
-- > \label{prop:location-invariance}
-- > Suppose \Cref{assu:policy} holds and the centered predictors and variance estimates are invariant to common outcome shifts.
-- > Draw assignments using the same uniforms for $Y_t(j)$ and for $\tilde Y_t(j)=Y_t(j)-\theta_0(P)$.
-- > The two experiments have identical $(A_{1:n},\pi_{1:n})$ on every path and identical $T_k(\Delta_k(P))$ when both arms have been pulled.
-- > \end{proposition}
/-- Exact multi-step inductive shift invariance at both the discrete unit-by-unit `Categorical(π_t)`
sample-path level (`seqRollout_eq_refCentered`: `(A_t, π_t)` coincides on *every* sample path and
`T_{n,k}(θ_k - θ_0)` coincides on `{0 < N_{n,k} ∧ 0 < N_{n,0}}`) and the positive-weight cohort/Euler
rollout level (`studentizedRollout_eq_contrastProfile`). -/
theorem prop_location_invariance {n m T K : ℕ} [NeZero K]
    (seqPol : SeqPolicy K) (r_idx : ℕ → ℕ) (hr_idx : ∀ s, r_idx s ≤ s)
    (chooseArm : SeqChoice K) (gtilde : SeqPredictor K) (hgtilde : IsShiftInvariantPred gtilde)
    (Vhat_seq : ℕ → (ℕ → Fin K) → (ℕ → Fin K → ℝ) → (ℕ → Fin K → ℝ) → Fin K → ℝ)
    (hVhat_seq : IsShiftInvariantVar Vhat_seq)
    (Y : ℕ → Fin K → ℝ)
    (hm : 0 < m) (hT : 1 ≤ T) (pol : Policy K)
    (hpos : ∀ b hist j, 0 < pol b hist j)
    (Vhat : (ℕ → Fin K → ℝ) → ℝ)
    (θ : Fin K → ℝ) (η : ℕ → (Fin K → ℝ) → Fin K → ℝ) (k : Fin K) :
    (let Ytilde : ℕ → Fin K → ℝ := fun u j ↦ Y u j - θ 0
     let A_Y := seqRolloutArm seqPol r_idx chooseArm gtilde Y
     let π_Y := seqRolloutProp seqPol r_idx chooseArm gtilde Y
     let g_Y := seqRolloutPred seqPol r_idx chooseArm gtilde Y
     let A_0 := seqRolloutArm seqPol r_idx chooseArm gtilde Ytilde
     let π_0 := seqRolloutProp seqPol r_idx chooseArm gtilde Ytilde
     let g_0 := seqRolloutPred seqPol r_idx chooseArm gtilde Ytilde
     (A_Y = A_0 ∧ π_Y = π_0 ∧ g_Y = g_0) ∧
     (0 < seqPrefixPullCount n A_Y k → 0 < seqPrefixPullCount n A_Y 0 →
       seqPrefixStudentized n A_Y π_Y Y g_Y Vhat_seq k (θ k - θ 0) =
         seqPrefixStudentized n A_0 π_0 Ytilde g_0 Vhat_seq k (contrastProfile θ k))) ∧
    (rolloutProp m pol θ η = rolloutProp m pol (contrastProfile θ) η ∧
      studentizedRollout m T pol Vhat θ η k (θ k - θ 0) =
        studentizedRollout m T pol Vhat (contrastProfile θ) η k (contrastProfile θ k)) :=
  ⟨seqRollout_eq_refCentered n seqPol r_idx hr_idx chooseArm gtilde hgtilde Vhat_seq hVhat_seq θ Y k,
   studentizedRollout_eq_contrastProfile hm hT pol hpos Vhat θ η k⟩

-- ---- \ref{thm:gaussian-coupling} Kolmogorov bounds given subsequence convergence to common atomless limits ----
-- > \begin{theorem}[Uniform approximation by Gaussian simulation]
-- > \label{thm:gaussian-coupling}
-- > Suppose \Cref{assu:policy,assu:moments-regression} hold and use the ridge estimator of \Cref{sec:setup}.
-- > For any $L_n\to\infty$ and each $k\ne0$,
-- > \[
-- > \begin{aligned}
-- > \lim_{n\to\infty}\sup_{P\in\mathcal P}\sup_{x\in\R}
-- > \Bigl|&\Pr_P\bigl(\abs{T_k(\Delta_k(P))}\le x\bigr)\\
-- > &-\Pr_{\calG_{L_n}(\boldsymbol\Delta(P),\Lambda(P))}
-- >   \bigl(\abs{T_k^{\calG_{L_n}}(\Delta_k(P))}\le x\bigr)\Bigr|=0.
-- > \end{aligned}
-- > \]
-- > With the estimated parameters $\hat\Lambda$ in the simulation, the conditional distribution function converges to the sampling distribution function in the same supremum norm, in probability uniformly over $\mathcal P$.
-- > \end{theorem}
/-- Uniform Kolmogorov comparison, including the plug-in calculation, given compactness
and subsequential convergence to common atomless laws. The primitive variance bounds
also imply the numerical lower bound on terminal sensitivity. -/
theorem thm_gaussian_coupling_reduction
    {Θ E : Type*} [TopologicalSpace E] {K_set : Set E} (hK : IsSeqCompact K_set)
    {Ω₁ Ω₂ : ℕ → Θ → Type*}
    [∀ n P, MeasurableSpace (Ω₁ n P)] [∀ n P, MeasurableSpace (Ω₂ n P)]
    (μ₁ : (n : ℕ) → (P : Θ) → Measure (Ω₁ n P)) [∀ n P, IsProbabilityMeasure (μ₁ n P)]
    (μ₂ : (n : ℕ) → (P : Θ) → Measure (Ω₂ n P)) [∀ n P, IsProbabilityMeasure (μ₂ n P)]
    (T_seq : (n : ℕ) → (P : Θ) → Ω₁ n P → ℝ)
    (T_sim : (n : ℕ) → (P : Θ) → Ω₂ n P → ℝ)
    (Fhat : (n : ℕ) → (P : Θ) → Ω₁ n P → ℝ → ℝ)
    (param : ℕ → Θ → E) (hmem : ∀ n P, param n P ∈ K_set)
    (ν : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    [∀ e, NullSingletonClass (ν e)]
    (hlim : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (P_seq : ℕ → Θ) (e_inf : E),
      e_inf ∈ K_set → Tendsto (fun k ↦ param (φ k) (P_seq k)) atTop (𝓝 e_inf) →
      TendstoInDistribution (fun k ↦ T_seq (φ k) (P_seq k)) atTop id
        (fun k ↦ μ₁ (φ k) (P_seq k)) (ν e_inf) ∧
      TendstoInDistribution (fun k ↦ T_sim (φ k) (P_seq k)) atTop id
        (fun k ↦ μ₂ (φ k) (P_seq k)) (ν e_inf) ∧
      (∀ δ > (0 : ℝ), Tendsto (fun k ↦ (μ₁ (φ k) (P_seq k)).real
        {ω | ¬ (∀ t : ℝ, |Fhat (φ k) (P_seq k) ω t - symmCdf (ν e_inf) t| ≤ δ)})
        atTop (𝓝 0)))
    {L K_arm : ℕ} [NeZero L]
    {ε_fl σmin M π_term v_term : ℝ}
    (hε : 0 < ε_fl) (hσmin : 0 < σmin) (hM : 0 < M)
    {vk v0 : Fin L → ℝ}
    (hvk_lo : ∀ b, σmin ^ 2 ≤ vk b) (hvk_hi : ∀ b, vk b ≤ M ^ ((2 : ℝ) / 3))
    (hv0_lo : ∀ b, σmin ^ 2 ≤ v0 b) (hv0_hi : ∀ b, v0 b ≤ M ^ ((2 : ℝ) / 3))
    (L_X : Fin K_arm → Fin K_arm → ℝ) (k j0 : Fin K_arm)
    (hSigk : (∑ r : Fin K_arm, (L_X k r) ^ 2) ≤ M ^ ((2 : ℝ) / 3))
    (hSig0 : (∑ r : Fin K_arm, (L_X j0 r) ^ 2) ≤ M ^ ((2 : ℝ) / 3))
    {πk π0 : Fin L → ℝ}
    (hπk_lo : ∀ b, ε_fl ≤ πk b) (hπk_hi : ∀ b, πk b ≤ 1)
    (hπ0_lo : ∀ b, ε_fl ≤ π0 b) (hπ0_hi : ∀ b, π0 b ≤ 1)
    (hπ_term : ε_fl ≤ π_term) (hv_term : σmin ^ 2 ≤ v_term) :
    (let Q_k := ((L : ℝ))⁻¹ * ∑ b : Fin L, πk b
     let V_norm := (L : ℝ) * gaussContrastVar vk v0 πk π0 (gaussCovQuad L_X k j0 πk π0)
     V_norm ≤ 6 * M ^ ((2 : ℝ) / 3) / ε_fl ∧
     0 < ε_fl * σmin / (Real.sqrt 6 * M ^ ((1 : ℝ) / 3)) ∧
     ε_fl * σmin / (Real.sqrt 6 * M ^ ((1 : ℝ) / 3)) ≤
       Real.sqrt (π_term * v_term) / (Q_k * Real.sqrt V_norm)) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (P : Θ) (t : ℝ),
      |(μ₁ n P).real {ω | |T_seq n P ω| ≤ t} -
        (μ₂ n P).real {ω | |T_sim n P ω| ≤ t}| ≤ ε) ∧
    (∀ (ε δ_prob : ℝ), 0 < ε → 0 < δ_prob → ∀ᶠ n in atTop, ∀ P : Θ,
      (μ₁ n P).real {ω | ¬ (∀ t : ℝ,
        |Fhat n P ω t - (μ₂ n P).real {ω' | |T_sim n P ω'| ≤ t}| ≤ ε)} ≤ δ_prob ∧
      (μ₁ n P).real {ω | ¬ (∀ t : ℝ,
        |Fhat n P ω t - (μ₁ n P).real {ω' | |T_seq n P ω'| ≤ t}| ≤ ε)} ≤ δ_prob) :=
  ⟨studentized_terminal_sensitivity_lb hε hσmin hM hvk_lo hvk_hi hv0_lo hv0_hi
     L_X k j0 hSigk hSig0 hπk_lo hπk_hi hπ0_lo hπ0_hi hπ_term hv_term,
   uniform_kolmogorov_of_seqCompact hK μ₁ μ₂ T_seq T_sim param hmem ν
     (fun φ hφ Ps e he hc ↦ ⟨(hlim φ hφ Ps e he hc).1, (hlim φ hφ Ps e he hc).2.1⟩),
   uniform_cond_kolmogorov_of_seqCompact hK μ₁ μ₂ T_seq T_sim Fhat param hmem ν hlim⟩

/-! ## Fixed-grid Gaussian experiments -/

namespace Cohort

noncomputable def rowNoise {L K : ℕ} (active : Fin L → Bool)
    (W : Fin K → Fin K → ℝ) (j : Fin K) (v : ℝ) (b : Fin L) : ℝ :=
  if active b then v else v + ∑ r : Fin K, (W j r)^2

theorem rowNoise_cold {L K : ℕ} (W : Fin K → Fin K → ℝ) (j : Fin K) (v : ℝ) :
    rowNoise (L:=L) cold W j v = noise (v + ∑ r : Fin K, (W j r)^2) v := rfl

theorem rowNoise_euler {L K : ℕ} (W : Fin K → Fin K → ℝ) (j : Fin K) (v : ℝ) :
    rowNoise (L:=L) (fun _ ↦ true) W j v = fun _ ↦ v := rfl

theorem rowNoise_bounds {L K : ℕ} (active : Fin L → Bool)
    (W : Fin K → Fin K → ℝ) (j : Fin K) {v s : ℝ} (hv : s ≤ v) :
    (∀ b, s ≤ rowNoise active W j v b) ∧
    (∀ b, rowNoise active W j v b + (∑ r : Fin K, (load active W b j r)^2) ≤
        v + ∑ r : Fin K, (W j r)^2) := by
  constructor
  · intro b
    unfold rowNoise
    split
    · exact hv
    · exact hv.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · intro b
    cases h : active b <;> simp [rowNoise, load, h]

-- ---- \ref{thm:boundary-pinning} Fixed-grid envelope and moment bound. Normal pinning requires concentration of the arm shares. ----
-- > \begin{theorem}[Uniform quantile bounds and normal limits]
-- > \label{thm:boundary-pinning}
-- > Fix $L \ge 1$, $\epsilon \in (0, 1/K]$, and $\Lambda = (v^*, \Sigma_X^*, \sigma_Y^2)$ with $\min_j v_j^* \ge \underline{\sigma}^2 > 0$ and $\Sigma_X^* \succeq 0$.
-- > \begin{enumerate}
-- > \item[(i)] On a fixed grid, a single sub-Gaussian random variable bounds the absolute error in standard error units for every contrast vector.
-- > For every realization of the innovations in \eqref{eq:euler-gaussian} and every $\boldsymbol\Delta\in\R^{K-1}$,
-- > \begin{equation}
-- > \label{eq:subgaussian-envelope}
-- > \begin{aligned}
-- > &\abs{T_k^{\calG_L}(\Delta_k)} \le M_L(\xi) \\
-- > &\qwhere
-- > M_L(\xi) = \frac{1}{\epsilon\sqrt{2 L \underline{\sigma}^2}}\sum_{\ell=1}^L
-- >   \Bigl(\sqrt{v_k^*}\abs{\xi_{\varepsilon,\ell,k}} + \abs{\xi_{X,\ell,k}}
-- >     + \sqrt{v_0^*}\abs{\xi_{\varepsilon,\ell,0}} + \abs{\xi_{X,\ell,0}}\Bigr).
-- > \end{aligned}
-- > \end{equation}
-- > Hence $q_{1-\alpha,L}(\Delta_k,\boldsymbol\Delta_{-k};\Lambda)\le q_{1-\alpha}(M_L)<\infty$ for $0<\alpha<1$.
-- > The second moment and quantile also admit bounds independent of both the grid size and the contrasts,
-- > \[
-- > \begin{aligned}
-- > &\E\!\left[\abs{T_k^{\calG_L}(\Delta_k)}^2\right]
-- > \le \frac{v_k^* + \Sigma_{X,kk}^* + v_0^* + \Sigma_{X,00}^*}{\epsilon^2\underline{\sigma}^2} \\
-- > &\qand
-- > q_{1-\alpha,L}(\Delta_k, \boldsymbol{\Delta}_{-k}; \Lambda)
-- > \le \left(\frac{v_k^* + \Sigma_{X,kk}^* + v_0^* + \Sigma_{X,00}^*}{\alpha\epsilon^2\underline{\sigma}^2}\right)^{1/2}.
-- > \end{aligned}
-- > \]
-- > \item[(ii)] On any fixed grid the critical value approaches the normal quantile if the assignment probabilities of the two arms become deterministic.
-- > Specifically, along a sequence $\boldsymbol\Delta^{(r)}$ suppose $(\pi_{\ell,k}^{\calG_L},\pi_{\ell,0}^{\calG_L})\to_p(\pi_{\ell,k}^\infty,\pi_{\ell,0}^\infty)$ for constants in $[\epsilon,1]$ at each step $\ell$. Then
-- > \[
-- > T_k^{\calG_L}(\Delta_k^{(r)}) \Rightarrow \calN(0, 1)
-- > \qand
-- > \lim_{r \to \infty} q_{1-\alpha,L}\bigl(\Delta_k^{(r)}, \boldsymbol{\Delta}_{-k}^{(r)}; \Lambda\bigr) = z_{1-\alpha/2}
-- > \]
-- > for every $\alpha \in (0,1)$, where $z_{1-\alpha/2} = \Phi^{-1}(1 - \alpha/2)$.
-- > \end{enumerate}
-- > \end{theorem}
/-- Use `cold` for an unadjusted first cohort. Its residual term uses total outcome
variance and its covariate loading vanishes in the score, variance and envelope.
Both arm counts include every cohort. Setting `active` to true throughout gives
the Euler experiment. The normal limit assumes concentration of the shares. -/
theorem thm_boundary_pinning
    {L K : ℕ} [NeZero L]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ε σmin vk_res v0_res : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ : 0 < σmin)
    (hkvar : σmin ^ 2 ≤ vk_res) (hjvar : σmin ^ 2 ≤ v0_res)
    (active : Fin L → Bool) (L_X : Fin K → Fin K → ℝ) {k j0 : Fin K} (hk0 : k ≠ j0)
    {πk_pred π0_pred : Fin L → (GaussInnovIdx L K → ℝ) → ℝ}
    (hpred_k : IsPredictableProp πk_pred) (hpred_0 : IsPredictableProp π0_pred)
    (hπkp_lo : ∀ b g, ε ≤ πk_pred b g) (hπkp_hi : ∀ b g, πk_pred b g ≤ 1)
    (hπ0p_lo : ∀ b g, ε ≤ π0_pred b g) (hπ0p_hi : ∀ b g, π0_pred b g ≤ 1)
    {G : (n : ℕ) → Ω n → (GaussInnovIdx L K → ℝ)}
    (hG_meas : ∀ n, AEMeasurable (G n) (μ n))
    (hG_law : ∀ n, (μ n).map (G n) = stdGaussianFintype (GaussInnovIdx L K))
    {πW : (n : ℕ) → Ω n → (Fin L → ℝ) × (Fin L → ℝ)}
    {πW_lim : (Fin L → ℝ) × (Fin L → ℝ)}
    (hW_meas : ∀ n, AEMeasurable (πW n) (μ n))
    (hW_prob : InferenceToolkit.VanishesInProbability μ atTop (fun n ω ↦ πW n ω - πW_lim))
    (hW_bounds : ∀ n ω, (∀ b, ε ≤ (πW n ω).1 b ∧ (πW n ω).1 b ≤ 1) ∧
      (∀ b, ε ≤ (πW n ω).2 b ∧ (πW n ω).2 b ≤ 1))
    (hW_lim_bounds : (∀ b, ε ≤ πW_lim.1 b ∧ πW_lim.1 b ≤ 1) ∧
      (∀ b, ε ≤ πW_lim.2 b ∧ πW_lim.2 b ≤ 1)) :
    let vk := rowNoise active L_X k vk_res
    let v0 := rowNoise active L_X j0 v0_res
    (∀ n ω, |masked_gaussStudentizedOnStd vk v0 active L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω)| ≤
      masked_gaussEnvelopeOnStd ε σmin vk v0 active L_X k j0 (G n ω)) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      let μ_std := stdGaussianFintype (GaussInnovIdx L K)
      let T_pred := fun g ↦ masked_gaussStudentizedOnStd vk v0 active L_X k j0
        (fun b ↦ πk_pred b g) (fun b ↦ π0_pred b g) g
      let V_bound := (vk_res + (∑ r : Fin K, (L_X k r) ^ 2) +
                      v0_res + (∑ r : Fin K, (L_X j0 r) ^ 2)) / (ε ^ 2 * σmin ^ 2)
      (∫ g, (T_pred g) ^ 2 ∂μ_std) ≤ V_bound ∧
      absQuantile μ_std T_pred (1 - α) ≤ Real.sqrt (V_bound / α)) ∧
    TendstoInDistribution
      (fun n ω ↦ masked_gaussStudentizedOnStd vk v0 active L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω))
      atTop id μ (gaussianReal 0 1) ∧
    (∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n ↦ (μ n).real {ω |
        |masked_gaussStudentizedOnStd vk v0 active L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω)| ≤ z})
        atTop (𝓝 (2 * InferenceToolkit.Φ z - 1))) ∧
    (∀ α z : ℝ, 0 < α → α < 1 → 0 < z → 2 * InferenceToolkit.Φ z - 1 = 1 - α →
      Tendsto (fun n ↦ absQuantile (μ n)
        (fun ω ↦ masked_gaussStudentizedOnStd vk v0 active L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω)) (1 - α))
        atTop (𝓝 z)) := by
  dsimp only
  obtain ⟨hvk_lo,hvk_hi⟩ := rowNoise_bounds active L_X k hkvar
  obtain ⟨hv0_lo,hv0_hi⟩ := rowNoise_bounds active L_X j0 hjvar
  refine ⟨fun n ω ↦ ?_,
    fun α hα0 hα1 ↦ masked_gaussStudentized_sq_expect_le hε hσ hα0 hα1
      hvk_lo hv0_lo active L_X k j0 hvk_hi hv0_hi hpred_k hpred_0 hπkp_lo hπkp_hi hπ0p_lo hπ0p_hi,
    masked_boundaryPinning_stdGaussian hε hε1 hσ hvk_lo hv0_lo active L_X hk0
      hG_meas hG_law hW_meas hW_prob hW_bounds hW_lim_bounds⟩
  obtain ⟨hk, h0⟩ := hW_bounds n ω
  exact masked_envelope hε hσ
    (fun b ↦ (hk b).1) (fun b ↦ (hk b).2)
    (fun b ↦ (h0 b).1) (fun b ↦ (h0 b).2)
    hvk_lo hv0_lo active L_X k j0 (G n ω)

end Cohort

/-! ## Euler formula with a common loading at every step -/

/-- The all-active formula allows a separate residual variance at each step. -/
theorem thm_boundary_pinning
    {L K : ℕ} [NeZero L]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ε σmin vk_max v0_max : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ : 0 < σmin)
    {vk v0 : Fin L → ℝ}
    (hvk_lo : ∀ b, σmin ^ 2 ≤ vk b) (hvk_hi : ∀ b, vk b ≤ vk_max)
    (hv0_lo : ∀ b, σmin ^ 2 ≤ v0 b) (hv0_hi : ∀ b, v0 b ≤ v0_max)
    (L_X : Fin K → Fin K → ℝ) {k j0 : Fin K} (hk0 : k ≠ j0)
    {πk_pred π0_pred : Fin L → (GaussInnovIdx L K → ℝ) → ℝ}
    (hpred_k : IsPredictableProp πk_pred) (hpred_0 : IsPredictableProp π0_pred)
    (hπkp_lo : ∀ b g, ε ≤ πk_pred b g) (hπkp_hi : ∀ b g, πk_pred b g ≤ 1)
    (hπ0p_lo : ∀ b g, ε ≤ π0_pred b g) (hπ0p_hi : ∀ b g, π0_pred b g ≤ 1)
    {G : (n : ℕ) → Ω n → (GaussInnovIdx L K → ℝ)}
    (hG_meas : ∀ n, AEMeasurable (G n) (μ n))
    (hG_law : ∀ n, (μ n).map (G n) = stdGaussianFintype (GaussInnovIdx L K))
    {πW : (n : ℕ) → Ω n → (Fin L → ℝ) × (Fin L → ℝ)}
    {πW_lim : (Fin L → ℝ) × (Fin L → ℝ)}
    (hW_meas : ∀ n, AEMeasurable (πW n) (μ n))
    (hW_prob : InferenceToolkit.VanishesInProbability μ atTop (fun n ω ↦ πW n ω - πW_lim))
    (hW_bounds : ∀ n ω, (∀ b, ε ≤ (πW n ω).1 b ∧ (πW n ω).1 b ≤ 1) ∧
      (∀ b, ε ≤ (πW n ω).2 b ∧ (πW n ω).2 b ≤ 1))
    (hW_lim_bounds : (∀ b, ε ≤ πW_lim.1 b ∧ πW_lim.1 b ≤ 1) ∧
      (∀ b, ε ≤ πW_lim.2 b ∧ πW_lim.2 b ≤ 1)) :
    (∀ n ω, |gaussStudentizedOnStd vk v0 L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω)| ≤
      gaussEnvelopeOnStd ε σmin vk v0 L_X k j0 (G n ω)) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      let μ_std := stdGaussianFintype (GaussInnovIdx L K)
      let T_pred := fun g ↦ gaussStudentizedOnStd vk v0 L_X k j0
        (fun b ↦ πk_pred b g) (fun b ↦ π0_pred b g) g
      let V_bound := (vk_max + (∑ r : Fin K, (L_X k r) ^ 2) +
                      v0_max + (∑ r : Fin K, (L_X j0 r) ^ 2)) / (ε ^ 2 * σmin ^ 2)
      (∫ g, (T_pred g) ^ 2 ∂μ_std) ≤ V_bound ∧
      absQuantile μ_std T_pred (1 - α) ≤ Real.sqrt (V_bound / α)) ∧
    TendstoInDistribution
      (fun n ω ↦ gaussStudentizedOnStd vk v0 L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω))
      atTop id μ (gaussianReal 0 1) ∧
    (∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n ↦ (μ n).real {ω |
        |gaussStudentizedOnStd vk v0 L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω)| ≤ z})
        atTop (𝓝 (2 * InferenceToolkit.Φ z - 1))) ∧
    (∀ α z : ℝ, 0 < α → α < 1 → 0 < z → 2 * InferenceToolkit.Φ z - 1 = 1 - α →
      Tendsto (fun n ↦ absQuantile (μ n)
        (fun ω ↦ gaussStudentizedOnStd vk v0 L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω)) (1 - α))
        atTop (𝓝 z)) := by
  refine ⟨fun n ω ↦ ?_,
    fun α hα0 hα1 ↦ gaussStudentized_sq_expect_le hε hσ hα0 hα1
      hvk_lo hvk_hi hv0_lo hv0_hi L_X k j0 hpred_k hpred_0 hπkp_lo hπkp_hi hπ0p_lo hπ0p_hi,
    boundaryPinning_stdGaussian hε hε1 hσ hvk_lo hv0_lo L_X hk0
      hG_meas hG_law hW_meas hW_prob hW_bounds hW_lim_bounds⟩
  obtain ⟨hk, h0⟩ := hW_bounds n ω
  exact abs_gaussStudentized_le_envelope hε hσ
    (fun b ↦ (hk b).1) (fun b ↦ (hk b).2)
    (fun b ↦ (h0 b).1) (fun b ↦ (h0 b).2)
    hvk_lo hv0_lo (gaussCovQuad_nonneg L_X k j0 (πW n ω).1 (πW n ω).2)
    (fun b ↦ G n ω (Sum.inl (b, k))) (gaussCovInnov L_X k (G n ω))
    (fun b ↦ G n ω (Sum.inl (b, j0))) (gaussCovInnov L_X j0 (G n ω))

-- ---- \ref{thm:localized-validity} Coverage given convergence and box coverage. Width requires tightness and local quantile pinning. ----
-- > \begin{theorem}[Coverage and recovery of normal width]
-- > \label{thm:localized-validity}
-- > Suppose the assumptions of \Cref{thm:gaussian-coupling} hold.
-- > Let $\alpha_1=\alpha_{1,n}\in[0,\alpha)$ be constant or decrease to zero and let the nonempty set $\calU_n$ satisfy
-- > \[
-- > \sup_{P\in\mathcal P}\Pr_P\bigl(\boldsymbol\Delta_{-k}(P)\notin\calU_n\bigr)\le\alpha_{1,n}+o(1).
-- > \]
-- > \begin{enumerate}
-- > \item[(i)] Global and localized calibration both give uniform asymptotic coverage,
-- > \[
-- > \liminf_{n \to \infty} \inf_{P \in \mathcal{P}}
-- > \Pr_P\bigl(\Delta_k(P) \in C_{n,k}^{1-\alpha}\bigr) \ge 1 - \alpha.
-- > \]
-- > \item[(ii)] Suppose neither arm $k$ nor arm $0$ ties another arm for the lead, and every nonleading arm's gap to the lead outgrows the uncertainty in the other contrasts.
-- > Specifically, along $P_n\in\mathcal P$ let $g_n$ be the smallest strictly positive gap $\max_{0\le r<K}\Delta_r(P_n)-\Delta_j(P_n)$ across $0\le j<K$.
-- > Suppose $\alpha_{1,n}\to0$ and, for some $\ell_n\ge1$,
-- > \[
-- > \sup_{u\in\calU_n}\sqrt n\,\norm{u-\boldsymbol\Delta_{-k}(P_n)}_\infty=O_p(\ell_n)
-- > \qand \frac{\sqrt n\,g_n}{\ell_n}\to\infty.
-- > \]
-- > Then for every $R>0$ the critical value approaches the normal quantile uniformly within $R$ standard errors of the truth,
-- > \[
-- > \sup_{\abs{\Delta-\Delta_k(P_n)}\le R\sqrt{\widehat V_{k,0}}}
-- > \abs{c_n^*(\Delta)-z_{1-\alpha/2}}\to_p0,
-- > \]
-- > and the width approaches the normal width at the realized allocation,
-- > \[
-- > \frac{|C_{n,k}^{1-\alpha}|}{2 z_{1-\alpha/2}\sqrt{\widehat{V}_{k,0}}} \to_p 1.
-- > \]
-- > \end{enumerate}
-- > \end{theorem}
/-- Compact-subsequence Pólya / Berger–Boos coverage reduction (`Part (i)`) from named weak-convergence
and atomless-limit premises, deterministic inner/outer `Icc` sandwich (`inverted_ci_diameter_sandwich`),
and end-to-end candidate-dependent inverted-set width ratio `(sSup C_n - sInf C_n) / (2 z SEhat_n) - 1 →_p 0`
(`inverted_ci_diameter_ratio_tendsto`, `Part (ii)`). -/
theorem thm_localized_validity_reduction
    {Θ E U : Type*} [TopologicalSpace E] {K : Set E} (hK : IsSeqCompact K)
    {Ω : ℕ → Θ → Type*} [∀ n P, MeasurableSpace (Ω n P)]
    (μ : (n : ℕ) → (P : Θ) → Measure (Ω n P)) [∀ n P, IsProbabilityMeasure (μ n P)]
    (T_stat c_star q_hat : (n : ℕ) → (P : Θ) → Ω n P → ℝ)
    (Fhat : (n : ℕ) → (P : Θ) → Ω n P → ℝ → ℝ)
    (U_set : (n : ℕ) → (P : Θ) → Ω n P → Set U)
    (u_true : Θ → U)
    (param : ℕ → Θ → E) (hmem : ∀ n P, param n P ∈ K)
    (ν : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (ν e)]
    [∀ e, NullSingletonClass (ν e)]
    {α α₁ z : ℝ} (hα_pos : 0 < 1 - α) (hα₁_nn : 0 ≤ α₁) (hα₁_lt : α₁ < α) (hz : 0 < z)
    (hq_def : ∀ n P ω, 1 - α + α₁ ≤ Fhat n P ω (q_hat n P ω))
    (hsup : ∀ n P ω, u_true P ∈ U_set n P ω → q_hat n P ω ≤ c_star n P ω)
    (hbox : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ P : Θ,
      (μ n P).real {ω | u_true P ∉ U_set n P ω} ≤ α₁ + δ)
    (hsub : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (P_seq : ℕ → Θ) (e_inf : E),
      e_inf ∈ K → Tendsto (fun k ↦ param (φ k) (P_seq k)) atTop (𝓝 e_inf) →
      TendstoInDistribution (fun k ↦ T_stat (φ k) (P_seq k)) atTop id
        (fun k ↦ μ (φ k) (P_seq k)) (ν e_inf) ∧
      (∀ δ > (0 : ℝ), Tendsto (fun k ↦ (μ (φ k) (P_seq k)).real
        {ω | ¬ (∀ t : ℝ, |Fhat (φ k) (P_seq k) ω t - symmCdf (ν e_inf) t| ≤ δ)})
        atTop (𝓝 0))) :
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ P : Θ,
      1 - α - ε ≤ (μ n P).real {ω | |T_stat n P ω| ≤ c_star n P ω}) ∧
    (∀ (est Δ₀ se ε B : ℝ) (c : ℝ → ℝ),
      0 < se → 0 ≤ ε → ε ≤ z → z ≤ B → |est - Δ₀| / se ≤ B → (∀ Δ, c Δ ≤ B) →
      (∀ Δ, |Δ - Δ₀| ≤ (2 * B + z) * se → |c Δ - z| ≤ ε) →
      est - (z - ε) * se ≤ est + (z - ε) * se ∧
      Set.Icc (est - (z - ε) * se) (est + (z - ε) * se) ⊆ {Δ : ℝ | |est - Δ| / se ≤ c Δ} ∧
      {Δ : ℝ | |est - Δ| / se ≤ c Δ} ⊆ Set.Icc (est - (z + ε) * se) (est + (z + ε) * se)) ∧
    (∀ (Pseq : ℕ → Θ)
       (est Δ₀ SEhat : (n : ℕ) → Ω n (Pseq n) → ℝ)
       (c_curve : (n : ℕ) → Ω n (Pseq n) → ℝ → ℝ),
      (∀ n ω, 0 < SEhat n ω) →
      (∀ δ > (0 : ℝ), ∃ B ≥ z, ∀ᶠ n in atTop,
        (μ n (Pseq n)).real {ω | ¬ (|est n ω - Δ₀ n ω| / SEhat n ω ≤ B ∧
          ∀ Δ, c_curve n ω Δ ≤ B)} ≤ δ) →
      (∀ (M ε_pin : ℝ), 0 < M → 0 < ε_pin →
        Tendsto (fun n ↦ (μ n (Pseq n)).real
          {ω | ¬ (∀ Δ, |Δ - Δ₀ n ω| ≤ M * SEhat n ω → |c_curve n ω Δ - z| ≤ ε_pin)})
          atTop (𝓝 0)) →
      InferenceToolkit.VanishesInProbability (fun n ↦ μ n (Pseq n)) atTop
        (fun n ω ↦
          (sSup {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ} -
           sInf {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ}) /
          (2 * z * SEhat n ω) - 1)) :=
  ⟨localized_ci_uniform_validity_atomless hK μ T_stat c_star q_hat Fhat U_set u_true
     param hmem ν hα_pos hα₁_nn hα₁_lt hq_def hsup hbox hsub,
   fun _ _ _ _ _ _ hse hε_nn hε_le hzB hpiv hglob hloc ↦
     inverted_ci_diameter_sandwich hse hz hε_nn hε_le hzB hpiv hglob hloc,
   fun Pseq est Δ₀ SEhat c_curve hSE htight hpin ↦
     inverted_ci_diameter_ratio_tendsto (fun n ↦ μ n (Pseq n)) est Δ₀ SEhat c_curve hz hSE htight hpin⟩

/-! The next declaration includes the following bounds and fixed-prefix limit. -/
-- > \begin{proposition}[Bounds and normal limits at stopping]
-- > \label{prop:stopped-pinning}
-- > Use the stopping rule above under \Cref{assu:policy} with the estimator of \Cref{sec:setup} and the simulation parameters of \Cref{thm:boundary-pinning}.
-- > \begin{enumerate}
-- > \item[(i)] Coupling as in \Cref{prop:location-invariance} preserves $(A_{1:n},\pi_{1:n})$ and, if all arms have been pulled by $\ceil{s_{\min}n}$, also $(\tau_n,T_{\tau_n,k}(\Delta_k(P)))$.
-- > For any simulated stopping step at or after $s_{\min}$, the absolute studentized error is bounded pointwise by $\max_{\ell:s_\ell\ge s_{\min}}M_\ell(\xi)$.
-- > Uniformly over $L$ and the contrasts,
-- > \[
-- > \E\!\left[\max_{\ell : s_\ell \ge s_{\min}}\abs{T_{\ell,k}^{\calG_L}(\Delta_k)}^2\right]
-- > \le \frac{4(v_k^* + \Sigma_{X,kk}^* + v_0^* + \Sigma_{X,00}^*)}{s_{\min}^2\epsilon^2\underline{\sigma}^2},
-- > \]
-- > so $q_{1-\alpha,L}^{\mathrm{stop}}(\Delta_k, \boldsymbol{\Delta}_{-k}; \Lambda) \le 2\bigl\{(v_k^* + \Sigma_{X,kk}^* + v_0^* + \Sigma_{X,00}^*)/(\alpha s_{\min}^2\epsilon^2\underline{\sigma}^2)\bigr\}^{1/2}$ for every $\alpha \in (0, 1)$.
-- > \item[(ii)] Fix $L$. Suppose along $\boldsymbol\Delta^{(r)}$ that $\Pr(\tau^{\calG_L}=\ell^*)\to1$ for a fixed $\ell^*$ and that both arms' assignment probabilities converge in probability to constants through $\ell^*$. Then
-- > \[
-- > T_{\tau^{\calG_L},k}^{\calG_L}(\Delta_k^{(r)})\Rightarrow\calN(0,1)
-- > \qand
-- > q_{1-\alpha,L}^{\mathrm{stop}}(\Delta_k^{(r)},\boldsymbol\Delta_{-k}^{(r)};\Lambda)\to z_{1-\alpha/2}.
-- > \]
-- > \end{enumerate}
-- > \end{proposition}

-- ---- \ref{thm:stopped-validity} Shift identity and bounds given moment, stopping, comparison and pinning assumptions ----
-- > \begin{theorem}[Coverage at stopping]
-- > \label{thm:stopped-validity}
-- > Suppose the assumptions of \Cref{thm:gaussian-coupling} hold.
-- > Use the monitoring rule and slack above, with $\alpha_1=\alpha_{1,n}\in[0,\alpha)$ constant or decreasing to zero.
-- > If the nonempty set $\calU_{\tau_n}$ satisfies
-- > \[
-- >   \sup_{P\in\mathcal P}\Pr_P\bigl(\boldsymbol{\Delta}_{-k}(P)\notin\calU_{\tau_n}\bigr)
-- >   \le \alpha_{1,n}+o(1)
-- > \]
-- > then the stopped set \eqref{eq:stopped-ci} satisfies
-- > \[
-- > \liminf_{n \to \infty} \inf_{P \in \mathcal{P}}
-- > \Pr_P\bigl(\Delta_k(P) \in C_{\tau_n,k}^{1-\alpha}\bigr) \ge 1 - \alpha.
-- > \]
-- > At fixed checkpoints assume also the separation and confidence set conditions of \Cref{thm:localized-validity}(ii) with $\calU_{\tau_n}$ in place of $\calU_n$. Then
-- > \[
-- > \frac{|C_{\tau_n,k}^{1-\alpha}|}{2z_{1-\alpha/2}\sqrt{\widehat V_{\tau_n,k,0}}}\to_p1.
-- > \]
-- > \end{theorem}
/-- For the stopped proposition this gives shift invariance, envelope domination,
the quantile bound given a second moment, and the Gaussian limit on a fixed prefix
under share concentration. The maximal second moment bound is in StoppingAtoms.
For coverage it gives the Lévy comparison for a supplied error budget, and for width
it takes tightness and local quantile convergence as inputs. -/
theorem thm_stopped_validity_reduction
    {M Lstar K : ℕ} [NeZero M] [NeZero Lstar] [NeZero K]
    {n_seq t_min : ℕ} (ht_min_n : t_min ≤ n_seq)
    (S_mon : Finset ℕ) (hS_min : ∀ t ∈ S_mon, t_min ≤ t)
    (c_thr : ℕ → Fin K → ℝ)
    (seqPol : SeqPolicy K) (r_idx : ℕ → ℕ) (hr_idx : ∀ s, r_idx s ≤ s)
    (chooseArm : SeqChoice K) (gtilde : SeqPredictor K) (hgtilde : IsShiftInvariantPred gtilde)
    (Vhat_seq : ℕ → (ℕ → Fin K) → (ℕ → Fin K → ℝ) → (ℕ → Fin K → ℝ) → Fin K → ℝ)
    (hVhat_seq : IsShiftInvariantVar Vhat_seq)
    (θ_seq : Fin K → ℝ) (Y_seq : ℕ → Fin K → ℝ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ε σmin : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ : 0 < σmin)
    {vk v0 : Fin Lstar → ℝ} (hvk : ∀ b, σmin ^ 2 ≤ vk b) (hv0 : ∀ b, σmin ^ 2 ≤ v0 b)
    (L_X : Fin K → Fin K → ℝ) {k j0 : Fin K} (hk0 : k ≠ j0)
    {G : (n : ℕ) → Ω n → (GaussInnovIdx Lstar K → ℝ)}
    (hG_meas : ∀ n, AEMeasurable (G n) (μ n))
    (hG_law : ∀ n, (μ n).map (G n) = stdGaussianFintype (GaussInnovIdx Lstar K))
    {πW : (n : ℕ) → Ω n → (Fin Lstar → ℝ) × (Fin Lstar → ℝ)}
    {πW_lim : (Fin Lstar → ℝ) × (Fin Lstar → ℝ)}
    (hW_meas : ∀ n, AEMeasurable (πW n) (μ n))
    (hW_prob : InferenceToolkit.VanishesInProbability μ atTop (fun n ω ↦ πW n ω - πW_lim))
    (hW_bounds : ∀ n ω, (∀ b, ε ≤ (πW n ω).1 b ∧ (πW n ω).1 b ≤ 1) ∧
      (∀ b, ε ≤ (πW n ω).2 b ∧ (πW n ω).2 b ≤ 1))
    (hW_lim_bounds : (∀ b, ε ≤ πW_lim.1 b ∧ πW_lim.1 b ≤ 1) ∧
      (∀ b, ε ≤ πW_lim.2 b ∧ πW_lim.2 b ≤ 1))
    (T_fam E_fam : (n : ℕ) → Fin M → Ω n → ℝ)
    (hdom : ∀ n ω m, |T_fam n m ω| ≤ E_fam n m ω)
    (τ : (n : ℕ) → Ω n → Fin M) (mstar : Fin M)
    (hT_meas : ∀ n m, AEMeasurable (T_fam n m) (μ n))
    (hτ_meas : ∀ n, Measurable (τ n))
    (hT_mstar : ∀ n ω, T_fam n mstar ω =
      gaussStudentizedOnStd vk v0 L_X k j0 (πW n ω).1 (πW n ω).2 (G n ω))
    (hτ_conc : Tendsto (fun n ↦ (μ n).real {ω | τ n ω ≠ mstar}) atTop (𝓝 0)) :
    (let Ytilde : ℕ → Fin K → ℝ := fun u j ↦ Y_seq u j - θ_seq 0
     let A_Y := seqRolloutArm seqPol r_idx chooseArm gtilde Y_seq
     let π_Y := seqRolloutProp seqPol r_idx chooseArm gtilde Y_seq
     let g_Y := seqRolloutPred seqPol r_idx chooseArm gtilde Y_seq
     let A_0 := seqRolloutArm seqPol r_idx chooseArm gtilde Ytilde
     let π_0 := seqRolloutProp seqPol r_idx chooseArm gtilde Ytilde
     let g_0 := seqRolloutPred seqPol r_idx chooseArm gtilde Ytilde
     let τ_Y := seqStopTime n_seq S_mon c_thr
       (fun t j ↦ seqPrefixStudentized t A_Y π_Y Y_seq g_Y Vhat_seq j 0)
     let τ_0 := seqStopTime n_seq S_mon c_thr
       (fun t j ↦ seqPrefixStudentized t A_0 π_0 Ytilde g_0 Vhat_seq j 0)
     (A_Y = A_0 ∧ π_Y = π_0) ∧
     ((∀ j : Fin K, 0 < seqPrefixPullCount t_min A_Y j) →
       τ_Y = τ_0 ∧
       seqPrefixStudentized τ_Y A_Y π_Y Y_seq g_Y Vhat_seq k (θ_seq k - θ_seq 0) =
         seqPrefixStudentized τ_0 A_0 π_0 Ytilde g_0 Vhat_seq k (contrastProfile θ_seq k))) ∧
    (∀ n ω, |T_fam n (τ n ω) ω| ≤ Finset.univ.sup' Finset.univ_nonempty (fun m ↦ E_fam n m ω)) ∧
    (∀ (n : ℕ) (T_stop : Ω n → ℝ) (V_bd α : ℝ),
      AEMeasurable T_stop (μ n) → Integrable (fun ω ↦ (T_stop ω) ^ 2) (μ n) →
      (∫ ω, (T_stop ω) ^ 2 ∂(μ n)) ≤ V_bd → 0 < α → α < 1 →
      absQuantile (μ n) T_stop (1 - α) ≤ Real.sqrt (V_bd / α)) ∧
    TendstoInDistribution (fun n ω ↦ T_fam n (τ n ω) ω) atTop id μ (gaussianReal 0 1) ∧
    (∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n ↦ (μ n).real {ω | |T_fam n (τ n ω) ω| ≤ z})
        atTop (𝓝 (2 * InferenceToolkit.Φ z - 1))) ∧
    (∀ α z : ℝ, 0 < α → α < 1 → 0 < z → 2 * InferenceToolkit.Φ z - 1 = 1 - α →
      Tendsto (fun n ↦ absQuantile (μ n) (fun ω ↦ T_fam n (τ n ω) ω) (1 - α))
        atTop (𝓝 z)) ∧
    (∀ {U : Type*} (n : ℕ) (T_obs c_st q_h : Ω n → ℝ) (U_s : Ω n → Set U) (u_tr : U)
      (Fh : Ω n → ℝ → ℝ) (F_inf : ℝ → ℝ) (α α₁ η ν_sl δ_box δ_plug : ℝ),
      0 < η → 3 * η ≤ ν_sl → 0 < 1 - α + α₁ + η → 1 - α + α₁ + η < 1 →
      Monotone F_inf → (∀ a, ContinuousWithinAt F_inf (Set.Ici a) a) →
      F_inf (-1) ≤ 0 → Tendsto F_inf atTop (𝓝 1) → (∀ ω, Monotone (Fh ω)) →
      (∀ ω, 1 - α + α₁ + ν_sl ≤ Fh ω (q_h ω)) →
      (∀ t, F_inf (t - η) - η ≤ (μ n).real {ω | |T_obs ω| ≤ t}) →
      (μ n).real {ω | ¬ (∀ t, Fh ω t ≤ F_inf (t + η) + η)} ≤ δ_plug →
      (μ n).real {ω | u_tr ∉ U_s ω} ≤ α₁ + δ_box →
      (∀ ω, u_tr ∈ U_s ω → q_h ω + ν_sl ≤ c_st ω) →
      1 - α - δ_box - δ_plug ≤ (μ n).real {ω | |T_obs ω| ≤ c_st ω}) ∧
    (∀ (est Δ₀ SEhat : (n : ℕ) → Ω n → ℝ) (c_curve : (n : ℕ) → Ω n → ℝ → ℝ) (z : ℝ),
      0 < z → (∀ n ω, 0 < SEhat n ω) →
      (∀ δ > (0 : ℝ), ∃ B ≥ z, ∀ᶠ n in atTop,
        (μ n).real {ω | ¬ (|est n ω - Δ₀ n ω| / SEhat n ω ≤ B ∧
          ∀ Δ, c_curve n ω Δ ≤ B)} ≤ δ) →
      (∀ (M_w ε_pin : ℝ), 0 < M_w → 0 < ε_pin →
        Tendsto (fun n ↦ (μ n).real
          {ω | ¬ (∀ Δ, |Δ - Δ₀ n ω| ≤ M_w * SEhat n ω → |c_curve n ω Δ - z| ≤ ε_pin)})
          atTop (𝓝 0)) →
      InferenceToolkit.VanishesInProbability μ atTop
        (fun n ω ↦
          (sSup {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ} -
           sInf {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ}) /
          (2 * z * SEhat n ω) - 1)) := by
  obtain ⟨hdist, hcov, hquant⟩ := stoppedBoundaryPinning_stdGaussian
    hε hε1 hσ hvk hv0 L_X hk0 hG_meas hG_law hW_meas hW_prob hW_bounds hW_lim_bounds
    T_fam τ mstar hT_meas hτ_meas hT_mstar hτ_conc
  exact ⟨seqStopped_eq_refCentered ht_min_n S_mon hS_min c_thr seqPol r_idx hr_idx
           chooseArm gtilde hgtilde Vhat_seq hVhat_seq θ_seq Y_seq k,
         fun n ω ↦ abs_stoppedStudentized_le_supEnvelope
           (fun m ↦ T_fam n m ω) (fun m ↦ E_fam n m ω) (hdom n ω) (τ n ω),
         fun n T_stop V_bd α hTm hTsq hVbd hα0 hα1 ↦
           absQuantile_le_of_sq_expect_le (μ n) hTm hTsq hVbd hα0 hα1,
         hdist, hcov, hquant,
         fun n T_obs c_st q_h U_s u_tr Fh F_inf α α₁ η ν_sl δ_box δ_plug
           hη hν hlo hhi hFm hFrc hFn hFt hFhm hqd hlt hlp hbx hsp ↦
           localized_ci_coverage_levy (μ n) T_obs c_st U_s u_tr q_h Fh F_inf
             hη hν hlo hhi hFm hFrc hFn hFt hFhm hqd hlt hlp hbx hsp,
         fun est Δ₀ SEhat c_curve z hz hSE htight hpin ↦
           inverted_ci_diameter_ratio_tendsto μ est Δ₀ SEhat c_curve hz hSE htight hpin⟩

/-! ## Archived contextual estimator identities -/
-- Historical quotation of lem:ar-decomposition from main.tex at pre-localized-short-20261218.
-- The contextual argument is archived as a sketch. This declaration has no current paper target.
--   \begin{lemma}[Exact shift equivariance and retrospective bias cancellation of \textrm{AR-KRR}]
--   \label{lem:ar-decomposition}
--   Fix $t \ge 1$, arm $k \in \{0, \dots, K-1\}$, and stored propensities $\{\pi_u(k \mid \cdot)\}_{u=1}^t$ with $\bar{\pi}_{t,k}(x) = t^{-1}\sum_{u=1}^t \pi_u(k \mid x) > 0$ and $\gamma_{t,k}(x) = 1/\bar{\pi}_{t,k}(x)$.
--   \begin{enumerate}
--   \item[(i)] Whenever shifting $Y_u(j) \mapsto Y_u(j) + \delta_j$ shifts $\hat{\mu}_{t,k} \mapsto \hat{\mu}_{t,k} + \delta_k$, the marginal estimator $\hat{\theta}_{t,k}^{\mathrm{AR}} = \hat{\xi}_{t,k}^{\mathrm{AR}}(1)$ shifts by $\delta_k$ while $\hat{\xi}_{t,k}^{\mathrm{AR}}(\tilde{\phi}_{t,\ell})$ is unchanged for every empirically centered probe $\sum_{u=1}^t \tilde{\phi}_{t,\ell}(X_u) = 0$.
--   \item[(ii)] For any probe $\phi : \mathcal{X} \to \R$, true regression $\mu_k(x) = \E_P[Y(k) \mid X = x]$ with $\varepsilon_u(k) = Y_u(k) - \mu_k(X_u)$, and population expectation $\E_X$ under $P_X$,
--   \begin{equation}
--   \label{eq:ar-exact-decomp}
--   \begin{aligned}
--   \hat{\xi}_{t,k}^{\mathrm{AR}}(\phi) - \E_X[\phi(X)\mu_k(X)]
--   &= (\mathbb{P}_t - \E_X)(\phi\hat{\mu}_{t,k})
--     + Q_{t,k}\bigl[\gamma_{t,k}\phi(\mu_k - \hat{\mu}_{t,k})\bigr] \\
--   &\quad + \frac{1}{t}\sum_{u=1}^t \ind{A_u = k}\gamma_{t,k}(X_u)\phi(X_u)\varepsilon_u(k),
--   \end{aligned}
--   \end{equation}
--   where $Q_{t,k}[f] = t^{-1}\sum_{u=1}^t \bigl\{\ind{A_u = k}f(X_u) - \E_X[\pi_u(k \mid X)f(X)]\bigr\}$ has $\calF_{u-1}$-conditional mean zero summands for every deterministic $f \in L_2(P_X)$.
--   \end{enumerate}
--   \end{lemma}
/-- Exact finite-sample shift equivariance (`φ ≡ 1`), empirically centered probe invariance
(`∑_s φ̃(X_s) = 0`), retrospective bias-cancellation decomposition (`πbar * γ ≡ 1`), and
conditional mean-zero property of each `Q_{t,k}` summand. -/
theorem lem_ar_decomposition {t K : ℕ} [NeZero t]
    {XType : Type*} [MeasurableSpace XType] (P_X : Measure XType)
    (E_X : (XType → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin t → XType) (A : Fin t → Fin K) (Y : Fin t → Fin K → ℝ)
    (π : Fin t → XType → Fin K → ℝ) (μ μhat φ φtilde : XType → ℝ)
    (δ : Fin K → ℝ) (k : Fin K) (s₀ : Fin t) (f : XType → ℝ)
    (hcent : (∑ s : Fin t, φtilde (X s)) = 0)
    (hpos : ∀ x, 0 < retroProp π k x) :
    augRetro X A (fun s j ↦ Y s j + δ j) π (fun x ↦ μhat x + δ k) (fun _ ↦ 1) k =
      augRetro X A Y π μhat (fun _ ↦ 1) k + δ k ∧
    augRetro X A (fun s j ↦ Y s j + δ j) π (fun x ↦ μhat x + δ k) φtilde k =
      augRetro X A Y π μhat φtilde k ∧
    augRetro X A Y π μhat φ k - E_X (fun x ↦ φ x * μ x) =
      empDiff E_X X (fun x ↦ φ x * μhat x) +
      retroMartAvg E_X X A π k (fun x ↦ retroWeight π k x * φ x * (μ x - μhat x)) +
      retroNoiseAvg X A Y μ π φ k ∧
    (∫ x, catExpect (π s₀ x) (fun a ↦ armInd a k * f x) ∂P_X) -
      (∫ x, π s₀ x k * f x ∂P_X) = 0 :=
  ⟨augRetro_shift_const_probe X A Y π μhat δ k,
   augRetro_shift_centered_probe X A Y π μhat φtilde δ k hcent,
   augRetro_exact_decomposition E_X X A Y π μ μhat φ k hpos,
   expected_retroMartStep_eq_zero P_X (π s₀) f k⟩

-- Historical quotation of lem:krr-prefix from main.tex at pre-localized-short-20261218.
-- The contextual argument is archived as a sketch. This declaration has no current paper target.
--   \begin{lemma}[Prefix-uniform adaptive \textrm{KRR} tightness and self-adjoint balancing duality]
--   \label{lem:krr-prefix}
--   Under \Cref{assu:rkhs-context}(i), $\pi_u(k \mid x) \ge \epsilon$, and $\lambda_r = \lambda_0 r^{-1/2}$ ($\lambda_0 > 0$) on $r \in \{\ceil{s_0 n}, \dots, n\}$, unpenalized-intercept \textrm{KRR} $\hat{\mu}_{r,k} = \hat{b}_{r,k} + \hat{h}_{r,k}$ centered by $\theta_k(P)$ satisfies $\max_{s_0 n \le r \le n}(\abs{\hat{b}_{r,k} - \theta_k(P)} + \norm{\hat{h}_{r,k}}_{\calH,0}) = O_p(1)$ and $\max_{s_0 n \le r \le n}\norm{\hat{\mu}_{r,k} - \mu_{k,P}}_{L_2(P_X)}^2 = O_p(n^{-1/2})$ uniformly over $P \in \mathcal{P}_{\mathrm{ctx}}$. Moreover, for any self-adjoint operator $T$ on $\calH$ with $(T + \eta I)\hat{\mu}^{\mathrm{sig}} = T\mu$ and $(T + \eta I)\hat{\gamma} = \hat{m}$, $\inner{\hat{m}, \hat{\mu}^{\mathrm{sig}} - \mu}_{\calH} = -\eta\inner{\hat{\gamma}, \mu}_{\calH}$.
--   \end{lemma}
/-- Historical quadratic basic-inequality seminorm bound (`h ≤ R + 2 * m / lam`)
and exact self-adjoint ridge balancing-weight duality (`⟪mhat, μ_sig - μ⟫ = -η ⟪γhat, μ⟫`). -/
theorem lem_krr_prefix_algebraic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam h R m : ℝ} (hlam : 0 < lam) (hh : 0 ≤ h) (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hquad : lam * h ^ 2 ≤ lam * R ^ 2 + 2 * m * (h + R))
    (T : H →ₗ[ℝ] H) (hsym : ∀ u v : H, inner ℝ (T u) v = inner ℝ u (T v))
    (η : ℝ) (μ μ_sig mhat γhat : H)
    (hsig : T μ_sig + η • μ_sig = T μ)
    (hdual : T γhat + η • γhat = mhat) :
    h ≤ R + 2 * m / lam ∧
    (inner ℝ mhat (μ_sig - μ) = -η * inner ℝ γhat μ ∧
      |inner ℝ mhat (μ_sig - μ)| ≤ |η| * ‖γhat‖ * ‖μ‖) :=
  ⟨krr_quad_seminorm_bound hlam hh hR hm hquad,
   ridge_duality_bias_identity T hsym η μ μ_sig mhat γhat hsig hdual⟩

-- Historical quotation of lem:softmax-dyadic-bounds from main.tex at be616e9.
-- The exponent check now appears in the proof of the Gaussian approximation.
--   \begin{lemma}[Anchored multi-scale Softmax derivative, singular-origin exponent, and dyadic-prefix bounds]
--   \label{lem:softmax-dyadic-bounds}\leavevmode
--   \begin{enumerate}
--   \item[(i)] For every $\kappa > 1/2$, $\beta(\kappa) = \frac{1}{2} - \frac{1}{4}\min\{\kappa - \frac{1}{2}, \frac{1}{2}\}$ satisfies $0 < \beta(\kappa) < 1/2$, $1 - 2\beta(\kappa) > 0$, $\kappa + \beta(\kappa) - 1 > 0$, and $2\kappa - 1 > 0$; moreover, for any $r \in [0, 1)$, $C_{\mathrm{AR}}, A \ge 0$, and $B_0, \dots, B_{M-1}$ satisfying $B_j \le C_{\mathrm{AR}} A r^j$, $\sum_{j=0}^{M-1} B_j \le C_{\mathrm{AR}} A / (1 - r)$.
--   \item[(ii)] For every integer $q \ge 0$, $\delta > 0$, and $\Lambda \ge 0$, $(1 + \Lambda)^q \exp(-\Lambda\delta / 2) \le \exp(\delta / 2)(2q / \delta)^q$; moreover, for any $a, da \in \R^K$ with $a_i \ge 0$ and $a_{r_*} = 1$ for some $r_*$, $\abs{\{da_j(\sum_i a_i) - a_j(\sum_i da_i)\} / (\sum_i a_i)^2} \le \abs{da_j} + \sum_i \abs{da_i}$.
--   \end{enumerate}
--   \end{lemma}
/-- Exponent window, geometric sum and derivative bounds in the historical lemma above. -/
theorem lem_softmax_dyadic_bounds {K : ℕ} {κ : ℝ} (hκ : 1 / 2 < κ) :
    (0 < rkhsOriginBeta κ ∧
      rkhsOriginBeta κ < 1 / 2 ∧
      0 < 1 - 2 * rkhsOriginBeta κ ∧
      0 < κ + rkhsOriginBeta κ - 1 ∧
      0 < 2 * κ - 1) ∧
    (∀ (M : ℕ) (r C_AR A : ℝ) (B : ℕ → ℝ),
      0 ≤ r → r < 1 → 0 ≤ C_AR → 0 ≤ A →
      (∀ j ∈ Finset.range M, B j ≤ C_AR * A * r ^ j) →
      (∑ j ∈ Finset.range M, B j) ≤ C_AR * A / (1 - r)) ∧
    (∀ (k_ord : ℕ) (δ Λ : ℝ), 0 < δ → 0 ≤ Λ →
      (1 + Λ) ^ k_ord * Real.exp (-(Λ * δ / 2)) ≤ Real.exp (δ / 2) * (2 * (k_ord : ℝ) / δ) ^ k_ord) ∧
    (∀ (a da : Fin K → ℝ) (r_star j : Fin K),
      (∀ i, 0 ≤ a i) → a r_star = 1 →
      |(da j * (∑ i : Fin K, a i) - a j * (∑ i : Fin K, da i)) / (∑ i : Fin K, a i) ^ 2| ≤
        |da j| + ∑ i : Fin K, |da i|) :=
  ⟨sublinear_warmup_exponent_window hκ,
   fun _ _ _ _ _ hr_nn hr_lt hC hA hB ↦ dyadic_early_prefix_sum_le hr_nn hr_lt hC hA hB,
   fun k_ord _ _ hδ hΛ ↦ one_add_pow_exp_neg_le k_ord hδ hΛ,
   fun a da r_star j ha hr ↦ softmax_quotient_deriv_le a da r_star j ha hr⟩

/-! ## Archived contextual coverage and width reductions -/
-- Historical quotation of thm:rkhs-contextual from main.tex at pre-localized-short-20261218.
-- The contextual argument is archived as a sketch. This declaration has no current paper target.
--   \begin{theorem}[Volterra envelope, boundary pinning, and localized validity for \textrm{RKHS} contextual bandits]
--   \label{thm:rkhs-contextual}
--   Suppose \Cref{assu:policy,assu:rkhs-context} hold for an \textrm{RKHS} $\calH \subset L_2(P_X)$ of metric-entropy exponent $p \in (0, 1)$ (in particular $H^s(\mathcal{X})$ with $s > d/2$).
--   \begin{enumerate}
--   \item[(i)] On any $L$-step, $M_X$-cell coupled Volterra Gaussian simulator $\mathcal{V}_{L,M_X}$ with nonnegative variance masses $\nu_{j,r} \ge 0$ satisfying $\sum_{r=1}^{M_X} \nu_{j,r} \ge \underline{\sigma}^2 > 0$ ($j \in \{k, 0\}$), $\sigma_{\tau,k}^2 \ge 0$, and terminal shared-covariate contrast $Z_\tau = H_{L,k,1} - H_{L,0,1}$, every contextual drift $\mathbf{D} \in \R^{(K-1)\times m}$ satisfies $\abs{T_k^{\mathcal{V}_{L,M_X}}(\Delta_k)} \le M_{L,M_X}^{\mathcal{V}}(\xi, Z_\tau)$ pointwise on the innovation space.
--   \item[(ii)] Along any sequence $\{\mathbf{D}^{(i)}\}_{i \ge 1}$ in $\R^{(K-1)\times m}$ along which $(\pi_{q,k}^{\mathcal{V}}(z_r), \pi_{q,0}^{\mathcal{V}}(z_r)) \to_p (\pi_{q,k,r}^\infty, \pi_{q,0,r}^\infty) \in [\epsilon, 1]^2$ for all $1 \le q \le L$ and $1 \le r \le M_X$, $T_k^{\mathcal{V}_{L,M_X}}(\Delta_k^{(i)}) \Rightarrow \calN(0, 1)$ and $q_{1-\alpha,L,M_X}^{\mathcal{V}}(\Delta_k^{(i)}, \mathbf{D}_{-k}^{(i)}; \Lambda_{\mathrm{ctx}}) \to z_{1-\alpha/2}$.
--   \item[(iii)] As $n, L_n, M_{X,n} \to \infty$ with feature-box cell diameter $\max_{1 \le r \le M_{X,n}}\operatorname{diam}(\mathcal{C}_{n,r}) \to 0$, for any preliminary confidence region $\calU_{n,\mathrm{ctx}} \subset \R^{(K-1)m-1}$ satisfying $\liminf_{n \to \infty}\inf_{P \in \mathcal{P}_{\mathrm{ctx}}}\Pr_P(\mathbf{D}_{-k}(P) \in \calU_{n,\mathrm{ctx}}) \ge 1 - \alpha_1$ ($\alpha_1 \in [0, \alpha)$) and admissible slack sequence $\{\nu_n\}$, \eqref{eq:rkhs-ci} satisfies
--   \[
--   \liminf_{n \to \infty} \inf_{P \in \mathcal{P}_{\mathrm{ctx}}}
--   \Pr_P\bigl(\Delta_k(P) \in C_{n,k}^{\mathrm{AR},1-\alpha}\bigr) \ge 1 - \alpha.
--   \]
--   Moreover, writing $\mu_Z(P) = \E_P[\Phi_{2:m}(X)]$ and $\mathbf{A}_j(P) = (D_{j,1}(P) - \mu_Z(P)^\top D_{j,2:m}(P),\, D_{j,2:m}(P)^\top)^\top \in \R^m$ ($\mathbf{A}_0(P) \equiv 0$) for the population affine routing coefficients on $(1, z^\top)$, along separated sequences $P_n \in \mathcal{P}_{\mathrm{ctx}}$ with $\alpha_{1,n}, \nu_n \downarrow 0$, $\sup_{u \in \calU_{n,\mathrm{ctx}}}\sqrt{n}\norm{u - \mathbf{D}_{-k}(P_n)}_\infty = O_p(\ell_n)$ ($\ell_n \ge 1$), and $\min_{0 \le r < j < K}\sqrt{n}\norm{\mathbf{A}_r(P_n) - \mathbf{A}_j(P_n)}_2 / \ell_n \to +\infty$, we have $|C_{n,k}^{\mathrm{AR},1-\alpha}| / (2 z_{1-\alpha/2}\sqrt{\widehat{V}_{k,0}^{\mathrm{AR}}}) \to_p 1$.
--   \end{enumerate}
--   \end{theorem}
/-- Nonnegative measure-mass Volterra envelope domination (`Part (i)`, requiring no `p_r > 0`
division), exact cell-mass variance cancellation (`rkhsMassNumerator_variance_eq`), end-to-end
contextual `N(0, 1)` distributional, `2 Φ(z) - 1` coverage, and quantile pinning on arbitrary
ambient probability spaces `(Ω n, μ n)` carrying `G n` with law `stdGaussianFintype (RKHSMassInnovIdx L M_X)`
and **zero** `hlim_stdNormal` premise (`Part (ii)`), and `Part (iii)` Berger–Boos Lévy-slack coverage
+ candidate-dependent width ratio `→_p 1` (conditional on `\ref{lem:volterra-convergence}`). -/
theorem thm_rkhs_contextual_reduction
    {L M_X : ℕ} [NeZero L]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ε σmin : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ : 0 < σmin)
    {νk ν0 : Fin M_X → ℝ} (hνk_nn : ∀ r, 0 ≤ νk r) (hν0_nn : ∀ r, 0 ≤ ν0 r)
    (hνk_tot : σmin ^ 2 ≤ ∑ r : Fin M_X, νk r) (hν0_tot : σmin ^ 2 ≤ ∑ r : Fin M_X, ν0 r)
    {G : (n : ℕ) → Ω n → (RKHSMassInnovIdx L M_X → ℝ)}
    (hG_meas : ∀ n, AEMeasurable (G n) (μ n))
    (hG_law : ∀ n, (μ n).map (G n) = stdGaussianFintype (RKHSMassInnovIdx L M_X))
    {W : (n : ℕ) → Ω n → (Fin L → Fin M_X → ℝ) × (Fin L → Fin M_X → ℝ) × ℝ}
    {W_lim : (Fin L → Fin M_X → ℝ) × (Fin L → Fin M_X → ℝ) × ℝ}
    (hW_meas : ∀ n, AEMeasurable (W n) (μ n))
    (hW_prob : InferenceToolkit.VanishesInProbability μ atTop (fun n ω ↦ W n ω - W_lim))
    (hW_bounds : ∀ n ω, (∀ b r, ε ≤ (W n ω).1 b r ∧ (W n ω).1 b r ≤ 1) ∧
      (∀ b r, ε ≤ (W n ω).2.1 b r ∧ (W n ω).2.1 b r ≤ 1) ∧ 0 ≤ (W n ω).2.2)
    (hW_lim_bounds : (∀ b r, ε ≤ W_lim.1 b r ∧ W_lim.1 b r ≤ 1) ∧
      (∀ b r, ε ≤ W_lim.2.1 b r ∧ W_lim.2.1 b r ≤ 1) ∧ 0 ≤ W_lim.2.2) :
    let T_n : (n : ℕ) → Ω n → ℝ :=
      fun n ω ↦ rkhsMassStudentizedOnStd νk ν0 (W n ω).1 (W n ω).2.1 (W n ω).2.2 (G n ω)
    (∀ n ω, |T_n n ω| ≤ rkhsMassEnvelopeOnStd ε σmin νk ν0 (W n ω).2.2 (G n ω)) ∧
    ((∑ r : Fin M_X,
      ((((L : ℝ))⁻¹ * ∑ b : Fin L, W_lim.1 b r * νk r) / (rkhsExposure W_lim.1 r) ^ 2 +
       (((L : ℝ))⁻¹ * ∑ b : Fin L, W_lim.2.1 b r * ν0 r) / (rkhsExposure W_lim.2.1 r) ^ 2)) +
      W_lim.2.2 = rkhsMassContrastVar νk ν0 W_lim.1 W_lim.2.1 W_lim.2.2) ∧
    TendstoInDistribution T_n atTop id μ (gaussianReal 0 1) ∧
    (∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n ↦ (μ n).real {ω | |T_n n ω| ≤ z})
        atTop (𝓝 (2 * InferenceToolkit.Φ z - 1))) ∧
    (∀ (α z : ℝ), 0 < α → α < 1 → 0 < z → 2 * InferenceToolkit.Φ z - 1 = 1 - α →
      Tendsto (fun n ↦ absQuantile (μ n) (T_n n) (1 - α)) atTop (𝓝 z)) ∧
    (∀ {Ω_d U : Type*} [MeasurableSpace Ω_d] (μ_d : Measure Ω_d) [IsProbabilityMeasure μ_d]
       (T_obs c_st q_h : Ω_d → ℝ) (U_s : Ω_d → Set U) (u_tr : U)
       (Fh : Ω_d → ℝ → ℝ) (F_inf : ℝ → ℝ) (α α₁ η ν_sl δ_box δ_plug : ℝ),
      0 < η → 3 * η ≤ ν_sl → 0 < 1 - α + α₁ + η → 1 - α + α₁ + η < 1 →
      Monotone F_inf → (∀ a, ContinuousWithinAt F_inf (Set.Ici a) a) →
      F_inf (-1) ≤ 0 → Tendsto F_inf atTop (𝓝 1) → (∀ ω, Monotone (Fh ω)) →
      (∀ ω, 1 - α + α₁ + ν_sl ≤ Fh ω (q_h ω)) →
      (∀ t, F_inf (t - η) - η ≤ μ_d.real {ω | |T_obs ω| ≤ t}) →
      μ_d.real {ω | ¬ (∀ t, Fh ω t ≤ F_inf (t + η) + η)} ≤ δ_plug →
      μ_d.real {ω | u_tr ∉ U_s ω} ≤ α₁ + δ_box →
      (∀ ω, u_tr ∈ U_s ω → q_h ω + ν_sl ≤ c_st ω) →
      1 - α - δ_box - δ_plug ≤ μ_d.real {ω | |T_obs ω| ≤ c_st ω}) ∧
    (∀ {Ω_s : ℕ → Type*} [∀ n, MeasurableSpace (Ω_s n)]
       (μ_s : (n : ℕ) → Measure (Ω_s n)) [∀ n, IsProbabilityMeasure (μ_s n)]
       (est Δ₀ SEhat : (n : ℕ) → Ω_s n → ℝ) (c_curve : (n : ℕ) → Ω_s n → ℝ → ℝ) (z : ℝ),
      0 < z → (∀ n ω, 0 < SEhat n ω) →
      (∀ δ > (0 : ℝ), ∃ B ≥ z, ∀ᶠ n in atTop,
        (μ_s n).real {ω | ¬ (|est n ω - Δ₀ n ω| / SEhat n ω ≤ B ∧
          ∀ Δ, c_curve n ω Δ ≤ B)} ≤ δ) →
      (∀ (M_w ε_pin : ℝ), 0 < M_w → 0 < ε_pin →
        Tendsto (fun n ↦ (μ_s n).real
          {ω | ¬ (∀ Δ, |Δ - Δ₀ n ω| ≤ M_w * SEhat n ω → |c_curve n ω Δ - z| ≤ ε_pin)})
          atTop (𝓝 0)) →
      InferenceToolkit.VanishesInProbability μ_s atTop
        (fun n ω ↦
          (sSup {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ} -
           sInf {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ}) /
          (2 * z * SEhat n ω) - 1)) := by
  obtain ⟨hdist, hcov, hquant⟩ := rkhsMassBoundaryPinning_stdGaussian
    hε hε1 hσ hνk_nn hν0_nn hνk_tot hν0_tot hG_meas hG_law hW_meas hW_prob hW_bounds hW_lim_bounds
  refine ⟨fun n ω ↦ ?_, ?_, hdist, hcov, hquant,
    fun μ_d _ T_obs c_st q_h U_s u_tr Fh F_inf _ _ _ _ _ _
      hη hν hlo hhi hFm hFrc hFn hFt hFhm hqd hlt hlp hbx hsp ↦
      localized_ci_coverage_levy μ_d T_obs c_st U_s u_tr q_h Fh F_inf
        hη hν hlo hhi hFm hFrc hFn hFt hFhm hqd hlt hlp hbx hsp,
    fun μ_s _ est Δ₀ SEhat c_curve z hz hSE htight hpin ↦
      inverted_ci_diameter_ratio_tendsto μ_s est Δ₀ SEhat c_curve hz hSE htight hpin⟩
  · obtain ⟨hk, h0, hvt⟩ := hW_bounds n ω
    exact abs_rkhsMassStudentized_le_envelope hε hσ hνk_nn hν0_nn hνk_tot hν0_tot
      (fun b r ↦ (hk b r).1) (fun b r ↦ (hk b r).2)
      (fun b r ↦ (h0 b r).1) (fun b r ↦ (h0 b r).2) hvt _ _ _
  · obtain ⟨hk_lim, h0_lim, _⟩ := hW_lim_bounds
    exact rkhsMassNumerator_variance_eq W_lim.2.2
      (fun r ↦ lt_of_lt_of_le hε (rkhsExposure_ge fun b ↦ (hk_lim b r).1))
      (fun r ↦ lt_of_lt_of_le hε (rkhsExposure_ge fun b ↦ (h0_lim b r).1))

-- Historical quotation of cor:rkhs-stopped from main.tex at pre-localized-short-20261218.
-- The contextual argument is archived as a sketch. This declaration has no current paper target.
--   \begin{corollary}[Localized validity for \textrm{RKHS} contextual bandits under adaptive optional stopping]
--   \label{cor:rkhs-stopped}
--   Suppose \Cref{assu:policy,assu:rkhs-context} hold with $0 < s_0 < s_{\min} < 1$, Lipschitz stopping boundaries $c_j : [s_{\min}, 1] \to (0, \infty)$ ($1 \le j < K$), and a stopped confidence region $\calU_{\tau_n,\mathrm{ctx}} \subset \R^{(K-1)m-1}$ satisfying $\liminf_{n \to \infty}\inf_{P \in \mathcal{P}_{\mathrm{ctx}}}\Pr_P(\mathbf{D}_{-k}(P) \in \calU_{\tau_n,\mathrm{ctx}}) \ge 1 - \alpha_1$ ($\alpha_1 \in [0, \alpha)$).
--   \begin{enumerate}
--   \item[(i)] On any $L$-step, $M_X$-cell Volterra simulator with $\nu_{j,r} \ge 0$, $\sum_{r=1}^{M_X}\nu_{j,r} \ge \underline{\sigma}^2 > 0$ ($j \in \{k, 0\}$), and $\sigma_{\tau,k}^2 \ge 0$, every prefix stopping mask $w \in [0, 1]^L$ ($w_q = \ind{q < q^*} + \rho\ind{q = q^*}$, $\rho \in (0, 1]$) with $s_w = L^{-1}\sum_{q=1}^L w_q \ge s_{\min}$, linearly interpolated $H_{w,j,1} = (1 - \rho)H_{q^*-1,j,1} + \rho H_{q^*,j,1}$ ($H_0 \equiv 0$), and every contextual drift $\mathbf{D} \in \R^{(K-1)\times m}$ satisfy $\abs{T_{w,k}^{\mathcal{V}_{L,M_X}}(\Delta_k)} \le M_{s_{\min},L,M_X}^{\mathcal{V}}(\xi, H_{\max})$ pointwise on the innovation space, where $H_{\max} = \max_{1 \le q \le L}\abs{H_{q,k,1} - H_{q,0,1}}$.
--   \item[(ii)] As $n, L_n, M_{X,n} \to \infty$ with $\max_{1 \le r \le M_{X,n}}\operatorname{diam}(\mathcal{C}_{n,r}) \to 0$ and admissible slack sequence $\{\nu_n\}$, \eqref{eq:rkhs-stopped-ci} satisfies
--   \[
--   \liminf_{n \to \infty} \inf_{P \in \mathcal{P}_{\mathrm{ctx}}}
--   \Pr_P\bigl(\Delta_k(P) \in C_{\tau_n,k}^{\mathrm{AR},1-\alpha}\bigr) \ge 1 - \alpha,
--   \]
--   and recovers $|C_{\tau_n,k}^{\mathrm{AR},1-\alpha}| / (2 z_{1-\alpha/2}\sqrt{\widehat{V}_{\tau_n,k,0}^{\mathrm{AR}}}) \to_p 1$ as $\alpha_{1,n}, \nu_n \downarrow 0$ along separated sequences satisfying the affine separation condition of \Cref{thm:rkhs-contextual}(iii) at $\calU_{\tau_n,\mathrm{ctx}}$ together with marginal stopping separation $\sqrt{n}\abs{\max_{1 \le r < K}\Delta_r(P_n)} / \ell_n \to +\infty$.
--   \end{enumerate}
--   \end{corollary}
/-- Stopped contextual Volterra envelope domination (`Part (i)`, including convex sub-step
interpolation `|(1 - ρ) a + ρ b| ≤ H_max`), exact prefix covariate-plus-cell variance cancellation
(`rkhsStoppedNumerator_variance_eq`), right-continuous Lévy-slack localized Berger–Boos coverage
without atomlessness (`Part (ii)` reduction conditional on `\ref{lem:volterra-convergence}`),
and candidate-dependent width sandwich + diameter ratio `→_p 1`. -/
theorem cor_rkhs_stopped_reduction
    {L M_X : ℕ} [NeZero L]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s_min ε σmin : ℝ} (hs_pos : 0 < s_min) (hε : 0 < ε) (hσ : 0 < σmin)
    {νk ν0 : Fin M_X → ℝ} (hνk_nn : ∀ r, 0 ≤ νk r) (hν0_nn : ∀ r, 0 ≤ ν0 r)
    (hνk_tot : σmin ^ 2 ≤ ∑ r : Fin M_X, νk r) (hν0_tot : σmin ^ 2 ≤ ∑ r : Fin M_X, ν0 r) :
    (∀ (w : Fin L → ℝ) (πk π0 : Fin L → Fin M_X → ℝ) (varTau : ℝ)
       (ξk ξ0 : Fin L → Fin M_X → ℝ) (H_prev H_curr ρ H_max : ℝ),
      (∀ b, 0 ≤ w b) → (∀ b, w b ≤ 1) → s_min ≤ rkhsStopTime w →
      (∀ b r, ε ≤ πk b r) → (∀ b r, πk b r ≤ 1) →
      (∀ b r, ε ≤ π0 b r) → (∀ b r, π0 b r ≤ 1) →
      0 ≤ varTau → 0 ≤ ρ → ρ ≤ 1 → |H_prev| ≤ H_max → |H_curr| ≤ H_max →
      |rkhsStoppedStudentized νk ν0 w πk π0 varTau ξk ξ0 ((1 - ρ) * H_prev + ρ * H_curr)| ≤
        rkhsStoppedEnvelope s_min ε σmin νk ν0 ξk ξ0 H_max) ∧
    (∀ (w : Fin L → ℝ) (πk π0 : Fin L → Fin M_X → ℝ) (varTau : ℝ),
      (∀ b, 0 ≤ w b) → s_min ≤ rkhsStopTime w →
      (∀ b r, ε ≤ πk b r) → (∀ b r, ε ≤ π0 b r) →
      (rkhsStopTime w * varTau) / (rkhsStopTime w) ^ 2 +
        (∑ r : Fin M_X,
          ((((L : ℝ))⁻¹ * ∑ b : Fin L, w b * πk b r * νk r) / (rkhsStoppedExposure w πk r) ^ 2 +
           (((L : ℝ))⁻¹ * ∑ b : Fin L, w b * π0 b r * ν0 r) / (rkhsStoppedExposure w π0 r) ^ 2)) =
        rkhsStoppedContrastVar νk ν0 w πk π0 varTau) ∧
    (∀ {U : Type*} (T_obs c_st q_h : Ω → ℝ) (U_s : Ω → Set U) (u_tr : U)
       (Fh : Ω → ℝ → ℝ) (F_inf : ℝ → ℝ) (α α₁ η ν_sl δ_box δ_plug : ℝ),
      0 < η → 3 * η ≤ ν_sl → 0 < 1 - α + α₁ + η → 1 - α + α₁ + η < 1 →
      Monotone F_inf → (∀ a, ContinuousWithinAt F_inf (Set.Ici a) a) →
      F_inf (-1) ≤ 0 → Tendsto F_inf atTop (𝓝 1) → (∀ ω, Monotone (Fh ω)) →
      (∀ ω, 1 - α + α₁ + ν_sl ≤ Fh ω (q_h ω)) →
      (∀ t, F_inf (t - η) - η ≤ μ.real {ω | |T_obs ω| ≤ t}) →
      μ.real {ω | ¬ (∀ t, Fh ω t ≤ F_inf (t + η) + η)} ≤ δ_plug →
      μ.real {ω | u_tr ∉ U_s ω} ≤ α₁ + δ_box →
      (∀ ω, u_tr ∈ U_s ω → q_h ω + ν_sl ≤ c_st ω) →
      1 - α - δ_box - δ_plug ≤ μ.real {ω | |T_obs ω| ≤ c_st ω}) ∧
    (∀ (est Δ₀ se z ε_w B : ℝ) (c : ℝ → ℝ),
      0 < se → 0 < z → 0 ≤ ε_w → ε_w ≤ z → z ≤ B → |est - Δ₀| / se ≤ B → (∀ Δ, c Δ ≤ B) →
      (∀ Δ, |Δ - Δ₀| ≤ (2 * B + z) * se → |c Δ - z| ≤ ε_w) →
      est - (z - ε_w) * se ≤ est + (z - ε_w) * se ∧
      Set.Icc (est - (z - ε_w) * se) (est + (z - ε_w) * se) ⊆ {Δ : ℝ | |est - Δ| / se ≤ c Δ} ∧
      {Δ : ℝ | |est - Δ| / se ≤ c Δ} ⊆ Set.Icc (est - (z + ε_w) * se) (est + (z + ε_w) * se)) ∧
    (∀ {Ω_s : ℕ → Type*} [∀ n, MeasurableSpace (Ω_s n)]
       (μ_s : (n : ℕ) → Measure (Ω_s n)) [∀ n, IsProbabilityMeasure (μ_s n)]
       (est Δ₀ SEhat : (n : ℕ) → Ω_s n → ℝ) (c_curve : (n : ℕ) → Ω_s n → ℝ → ℝ) (z : ℝ),
      0 < z → (∀ n ω, 0 < SEhat n ω) →
      (∀ δ > (0 : ℝ), ∃ B ≥ z, ∀ᶠ n in atTop,
        (μ_s n).real {ω | ¬ (|est n ω - Δ₀ n ω| / SEhat n ω ≤ B ∧
          ∀ Δ, c_curve n ω Δ ≤ B)} ≤ δ) →
      (∀ (M_w ε_pin : ℝ), 0 < M_w → 0 < ε_pin →
        Tendsto (fun n ↦ (μ_s n).real
          {ω | ¬ (∀ Δ, |Δ - Δ₀ n ω| ≤ M_w * SEhat n ω → |c_curve n ω Δ - z| ≤ ε_pin)})
          atTop (𝓝 0)) →
      InferenceToolkit.VanishesInProbability μ_s atTop
        (fun n ω ↦
          (sSup {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ} -
           sInf {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ}) /
          (2 * z * SEhat n ω) - 1)) := by
  refine ⟨fun w πk π0 varTau ξk ξ0 H_prev H_curr ρ H_max hw_lo hw_hi hs_lo hk_lo hk_hi h0_lo h0_hi
        hvt hρ0 hρ1 hHp hHc ↦
      abs_rkhsStoppedStudentized_le_envelope hs_pos hε hσ hνk_nn hν0_nn hνk_tot hν0_tot
        hw_lo hw_hi hs_lo hk_lo hk_hi h0_lo h0_hi hvt ξk ξ0
        (abs_convex_interp_le_max hρ0 hρ1 hHp hHc),
    fun w πk π0 varTau hw_lo hs_lo hk_lo h0_lo ↦
      rkhsStoppedNumerator_variance_eq varTau (lt_of_lt_of_le hs_pos hs_lo)
        (fun r ↦ lt_of_lt_of_le (mul_pos hs_pos hε)
          (rkhsStoppedExposure_ge hε hw_lo hs_lo fun b ↦ hk_lo b r))
        (fun r ↦ lt_of_lt_of_le (mul_pos hs_pos hε)
          (rkhsStoppedExposure_ge hε hw_lo hs_lo fun b ↦ h0_lo b r)),
    fun T_obs c_st q_h U_s u_tr Fh F_inf _ _ _ _ _ _
      hη hν hlo hhi hFm hFrc hFn hFt hFhm hqd hlt hlp hbx hsp ↦
      localized_ci_coverage_levy μ T_obs c_st U_s u_tr q_h Fh F_inf
        hη hν hlo hhi hFm hFrc hFn hFt hFhm hqd hlt hlp hbx hsp,
    fun _ _ _ _ _ _ _ hse hz hε_nn hε_le hzB hpiv hglob hloc ↦
      inverted_ci_diameter_sandwich hse hz hε_nn hε_le hzB hpiv hglob hloc,
    fun μ_s _ est Δ₀ SEhat c_curve z hz hSE htight hpin ↦
      inverted_ci_diameter_ratio_tendsto μ_s est Δ₀ SEhat c_curve hz hSE htight hpin⟩

-- Historical quotation of thm:rkhs-sublinear-warmup from main.tex at pre-localized-short-20261218.
-- The contextual argument is archived as a sketch. This declaration has no current paper target.
--   \begin{theorem}[Sublinear initialization for \textrm{RKHS} contextual bandits]
--   \label{thm:rkhs-sublinear-warmup}
--   Suppose \Cref{assu:policy,assu:rkhs-context} hold for $p \in (0, 1)$, replace the fixed warm-up $s_0 n$ by any integer initialization $m_n \in \Z_{\ge 1}$ with $m_n \to \infty$ and $m_n / n \to 0$ on which $\pi_t(\cdot \mid x) = (1/K, \dots, 1/K)$ for $t \le m_n$, route for $t > m_n$ under either per-unit online updating $\varsigma_n(s) = s$ or a vanishing-mesh epoch schedule ($\max_{1 \le e \le E_n}(u_{n,e+1} - u_{n,e}) \to 0$ with $u_{n,1} = m_n / n$), and clip empirical probe second moments for $r \ge m_n$ at $\tilde{g}_{r,\ell} = \max\{\hat{g}_{r,\ell}, \underline{g}/2\}$ ($2 \le \ell \le m$).
--   \begin{enumerate}
--   \item[(i)] The global count-and-Gram event $\mathcal{E}_{\ge m_n} = \{\forall r \ge m_n,\, \min_{0 \le j < K} N_{r,j} \ge \epsilon r / 2 \text{ and } \min_{2 \le \ell \le m}\hat{g}_{r,\ell} \ge \underline{g}/2\}$ satisfies $\inf_{P \in \mathcal{P}_{\mathrm{ctx}}}\Pr_P(\mathcal{E}_{\ge m_n}) \ge 1 - C_1 e^{-c_0 m_n} \to 1$, and for every $a \in (0, 1/2)$,
--   \[
--   \sup_{P \in \mathcal{P}_{\mathrm{ctx}}}
--   \E_P\!\left[\ind{\mathcal{E}_{\ge m_n}}\max_{m_n \le r \le a n}\sqrt{n}\,b(r/n)\norm{\hat{\mathbf{D}}_r^{\mathrm{AR}} - \mathbf{D}(P)}_\infty\right]
--   \le C_* a^{\kappa - 1/2}.
--   \]
--   \item[(ii)] As $n, L_n, M_{X,n} \to \infty$ with $m_n \to \infty$, $m_n / n \to 0$, and $\max_{1 \le r \le M_{X,n}}\operatorname{diam}(\mathcal{C}_{n,r}) \to 0$, for any preliminary confidence region $\calU_{\tau_n,\mathrm{ctx}} \subset \R^{(K-1)m-1}$ satisfying $\liminf_{n \to \infty}\inf_{P \in \mathcal{P}_{\mathrm{ctx}}}\Pr_P(\mathbf{D}_{-k}(P) \in \calU_{\tau_n,\mathrm{ctx}}) \ge 1 - \alpha_1$ ($\alpha_1 \in [0, \alpha)$) and admissible slack sequence $\{\nu_n\}$, \eqref{eq:rkhs-stopped-ci} achieves
--   \[
--   \liminf_{n \to \infty} \inf_{P \in \mathcal{P}_{\mathrm{ctx}}}
--   \Pr_P\bigl(\Delta_k(P) \in C_{\tau_n,k}^{\mathrm{AR},1-\alpha}\bigr) \ge 1 - \alpha
--   \]
--   and recovers $|C_{\tau_n,k}^{\mathrm{AR},1-\alpha}| / (2 z_{1-\alpha/2}\sqrt{\widehat{V}_{\tau_n,k,0}^{\mathrm{AR}}}) \to_p 1$ under the separation conditions of \Cref{thm:rkhs-contextual}(iii) and \Cref{cor:rkhs-stopped}(ii), both at fixed horizon ($\tau_n \equiv n$) and under every-unit optional stopping on $[s_{\min}, 1]$ for any fixed $s_{\min} \in (0, 1)$ with adaptive allocation throughout $t > m_n$.
--   \end{enumerate}
--   \end{theorem}
/-- Machine-checked algebraic and reduction components of `\ref{thm:rkhs-sublinear-warmup}`:
cites `lem_softmax_dyadic_bounds hκ` directly (without duplicating its proof), paired with
right-continuous Lévy-slack localized coverage (`localized_ci_coverage_levy`) and
candidate-dependent inverted confidence-set width recovery (`inverted_ci_diameter_ratio_tendsto`);
dyadic stochastic Dudley chaining (`\ref{lem:ar-prefix-linearization}`) and Volterra weak
convergence on `(0, 1]` (`\ref{lem:cell-partition}`, `\ref{lem:volterra-wellposed}`,
`\ref{lem:volterra-convergence}`) are proved analytically in Appendix A.3. -/
theorem thm_rkhs_sublinear_warmup_reduction
    (K : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {κ : ℝ} (hκ : 1 / 2 < κ) :
    ((0 < rkhsOriginBeta κ ∧
      rkhsOriginBeta κ < 1 / 2 ∧
      0 < 1 - 2 * rkhsOriginBeta κ ∧
      0 < κ + rkhsOriginBeta κ - 1 ∧
      0 < 2 * κ - 1) ∧
    (∀ (M : ℕ) (r C_AR A : ℝ) (B : ℕ → ℝ),
      0 ≤ r → r < 1 → 0 ≤ C_AR → 0 ≤ A →
      (∀ j ∈ Finset.range M, B j ≤ C_AR * A * r ^ j) →
      (∑ j ∈ Finset.range M, B j) ≤ C_AR * A / (1 - r)) ∧
    (∀ (k_ord : ℕ) (δ Λ : ℝ), 0 < δ → 0 ≤ Λ →
      (1 + Λ) ^ k_ord * Real.exp (-(Λ * δ / 2)) ≤ Real.exp (δ / 2) * (2 * (k_ord : ℝ) / δ) ^ k_ord) ∧
    (∀ (a da : Fin K → ℝ) (r_star j : Fin K),
      (∀ i, 0 ≤ a i) → a r_star = 1 →
      |(da j * (∑ i : Fin K, a i) - a j * (∑ i : Fin K, da i)) / (∑ i : Fin K, a i) ^ 2| ≤
        |da j| + ∑ i : Fin K, |da i|)) ∧
    (∀ {U : Type*} (T_obs c_st q_h : Ω → ℝ) (U_s : Ω → Set U) (u_tr : U)
       (Fh : Ω → ℝ → ℝ) (F_inf : ℝ → ℝ) (α α₁ η ν_sl δ_box δ_plug : ℝ),
      0 < η → 3 * η ≤ ν_sl → 0 < 1 - α + α₁ + η → 1 - α + α₁ + η < 1 →
      Monotone F_inf → (∀ a, ContinuousWithinAt F_inf (Set.Ici a) a) →
      F_inf (-1) ≤ 0 → Tendsto F_inf atTop (𝓝 1) → (∀ ω, Monotone (Fh ω)) →
      (∀ ω, 1 - α + α₁ + ν_sl ≤ Fh ω (q_h ω)) →
      (∀ t, F_inf (t - η) - η ≤ μ.real {ω | |T_obs ω| ≤ t}) →
      μ.real {ω | ¬ (∀ t, Fh ω t ≤ F_inf (t + η) + η)} ≤ δ_plug →
      μ.real {ω | u_tr ∉ U_s ω} ≤ α₁ + δ_box →
      (∀ ω, u_tr ∈ U_s ω → q_h ω + ν_sl ≤ c_st ω) →
      1 - α - δ_box - δ_plug ≤ μ.real {ω | |T_obs ω| ≤ c_st ω}) ∧
    (∀ {Ω_s : ℕ → Type*} [∀ n, MeasurableSpace (Ω_s n)]
       (μ_s : (n : ℕ) → Measure (Ω_s n)) [∀ n, IsProbabilityMeasure (μ_s n)]
       (est Δ₀ SEhat : (n : ℕ) → Ω_s n → ℝ) (c_curve : (n : ℕ) → Ω_s n → ℝ → ℝ) (z : ℝ),
      0 < z → (∀ n ω, 0 < SEhat n ω) →
      (∀ δ > (0 : ℝ), ∃ B ≥ z, ∀ᶠ n in atTop,
        (μ_s n).real {ω | ¬ (|est n ω - Δ₀ n ω| / SEhat n ω ≤ B ∧
          ∀ Δ, c_curve n ω Δ ≤ B)} ≤ δ) →
      (∀ (M_w ε_pin : ℝ), 0 < M_w → 0 < ε_pin →
        Tendsto (fun n ↦ (μ_s n).real
          {ω | ¬ (∀ Δ, |Δ - Δ₀ n ω| ≤ M_w * SEhat n ω → |c_curve n ω Δ - z| ≤ ε_pin)})
          atTop (𝓝 0)) →
      InferenceToolkit.VanishesInProbability μ_s atTop
        (fun n ω ↦
          (sSup {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ} -
           sInf {Δ : ℝ | |est n ω - Δ| / SEhat n ω ≤ c_curve n ω Δ}) /
          (2 * z * SEhat n ω) - 1)) :=
  ⟨lem_softmax_dyadic_bounds hκ,
   fun T_obs c_st q_h U_s u_tr Fh F_inf _ _ _ _ _ _
     hη hν hlo hhi hFm hFrc hFn hFt hFhm hqd hlt hlp hbx hsp ↦
     localized_ci_coverage_levy μ T_obs c_st U_s u_tr q_h Fh F_inf
       hη hν hlo hhi hFm hFrc hFn hFt hFhm hqd hlt hlp hbx hsp,
   fun μ_s _ est Δ₀ SEhat c_curve _z hz hSE htight hpin ↦
     inverted_ci_diameter_ratio_tendsto μ_s est Δ₀ SEhat c_curve hz hSE htight hpin⟩

-- ---- \ref{lem:batch-lin-dr-equivariance} ----
-- > \begin{lemma}[Cohort intercept invariance, shift equivariance, and three-way decomposition]
-- > \label{lem:batch-lin-dr-equivariance}
-- > Let $(A_{b,1}, \dots, A_{b,m}) \in \{0, \dots, K-1\}^m$ satisfy $\sum_{i=1}^m \ind{A_{b,i} = k} = m\pi_{b,k}$, and define the uncentered cohort sum $U_{b,k} = \sum_{i=1}^m \ind{A_{b,i} = k}Y_{b,i} - \sum_{i=1}^m (\ind{A_{b,i} = k} - \pi_{b,k})\hat{\mu}_{b-1,k}(X_{b,i})$.
-- > \begin{enumerate}
-- > \item[(i)] Replacing $\hat{\mu}_{b-1,k}(X_{b,i})$ by $\hat{\mu}_{b-1,k}(X_{b,i}) + c_k$ for any $c \in \R^K$ leaves $U_{b,k}$ unchanged.
-- > \item[(ii)] Shifting $Y_{b,i}(j) \mapsto Y_{b,i}(j) + \delta_j$ for $\delta \in \R^K$ replaces $U_{b,k}$ by $U_{b,k} + m\pi_{b,k}\delta_k$.
-- > \item[(iii)] Relative to $\mu_k(x) = \E_P[Y(k) \mid X = x]$, $U_{b,k} - m\pi_{b,k}\theta_k = \varepsilon_{b,k} + \pi_{b,k}\zeta_{b,k} - r_{b,k}$, where $\varepsilon_{b,k} = \sum_{i=1}^m \ind{A_{b,i}=k}\{Y_{b,i}(k) - \mu_k(X_{b,i})\}$, $\zeta_{b,k} = \sum_{i=1}^m \{\mu_k(X_{b,i}) - \theta_k\}$, and $r_{b,k} = \sum_{i=1}^m (\ind{A_{b,i}=k} - \pi_{b,k})\{\hat{\mu}_{b-1,k}(X_{b,i}) - \mu_k(X_{b,i})\}$.
-- > \end{enumerate}
-- > \end{lemma}
/-- Supporting Appendix A.4 cohort identities under exact stratified shares `HasExactShare A π k`. -/
theorem lem_batch_lin_dr_equivariance {m K : ℕ} (A : Fin m → Fin K) (π : Fin K → ℝ)
    (Y μhat μ : Fin m → Fin K → ℝ) (θ c δ : Fin K → ℝ) (k : Fin K)
    (hshare : HasExactShare A π k) :
    batchLinDR A π Y (fun i j ↦ μhat i j + c j) k = batchLinDR A π Y μhat k ∧
    batchLinDR A π (fun i j ↦ Y i j + δ j) μhat k =
      batchLinDR A π Y μhat k + (m : ℝ) * π k * δ k ∧
    batchLinDR A π Y μhat k - (m : ℝ) * π k * θ k =
      epsTerm A Y μ k + π k * zetaTerm μ θ k - remTerm A π μhat μ k :=
  ⟨batchLinDR_add_const_mu A π Y μhat c k hshare,
   batchLinDR_shift_outcomes A π Y μhat δ k hshare,
   batchLinDR_decomposition A π Y μhat μ θ k hshare⟩

-- ---- \ref{lem:batch-lin-dr-moments} Permutation averages given the sample variance identity and off-diagonal orthogonality ----
-- > \begin{lemma}[Exact conditional moments under uniform cohort permutation]
-- > \label{lem:batch-lin-dr-moments}
-- > Under uniform permutation assignment of $(A_{b,1}, \dots, A_{b,m})$ with exact counts $m\pi_{b,k}$ ($m \ge 2$) independent of $\{(X_{b,i}, Y_{b,i}(0:K-1))\}_{i=1}^m \stackrel{\mathrm{iid}}{\sim} P$ given $\calF_{b-1}$:
-- > \begin{enumerate}
-- > \item[(i)] $\E_P[r_{b,k} \mid \calF_{b-1}, X_{b,1:m}] = 0$ and, with $D_{b,i,k} = \hat{\mu}_{b-1,k}(X_{b,i}) - \mu_k(X_{b,i})$ and $\bar{D}_{b,k} = m^{-1}\sum_{i=1}^m D_{b,i,k}$,
-- > \[
-- > \begin{aligned}
-- > &\E_P[r_{b,k}^2 \mid \calF_{b-1}, X_{b,1:m}]
-- > = \frac{m\pi_{b,k}(1-\pi_{b,k})}{m-1}\sum_{i=1}^m (D_{b,i,k} - \bar{D}_{b,k})^2 \\
-- > &\qand
-- > \E_P[r_{b,k}^2 \mid \calF_{b-1}] \le \frac{m}{4}\norm{\hat{\mu}_{b-1,k} - \mu_k}_{L_2(P_X)}^2.
-- > \end{aligned}
-- > \]
-- > \item[(ii)] For $j \ne k$, $\Cov_P(\varepsilon_{b,j}, \varepsilon_{b,k} \mid \calF_{b-1}, X_{b,1:m}) = 0$.
-- > \end{enumerate}
-- > \end{lemma}
/-- Supporting Appendix A.4 uniform-permutation SRSWOR moments and cross-arm orthogonality. -/
theorem lem_batch_lin_dr_moments {m K : ℕ} (hm : 2 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a₀ : Fin m → Fin K) (π : Fin K → ℝ)
    (Y μhat μ : Ω → Fin m → Fin K → ℝ) {j k : Fin K} (hjk : j ≠ k)
    (h₀ : HasExactShare a₀ π k)
    {varD L2sq : ℝ} (hvar_nonneg : 0 ≤ varD) (hvar_le : varD ≤ L2sq)
    (hiid_sample_var :
      (∫ ω, (∑ i : Fin m,
        ((μhat ω i k - μ ω i k) - batchMean (fun r ↦ μhat ω r k - μ ω r k)) ^ 2) ∂P) =
        ((m : ℝ) - 1) * varD)
    (hIntCov : ∀ (σ : Equiv.Perm (Fin m)) (i₁ i₂ : Fin m), Integrable (fun ω ↦
      (armInd (a₀ (σ i₁)) j * (Y ω i₁ j - μ ω i₁ j)) *
        (armInd (a₀ (σ i₂)) k * (Y ω i₂ k - μ ω i₂ k))) P)
    (hindep : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
      (∫ ω, (Y ω i₁ j - μ ω i₁ j) * (Y ω i₂ k - μ ω i₂ k) ∂P) = 0) :
    (∀ ω, permAvg m (fun σ ↦ remTerm (fun i ↦ a₀ (σ i)) π (μhat ω) (μ ω) k) = 0) ∧
    ((∫ ω, permAvg m (fun σ ↦ (remTerm (fun i ↦ a₀ (σ i)) π (μhat ω) (μ ω) k) ^ 2) ∂P) =
        (m : ℝ) * π k * (1 - π k) * varD ∧
      (∫ ω, permAvg m (fun σ ↦ (remTerm (fun i ↦ a₀ (σ i)) π (μhat ω) (μ ω) k) ^ 2) ∂P) ≤
        (m : ℝ) / 4 * L2sq) ∧
    (∀ σ : Equiv.Perm (Fin m),
      (∫ ω, epsTerm (fun i ↦ a₀ (σ i)) (Y ω) (μ ω) j *
        epsTerm (fun i ↦ a₀ (σ i)) (Y ω) (μ ω) k ∂P) = 0) :=
  ⟨fun ω ↦ permAvg_remTerm_eq_zero a₀ π (μhat ω) (μ ω) k h₀,
   expected_permAvg_remTerm_sq_le hm P a₀ π μhat μ k h₀ hvar_nonneg hvar_le hiid_sample_var,
   fun σ ↦ integral_epsTerm_mul_eq_zero_of_ne P (fun i ↦ a₀ (σ i)) Y μ hjk (hIntCov σ) hindep⟩

-- ---- \ref{lem:hybrid-lindeberg-batch} ----
-- > \begin{lemma}[Sequential $L$-step hybrid replacement bound]
-- > \label{lem:hybrid-lindeberg-batch}
-- > Let $P_{1:L}$ and $G_{1:L}$ be sequential transition expectation operators on histories in $(\R^K)^L$ such that each $P_\ell$ satisfies $\abs{P_\ell(h)(f_1) - P_\ell(h)(f_2)} \le \sup_y \abs{f_1(y) - f_2(y)}$. For any bounded function $\varphi : (\R^K)^L \to \R$, set $V_{\ell+1}(h, y) = \E_G[\varphi(U_{1:L}) \mid U_{1:\ell-1} = h, U_\ell = y]$. If $\abs{P_\ell(h)(V_{\ell+1}(h, \cdot)) - G_\ell(h)(V_{\ell+1}(h, \cdot))} \le \varepsilon_\ell$ for all histories $h$ of length $\ell - 1$ and every $1 \le \ell \le L$, then
-- > \[
-- > \bigl|\E_P[\varphi(U_{1:L})] - \E_G[\varphi(U_{1:L})]\bigr| \le \sum_{\ell=1}^L \varepsilon_\ell.
-- > \]
-- > \end{lemma}
/-- Sequential `L`-step Markov continuation-value telescoping bound. -/
theorem lem_hybrid_lindeberg_batch {X : Type*}
    (P G : ℕ → List X → (X → ℝ) → ℝ)
    (hcontr : ∀ b h (f₁ f₂ : X → ℝ) (M : ℝ),
      (∀ y, |f₁ y - f₂ y| ≤ M) → |P b h f₁ - P b h f₂| ≤ M)
    (L : ℕ) (ε : ℕ → ℝ) (φ : List X → ℝ)
    (hstep : ∀ b < L, ∀ h : List X, h.length = b →
      |P b h (fun y ↦ seqExpect G (L - 1 - b) (h ++ [y]) φ) -
       G b h (fun y ↦ seqExpect G (L - 1 - b) (h ++ [y]) φ)| ≤ ε b) :
    |seqExpect P L [] φ - seqExpect G L [] φ| ≤ ∑ b ∈ Finset.range L, ε b :=
  hybrid_lindeberg_telescoping P G hcontr L ε φ hstep

end BanditInference

end

import Decoupling.PoincareDischarge
import Inference.Premises
import Inference.GaussianConcentration
import Inference.LocalizedScore
import Inference.PanelCalibration
import Inference.FoldLimit
import Inference.MinNorm
import Inference.PanelBlocks
import Inference.BlockCalibration
import Inference.OracleTests
import Inference.QPCoupling
import Inference.CFT

/-!
# Appendix G (`sec:inference-procedures`): headline theorems

The five inference procedures are indexed by their manuscript labels below.
The QP comparison uses the scalar Stein bound and one-dimensional quantile
transport. The independent-marginal prediction interval also uses Gaussian KL
and Pinsker. Joint simulation retains the score–outcome covariance.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace Topology

namespace Decoupling.Inference

-- ---- \ref{lem:oracle-pvalue-transfer} ----
-- > \begin{lemma}[Transfer of empirical $p$-values]\label{lem:oracle-pvalue-transfer}
-- > Let $T_n$ and $\tilde T_n$ be observed and oracle test scores with reference scores $u_{n,m}$ and $\tilde u_{n,m}$ for $1\le m\le M_n$. Write
-- > \[
-- > \hat p_n=M_n^{-1}\sum_m\mathbf 1\{u_{n,m}\ge T_n\}
-- > \qquad\text{and}\qquad
-- > \tilde p_n=M_n^{-1}\sum_m\mathbf 1\{\tilde u_{n,m}\ge\tilde T_n\}.
-- > \]
-- > Suppose that
-- > \begin{enumerate}
-- > \item $\abs{T_n-\tilde T_n}=o_P(1)$,
-- > \item $M_n^{-1}\sum_m\P(\abs{u_{n,m}-\tilde u_{n,m}}>\epsilon)\to0$ for every $\epsilon>0$, and
-- > \item $\lim_{\epsilon\downarrow0}\limsup_n M_n^{-1}\sum_m\P(\abs{\tilde u_{n,m}-\tilde T_n}\le\epsilon)=0$.
-- > \end{enumerate}
-- > Then $\hat p_n-\tilde p_n=o_P(1)$.
-- > \end{lemma}
-- Assumes: zero borrowed premises.
/-- **Lemma `\ref{lem:oracle-pvalue-transfer}`**: transfer of empirical `p`-values under
oracle equivalence. -/
theorem oraclePValueTransfer
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (T Tt : ∀ n, Ω n → ℝ)
    (u ut : ∀ n, Fin (M n) → Ω n → ℝ)
    (hu_meas : ∀ n m, Measurable (u n m))
    (hut_meas : ∀ n m, Measurable (ut n m))
    (hT : IsLittleOP1 P (fun n ω ↦ T n ω - Tt n ω))
    (href : ∀ ε > (0 : ℝ), Tendsto (fun n ↦
      ((M n : ℝ)⁻¹ * ∑ m : Fin (M n), (P n).real {ω | ε < |u n m ω - ut n m ω|})) atTop (𝓝 0))
    (htt : ∀ n, Measurable (Tt n))
    (hanti : ExpectedNearTies P M ut Tt) :
    IsLittleOP1 P (fun n ω ↦
      empPValue (fun m ↦ u n m ω) (T n ω) - empPValue (fun m ↦ ut n m ω) (Tt n ω)) :=
  oracle_pvalue_transfer P M hM T Tt u ut hu_meas hut_meas hT href
    (near_tie_probability P M ut Tt hut_meas htt hanti)

-- ---- \ref{prop:cwz-conformal} ----
-- > \begin{proposition}[Block conformal ranks and null calibration]
-- > \label{prop:cwz-conformal}
-- > Suppose Setting~\ref{setting:sc} and conditions 2--4 of Assumption~\ref{assu:general-sc} hold with $D_a\lesssim\sigmatwo$ and $n_e/n\to0$.
-- > \begin{enumerate}
-- > \item The pre-treatment-fit rank satisfies $\hat p_{\mathrm{conf}}-\tilde p_{\mathrm{conf}}=o_P(1)$. The same holds with circular shifts of the null-adjusted residuals.
-- > \item For the augmented fit, suppose $n_e$ is fixed and $p=o(n)$. Let $D_{a,i}$ denote \eqref{eq:intro-typicality} evaluated at $a_i$. Suppose that for every post-treatment period $i$, $D_{a,i}\lesssim\sigmatwo$, $\var(e_{ij})\lesssim\sigma_e^2$, $\abs{b_i+\tau_i-\tau_{0,i}-a_i'\stheta}\lesssim\sigma_\tau$, and \eqref{eq:krylov-typicality} holds with $h=\psi_{col,i}/\norm{\psi_{col,i}}$ whenever $\psi_{col,i}\ne 0$. Then $\hat p_{\mathrm{conf}}^{\mathrm{aug}}-\tilde p_{\mathrm{conf}}=o_P(1)$. The same conclusion holds with circular shifts of the null-adjusted residuals.
-- > \item Under $H_0$, suppose $\abs{b_e-a_e'\stheta}=o(\sigma_\tau)$. If each unit's noise average over each pre-treatment block $B_m$ has the same variance $\sigma_e^2$ as its post-treatment average, then $\hat p_{\mathrm{conf}}\Rightarrow\operatorname{Unif}(0,1)$.
-- > \end{enumerate}
-- > \end{proposition}
-- Part 1 uses the two prediction bounds. `panel_near_ties` derives anti-concentration
-- from the Gaussian panel. `gaussian_prefit_calibration` proves the uniform null limit
-- from the standardized Gaussian block law, common variance and vanishing bias.
-- Assumes (part 2): zero borrowed premises (Gordon–Chevet proved in `chevet_noiseLaw`);
-- fixed `n_e ≥ 1`, `p ≪ n`, period-wise `D_{a,i} ≲ σ₂` and `‖ε_i‖/(√p σ_e) = O_P(1)`,
-- and `∑_i r_i(θ̂)² = O_P(σ_τ²)`.
/-- **Proposition `\ref{prop:cwz-conformal}` Part 1**: pre-treatment-fit conformal inference
(`p ≫ n` allowed). -/
theorem cwzConformalPrefit
    (S : SCSeq) (hreg : S.CommonRegime)
    (R : ℕ → ℕ) (hκ : Tendsto (S.κbarR R) atTop (𝓝 0))
    (hL2 : S.StepTwoL2 R)
    (hmeas : S.WeightsMeasurable)
    (hpost : S.IsLittleOP (fun n ω ↦ ⟪(S.D n).ae + (S.noise n ω).epse, S.δ n ω⟫))
    (ne : ℕ → ℕ) (hne1 : ∀ n, 0 < n → 1 ≤ ne n) (hne_le : ∀ n, ne n ≤ n)
    (hne_ratio : Tendsto (fun n ↦ (ne n : ℝ) / n) atTop (𝓝 0))
    (τ0 : ℕ → ℝ) :
    IsLittleOP1 S.P (fun n ω ↦
      conformalPValue
        (fun m : Fin (n - ne n + 1) ↦
          |blockAvg (ne n) ((S.noise n ω).y (S.D n) - (S.noise n ω).X (S.D n) (S.θh n ω))
            m.val (by have := hne_le n; omega)|)
        |((S.noise n ω).τhat (S.D n) (S.θh n ω) - τ0 n)| -
      conformalPValue
        (fun m : Fin (n - ne n + 1) ↦
          |blockAvg (ne n) ((S.noise n ω).y (S.D n) - (S.noise n ω).X (S.D n) (S.θt n))
            m.val (by have := hne_le n; omega)|)
        |((S.noise n ω).τhat (S.D n) (S.θt n) - τ0 n)|) :=
  cwz_conformal_prefit S hreg R hκ hL2 hmeas hpost ne hne1 hne_le hne_ratio τ0 (panel_near_ties S hreg ne hne_le hne_ratio τ0)

/-- **Proposition `\ref{prop:cwz-conformal}` Part 2**: augmented-fit conformal inference
(`p ≪ n`). -/
theorem cwzConformalAugmented
    (S : SCSeq) (hreg : S.CommonRegime)
    (R : ℕ → ℕ) (hκ : Tendsto (S.κbarR R) atTop (𝓝 0))
    (hL2 : S.StepTwoL2 R)
    (hmeas : S.WeightsMeasurable)
    (hpost : S.IsLittleOP (fun n ω ↦ ⟪(S.D n).ae + (S.noise n ω).epse, S.δ n ω⟫))
    (ne : ℕ) (hne1 : 1 ≤ ne)
    (hp_small : Tendsto (fun n ↦ (S.p n : ℝ) / n) atTop (𝓝 0))
    (ai : ∀ n, Fin ne → V (S.p n))
    (εi : ∀ n, Fin ne → S.Ω n → V (S.p n))
    (yi : ∀ n, Fin ne → S.Ω n → ℝ)
    (τ0i : ℕ → Fin ne → ℝ)
    (havg_a : ∀ n, (ne : ℝ)⁻¹ • ∑ i : Fin ne, ai n i = (S.D n).ae)
    (havg_ε : ∀ n ω, (ne : ℝ)⁻¹ • ∑ i : Fin ne, εi n i ω = (S.noise n ω).epse)
    (havg_y : ∀ n ω, (ne : ℝ)⁻¹ * ∑ i : Fin ne, (yi n i ω - τ0i n i) =
      ((S.D n).τ + (S.D n).be + (S.noise n ω).nue) - ((ne : ℝ)⁻¹ * ∑ i : Fin ne, τ0i n i))
    (hDai : ∀ i : Fin ne, ∃ C : ℝ, ∀ᶠ n in atTop,
      Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) (ai n i)) ≤
        C * Real.sqrt (S.D n).σ2sq)
    (hεi : ∀ i : Fin ne,
      IsBigOP1 S.P (fun n ω ↦ ‖εi n i ω‖ / (Real.sqrt (S.p n : ℝ) * Real.sqrt (S.D n).σe2)))
    (hres : IsBigOP1 S.P (fun n ω ↦
      (∑ i : Fin ne, (⟪ai n i + εi n i ω, S.θh n ω⟫ - (yi n i ω - τ0i n i)) ^ 2) / S.στ n ^ 2))
    (θaug : ∀ n, S.Ω n → V (S.p n))
    (haug_meas : ∀ n, 0 < n → Measurable (θaug n))
    (haug_mem : ∀ n ω, θaug n ω ∈ simplex (S.p n))
    (haug_min : ∀ n ω, ∀ θ ∈ simplex (S.p n),
      scLoss ((S.noise n ω).X (S.D n)) ((S.noise n ω).y (S.D n)) (S.D n).L (θaug n ω) +
        ∑ i : Fin ne, (⟪ai n i + εi n i ω, θaug n ω⟫ - (yi n i ω - τ0i n i)) ^ 2 ≤
      scLoss ((S.noise n ω).X (S.D n)) ((S.noise n ω).y (S.D n)) (S.D n).L θ +
        ∑ i : Fin ne, (⟪ai n i + εi n i ω, θ⟫ - (yi n i ω - τ0i n i)) ^ 2)
 :
    IsLittleOP1 S.P (fun n ω ↦
      conformalPValue
        (fun m : Fin (n - min ne n + 1) ↦
          |blockAvg (min ne n) ((S.noise n ω).y (S.D n) - (S.noise n ω).X (S.D n) (θaug n ω))
            m.val (by have := Nat.min_le_right ne n; omega)|)
        |((S.noise n ω).τhat (S.D n) (θaug n ω) - ((ne : ℝ)⁻¹ * ∑ i : Fin ne, τ0i n i))| -
      conformalPValue
        (fun m : Fin (n - min ne n + 1) ↦
          |blockAvg (min ne n) ((S.noise n ω).y (S.D n) - (S.noise n ω).X (S.D n) (S.θt n))
            m.val (by have := Nat.min_le_right ne n; omega)|)
        |((S.noise n ω).τhat (S.D n) (S.θt n) - ((ne : ℝ)⁻¹ * ∑ i : Fin ne, τ0i n i))|) :=
  cwz_conformal_augmented S hreg R hκ hL2 hmeas hpost ne hne1 hp_small
    ai εi yi τ0i havg_a havg_ε havg_y hDai hεi hres θaug haug_meas haug_mem haug_min (panel_near_ties S hreg (fun n ↦ min ne n)
      (Nat.min_le_right ne) (((tendsto_const_nhds (x := (ne:ℝ))).div_atTop tendsto_natCast_atTop_atTop).congr'
        (by filter_upwards [eventually_ge_atTop ne] with n hn; simp [min_eq_left hn]))
      (fun n ↦ (ne:ℝ)⁻¹ * ∑ i, τ0i n i))

/-- Under the null, each pre-treatment block has the post-treatment noise
variance precisely when its standardized Gaussian coefficient has squared norm
one. The fitted rank then has limiting rejection probability α. -/
theorem cwzConformalCalibration
    (S : SCSeq) (reg : S.CommonRegime)
    (R : ℕ → ℕ) (hκ : Tendsto (S.κbarR R) atTop (𝓝 0)) (hL2 : S.StepTwoL2 R)
    (hmeas : S.WeightsMeasurable)
    (hpost : S.IsLittleOP (fun n ω ↦ ⟪(S.D n).ae + (S.noise n ω).epse, S.δ n ω⟫))
    (b : ℕ → ℕ) (hb1 : ∀ n, 0 < n → 1 ≤ b n) (hb : ∀ n, b n ≤ n)
    (small : Tendsto (fun n ↦ (b n : ℝ)/n) atTop (𝓝 0))
    (common : ∀ᶠ n in atTop, ∀ m : Fin (n-b n+1),
      ‖(panelBlockMap (S.D n) (hb n)).adjoint (EuclideanSpace.single m 1)‖^2 = 1)
    (nullBias : Tendsto (fun n ↦ ((S.D n).be-⟪(S.D n).ae,S.θt n⟫)/S.στ n) atTop (𝓝 0))
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Tendsto (fun n ↦ (S.P n).real {ω | conformalPValue
      (fun m : Fin (n-b n+1) ↦ |blockAvg (b n)
        ((S.noise n ω).y (S.D n) - (S.noise n ω).X (S.D n) (S.θh n ω))
        m.val (by have := hb n; omega)|)
      |(S.noise n ω).τhat (S.D n) (S.θh n ω) - (S.D n).τ| ≤ α}) atTop (𝓝 α) := by
  apply panel_calibration gaussianPoincareDischarge S reg b hb small common nullBias _ _ h0 h1
  simpa only [signedPre, signedPost, blockOperator_apply, abs_div, conformalPValue,
    abs_of_pos (SCSeq.στ_pos_of_regime reg _), div_le_div_iff_of_pos_right (SCSeq.στ_pos_of_regime reg _)]
    using cwzConformalPrefit S reg R hκ hL2 hmeas hpost b hb1 hb small (fun n ↦ (S.D n).τ)

-- ---- \ref{prop:cwz-ttest} ----
-- > \begin{proposition}[Transfer of the fixed-horizon matched-block $t$-statistic]
-- > \label{prop:cwz-ttest}
-- > Fix $K\ge 2$ and a post-treatment horizon $n_e\ge 1$.
-- > Suppose that for every fold $k$ the training panel $(X_{I_{-k}},y_{I_{-k}})$ satisfies Setting~\ref{setting:sc} and conditions 2--4 of Assumption~\ref{assu:general-sc} both with target row $(x_e',y_e)$ and $D_{a,k}\lesssim\sigma_{2,-k}$ and with target row $(\bar x_{I_k}',\bar y_{I_k})$ and $D_{\bar a_{I_k},k}\lesssim\sigma_{2,-k}$, and that $\sigma_{\tau,k}\lesssim\sigma_\tau$ and $\bar\sigma_{\tau,k}\lesssim\sigma_\tau$.
-- > \begin{enumerate}
-- > \item The fitted and fixed-weight fold contrasts satisfy
-- > \[
-- > \max_{1\le k\le K}\abs{\hat\tau^{(k)}-\tilde\tau^{(k)}}=o_P(\sigma_\tau).
-- > \]
-- > \item If $\sigma_\tau/\tilde s_K=O_P(1)$ and $(\bar{\tilde\tau}_K-\tau_0)/\tilde s_K=O_P(1)$, then $\hat t_K(\tau_0)-\tilde t_K(\tau_0)=o_P(1)$.
-- > \item If under $H_0$ there are deterministic $v_n\asymp\sigma_\tau$ such that
-- > \[
-- > \big((\tilde\tau^{(k)}-\tau_0)/v_n\big)_{k=1}^K
-- > \ \Rightarrow\ (Z_0-Z_k)_{k=1}^K
-- > \qquad\text{where } Z_0,\ldots,Z_K\ \text{are independent standard normals},
-- > \]
-- > then $\hat t_K(\tau_0)\Rightarrow t_{K-1}$.
-- > \end{enumerate}
-- > \end{proposition}
-- Apply prediction transfer to both the post-treatment and held-out target rows of each fold.
/-- **Proposition `\ref{prop:cwz-ttest}`**: cross-fitted `K`-fold matched-block `t`-test. -/
theorem cwzTTest
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (K : ℕ) (hK : 2 ≤ K)
    (στ : ℕ → ℝ) (hστ : ∀ n, 0 < στ n)
    (τ0 : ℕ → ℝ)
    (τHat τTilde : ∀ n, Ω n → Fin K → ℝ)
    (post held : ∀ n, Ω n → Fin K → ℝ)
    (contrast : ∀ n ω k, τHat n ω k - τTilde n ω k = post n ω k - held n ω k)
    (hpost : ∀ k, IsLittleOP1 P (fun n ω ↦ post n ω k / στ n))
    (hheld : ∀ k, IsLittleOP1 P (fun n ω ↦ held n ω k / στ n)) :
    IsLittleOP1 P (fun n ω ↦ (⨆ k : Fin K, |τHat n ω k - τTilde n ω k|) / στ n) ∧
    ((Tendsto (fun n ↦ (P n).real {ω | foldSD (τTilde n ω) ≤ 0}) atTop (𝓝 0)) →
      IsBigOP1 P (fun n ω ↦ στ n / foldSD (τTilde n ω)) →
      IsBigOP1 P (fun n ω ↦ (foldMean (τTilde n ω) - τ0 n) / foldSD (τTilde n ω)) →
      IsLittleOP1 P (fun n ω ↦ ttestStat (τHat n ω) (τ0 n) - ttestStat (τTilde n ω) (τ0 n))) :=
  cwz_ttest P K hK στ hστ τ0 τHat τTilde fun k ↦ by
    simpa only [contrast, sub_div] using isLittleOP1_sub (hpost k) (hheld k)

/-- The fixed-fold null limit for d+1 folds. Both target-row errors are
controlled at the panel scale, and the normalized oracle fold contrasts have
the joint limit (Z₀−Zᵢ). -/
theorem cwzTTestNullLimit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (d : ℕ) (hd : 0 < d)
    (fit oracle post held : ∀ n, Ω n → Fin (d+1) → ℝ) (hm : ∀ n, AEMeasurable (fit n) (P n))
    (center στ v : ℕ → ℝ) (hσ : ∀ n, 0 < στ n) (hv : ∀ n, 0 < v n)
    (scales : ∃ C > (0:ℝ), ∀ᶠ n in atTop, στ n ≤ C * v n)
    (contrast : ∀ n ω i, fit n ω i-oracle n ω i = post n ω i-held n ω i)
    (p : ∀ i, IsLittleOP1 P (fun n ω ↦ post n ω i/στ n))
    (h : ∀ i, IsLittleOP1 P (fun n ω ↦ held n ω i/στ n))
    (joint : TendstoInDistribution (fun n ω i ↦ (oracle n ω i-center n)/v n) atTop
      (fun x : ℝ × V (d+1) ↦ fun i ↦ x.1-x.2 i) P ((gaussianReal 0 1).prod (stdGaussian _))) :
    TendstoInDistribution (fun n ω ↦ ttestStat (fit n ω) (center n)) atTop id P (studentLaw d) := by
  obtain ⟨C,hC,comp⟩ := scales
  apply fixed_fold_limit P d hd fit oracle center v hv hm _ joint
  intro i
  have err : IsLittleOP1 P (fun n ω ↦ (fit n ω i-oracle n ω i)/στ n) := by
    simpa only [contrast,sub_div] using isLittleOP1_sub (p i) (h i)
  refine isLittleOP1_mono ?_ (isLittleOP1_const_mul C err)
  filter_upwards [comp] with n hn ω
  rw [abs_mul,abs_of_pos hC,abs_div,abs_div,abs_of_pos (hv n),abs_of_pos (hσ n),← mul_div_assoc]
  apply (div_le_div_iff₀ (hv n) (hσ n)).mpr
  calc _ ≤ |fit n ω i-oracle n ω i| * (C*v n) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
       _ = _ := by ring

-- ---- \ref{prop:adh-permutation} ----
-- > \begin{proposition}[Transfer of unit-placebo ranks]
-- > \label{prop:adh-permutation}
-- > Take $p_e=1$ and $p\ge 2$ in the Gaussian panel model \eqref{eq:sc-synthdid-model} with fixed $\eta>1$, $\lambda_{\min}(\Sigmacol)$, $\sigmainf^2$, and $\sigma_e^2$ bounded above and away from zero, and $H_0:\tau=0$.
-- > For each $j\in\set{0,1,\dots,p}$, define $D_{a,j}$ as in \eqref{eq:intro-typicality} using $(A^{(-j)},a_{e,-j})$.
-- > Suppose there exist a deterministic subset of units $\mathcal{J}_n\subseteq\set{0,1,\dots,p}$ with $0\in\mathcal{J}_n$ and $\abs{\mathcal{J}_n}/(p+1)\to 1$, integers $R=R_n\ge 0$, constants $C_D,C_K<\infty$, and a sequence $\beta_n\to 0$ such that:
-- > \begin{enumerate}
-- > \item $\log(2p)\log n\ll n$, $R\lesssim n/\sqrt{\log n}$, and $\sigma_n:=\sup_{j\in\mathcal{J}_n}\sigma_{R+1}(A^{(-j)})$ satisfies $\sigma_n\ll\sqrt{n/\log(2p)}$ and $R\sigma_n\ll n$;
-- > \item for all sufficiently large $n$ and every $j\in\mathcal{J}_n$, the leave-one-unit-out oracle satisfies $n^{-1/2}\norm{A^{(-j)}\stheta^{(-j)}-a_{\cdot j}}\le\beta_n\sigma_e$, $D_{a,j}\le C_D\sigmatwo$, and the Krylov-space typicality bound \eqref{eq:krylov-typicality} holds on $\operatorname{col}[A_R^{(-j)},a_{\cdot j}]$ with the common constant $C_K$.
-- > \end{enumerate}
-- > Then the following conclusions hold.
-- > \begin{enumerate}
-- > \item[(a)] If \eqref{eq:placebo-near-tie} holds for $s_j=\abs{\tilde\tau_j}/\sigma_e$, then $\hat p_{\mathrm{perm}}-\tilde p_{\mathrm{perm}}=o_P(1)$.
-- > \item[(b)] Suppose $\sup_{j\in\mathcal J_n}\abs{a_{e,j}-a_{e,-j}'\stheta^{(-j)}}\lesssim\sigma_e$. If \eqref{eq:placebo-near-tie} holds for $s_j=\abs{\tilde\tau_j}/\widetilde{\mathrm{RMSPE}}_j$, then $\hat p_{\mathrm{perm}}^{\mathrm{RMSPE}}-\tilde p_{\mathrm{perm}}^{\mathrm{RMSPE}}=o_P(1)$.
-- > \end{enumerate}
-- > \end{proposition}
-- Assumes: uniform leave-one-unit-out equivalence over `J_n` (`0 ∈ J_n`, `|J_n|/(p+1) → 1`)
-- and oracle anti-concentration over the `p` controls (part b adds uniform RMSPE proximity,
-- uniform lower bound on `RMSPẼ_j`, and uniform tightness of `|τ̃_j|`).
/-- **Proposition `\ref{prop:adh-permutation}` Part (a)**: raw unit-permutation placebo `p`-value. -/
theorem adhPermutationRaw
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (p : ℕ → ℕ) (hp : ∀ n, 2 ≤ p n)
    (σe : ℕ → ℝ) (hσe : ∀ n, 0 < σe n)
    (τHat τTilde : ∀ n, Fin (p n + 1) → Ω n → ℝ)
    (hHat_meas : ∀ n j, Measurable (τHat n j))
    (hTilde_meas : ∀ n j, Measurable (τTilde n j))
    (J : ∀ n, Finset (Fin (p n + 1)))
    (h0J : ∀ n, (0 : Fin (p n + 1)) ∈ J n)
    (hJfrac : Tendsto (fun n ↦ ((J n).card : ℝ) / ((p n : ℝ) + 1)) atTop (𝓝 1))
    (hunif : ∀ ε > (0 : ℝ), Tendsto (fun n ↦
      ⨆ j : {j // j ∈ J n}, (P n).real {ω | ε * σe n < |τHat n j.1 ω - τTilde n j.1 ω|})
      atTop (𝓝 0))
    (hanti : ExpectedNearTies P p (fun n j ω ↦ |τTilde n j.succ ω| / σe n)
      (fun n ω ↦ |τTilde n 0 ω| / σe n)) :
    IsLittleOP1 P (fun n ω ↦
      permPValue (fun j ↦ |τHat n j ω|) - permPValue (fun j ↦ |τTilde n j ω|)) :=
  adh_permutation_raw P p hp σe hσe τHat τTilde hHat_meas hTilde_meas J h0J hJfrac hunif fun ξ hξ η hη ↦ by
    obtain ⟨d, hd, h⟩ := near_tie_probability P p _ _ (fun n j ↦ (hTilde_meas n j.succ).abs.div_const _)
      (fun n ↦ (hTilde_meas n 0).abs.div_const _) hanti ξ hξ η hη
    refine ⟨d, hd, fun ε he hed ↦ ?_⟩
    filter_upwards [h ε he hed] with n hn
    simpa only [← sub_div, abs_div, abs_of_pos (hσe n), div_le_iff₀ (hσe n)] using hn

/-- **Proposition `\ref{prop:adh-permutation}` Part (b)**: RMSPE-ratio unit-permutation placebo `p`-value. -/
theorem adhPermutationRMSPE
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (p : ℕ → ℕ) (hp : ∀ n, 2 ≤ p n)
    (σe : ℕ → ℝ) (hσe_lo : ∃ c > (0 : ℝ), ∀ n, c ≤ σe n)
    (hσe_hi : ∃ C : ℝ, ∀ n, σe n ≤ C)
    (τHat τTilde rmspeHat rmspeTilde : ∀ n, Fin (p n + 1) → Ω n → ℝ)
    (hHat_meas : ∀ n j, Measurable (τHat n j))
    (hTilde_meas : ∀ n j, Measurable (τTilde n j))
    (hrHat_meas : ∀ n j, Measurable (rmspeHat n j))
    (hrTilde_meas : ∀ n j, Measurable (rmspeTilde n j))
    (J : ∀ n, Finset (Fin (p n + 1)))
    (h0J : ∀ n, (0 : Fin (p n + 1)) ∈ J n)
    (hJfrac : Tendsto (fun n ↦ ((J n).card : ℝ) / ((p n : ℝ) + 1)) atTop (𝓝 1))
    (hunif_τ : ∀ ε > (0 : ℝ), Tendsto (fun n ↦
      ⨆ j : {j // j ∈ J n}, (P n).real {ω | ε * σe n < |τHat n j.1 ω - τTilde n j.1 ω|})
      atTop (𝓝 0))
    (hunif_r : ∀ ε > (0 : ℝ), Tendsto (fun n ↦
      ⨆ j : {j // j ∈ J n}, (P n).real {ω | ε < |rmspeHat n j.1 ω - rmspeTilde n j.1 ω|})
      atTop (𝓝 0))
    (c0 : ℝ) (hc0 : 0 < c0)
    (hunif_lb : Tendsto (fun n ↦
      ⨆ j : {j // j ∈ J n}, (P n).real {ω | rmspeTilde n j.1 ω < c0}) atTop (𝓝 0))
    (hunif_tight : ∀ η > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
      ⨆ j : {j // j ∈ J n}, (P n).real {ω | M < |τTilde n j.1 ω|} ≤ η)
    (hanti : ExpectedNearTies P p (fun n j ω ↦ |τTilde n j.succ ω| / rmspeTilde n j.succ ω)
      (fun n ω ↦ |τTilde n 0 ω| / rmspeTilde n 0 ω)) :
    IsLittleOP1 P (fun n ω ↦
      permPValue (fun j ↦ |τHat n j ω| / rmspeHat n j ω) -
      permPValue (fun j ↦ |τTilde n j ω| / rmspeTilde n j ω)) :=
  adh_permutation_rmspe P p hp σe hσe_lo hσe_hi τHat τTilde rmspeHat rmspeTilde
    hHat_meas hTilde_meas hrHat_meas hrTilde_meas J h0J hJfrac
    hunif_τ hunif_r c0 hc0 hunif_lb hunif_tight (near_tie_probability P p _ _
      (fun n j ↦ (hTilde_meas n j.succ).abs.div (hrTilde_meas n j.succ))
      (fun n ↦ (hTilde_meas n 0).abs.div (hrTilde_meas n 0)) hanti)

-- ---- \ref{lem:qp-score} (proof: weighted centered chi-square bound) ----
-- > d_W(Z,N(0,1))\le 3\sum_{l=1}^{2n}\E\abs{Y_l}^3
-- > \le\frac{3\cdot 22}{\sigma_S^3}\sum_{l=1}^{2n}\abs{\mu_l}^3
-- > \le 24\,\frac{\norm{M}}{\norm{M}_F}
/-- Quantitative `W₁` bound `d_W(Z, N(0,1)) ≤ 24 (max |μ_k|) / ‖μ‖₂` for weighted centered `χ²`
sums, proved from Ross (2011) Theorem 3.1 (`steinW1`). -/
theorem steinW1Chi2Bound
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (μ : Fin m → ℝ) (hμ_pos : 0 < ∑ k : Fin m, (μ k) ^ 2)
    (X : Fin m → Ω → ℝ)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hX_var : ∀ k, ∫ ω, (X k ω) ^ 2 ∂P = 2)
    (hX_m3 : ∀ k, ∫ ω, |X k ω| ^ 3 ∂P ≤ 22)
    (hX_int3 : ∀ k, Integrable (fun ω ↦ |X k ω| ^ 3) P)
    (hX_int2 : ∀ k, Integrable (fun ω ↦ (X k ω) ^ 2) P)
    (hX_int1 : ∀ k, Integrable (X k) P)
    (hindep : ∀ k : Fin m, IndepFun (X k)
      (fun ω ↦ ∑ j ∈ Finset.univ.erase k, μ j * X j ω) P) :
    let σS : ℝ := Real.sqrt (2 * ∑ k : Fin m, (μ k) ^ 2)
    let Z : Ω → ℝ := fun ω ↦ σS⁻¹ * ∑ k : Fin m, μ k * X k ω
    ∀ h : ℝ → ℝ, LipschitzWith 1 h →
      Integrable (fun ω ↦ h (Z ω)) P → Integrable h (gaussianReal 0 1) →
      |∫ ω, h (Z ω) ∂P - ∫ z, h z ∂(gaussianReal 0 1)| ≤
        24 * ((⨆ k : Fin m, |μ k|) / Real.sqrt (∑ k : Fin m, (μ k) ^ 2)) :=
  stein_w1_chi2_bound steinW1 P μ hμ_pos X hX_meas hX_mean hX_var hX_m3 hX_int3 hX_int2 hX_int1 hindep

-- ---- \ref{thm:qp-coupling} ----
-- > \begin{theorem}[Gaussian quadratic-program approximation to the weight error]
-- > \label{thm:qp-coupling}
-- > In the setting above, assume as $n\to\infty$ that $\lambda_{\min}(\Sigmacol)$ and $\sigmainf^2$ are bounded above and away from zero, that $n^{-1/2}\norm{A\stheta-b}\lesssim\sigmainf\peff^{-1/2}$, and that there are integers $R=R_n\ge 0$ satisfying $\sigma_{R+1}(A)\ll\sqrt{n}$.
-- > In each of the following regimes there exists a centered Gaussian score $\tilde W_n$ such that $(\tilde W_n,e_{\mathrm{post}})$ is jointly Gaussian with the covariance of $(W_n,e_{\mathrm{post}})$, where $e_{\mathrm{post}}=\nu_e-\varepsilon_e'\stheta$. Define
-- > \[
-- > \delta^\star=\argmin_{\delta\in\Delta}\{\delta'H_n\delta+2(g_{\mathrm{pop}}+\tilde W_n)'\delta\}.
-- > \]
-- > \begin{enumerate}
-- > \item If $p+R\ll n$, the score can be constructed on the original probability space for all sufficiently large $n$ and
-- > \begin{equation}
-- > \label{eq:qp-coupling-bound}
-- > \norm{\hdelta-\delta^\star}_{H_n}
-- > =O_P\!\left(\sqrt{\frac{p+R}{n}}+\frac{\sigma_{R+1}(A)}{\sqrt{n}}\right)\norm{\delta^\star}_{H_n}
-- >  +O_P\!\left(\sqrt{\frac{p}{n\,\peff}}\right).
-- > \end{equation}
-- > \item Suppose $\peff\log(2p)\ll n$ and $R\ll n$. Define $s_n>0$ and $r_n$ by
-- > \[
-- > n s_n^2=\sigmainf^2\left\{\sqrt{\frac{n\log(2p)}{\peff}}+\frac{R}{\peff}\right\}
-- > \qquad\text{and}\qquad r_n=\eta\sqrt n\,s_n.
-- > \]
-- > The score can be constructed on an extension of the original probability space, or on the original space when $\sigma_{R+1}(A)=0$. Both $\norm{\hdelta}_{H_n}$ and $\norm{\delta^\star}_{H_n}$ are $O_P(\sqrt n\,s_n)$ and
-- > \begin{equation}
-- > \label{eq:qp-coupling-bound-highdim}
-- > \begin{aligned}
-- > \norm{\hdelta-\delta^\star}_{H_n}&=O_P(\varepsilon_n^{\mathrm{loc}}\sqrt{n}\,s_n)\\
-- > \text{where}\qquad\varepsilon_n^{\mathrm{loc}}&=
-- >  \left(\frac{\peff\log(2p)}{n}\right)^{1/8}
-- >  +\left(\frac Rn\right)^{1/4}
-- >  +\left(\frac{\sigma_{R+1}(A)}{\sqrt n}\right)^{1/2}\to0 .
-- > \end{aligned}
-- > \end{equation}
-- > \end{enumerate}
-- > Consequently, in either part, for any post-treatment signal vector $a_e\in\R^p$,
-- > \[
-- > \abs{a_e'(\hdelta-\delta^\star)}\le\frac{D_a}{\sqrt{n}\,\eta\sigmatwo}\norm{\hdelta-\delta^\star}_{H_n}.
-- > \]
-- > \end{theorem}
-- The component construction takes the stated perpendicular-score representation,
-- chi-square moments and spectral bounds. The scalar Stein inequality and monotone
-- transport give the normal coupling used in the QP comparison.
/-- Finite-sample QP stability and the coupled score error bound for part 1 of
the Gaussian quadratic-program coupling theorem. -/
theorem qpCoupling
    (S : SCSeq) (η0 : ℝ) (hη0 : 1 ≤ η0) (hηn : ∀ n, (S.D n).η = η0)
    (hSig_symm : ∀ n, ((S.D n).Sig).IsSymm)
    (hspec : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n,
      ∀ x : V n, c * ‖x‖ ^ 2 ≤ ⟪x, op (S.D n).Sig x⟫ ∧ ⟪x, op (S.D n).Sig x⟫ ≤ C * ‖x‖ ^ 2)
    (hp_pos : ∀ n, 1 ≤ S.p n)
    (R : ℕ → ℕ) (K : ∀ n, Submodule ℝ (V n))
    (hK : S.RankApproxSeq R K)
    (hpR : Tendsto (fun n ↦ ((S.p n : ℝ) + (R n : ℝ)) / n) atTop (𝓝 0))
    (hσtail : Tendsto (fun n ↦ S.sigTail R n / Real.sqrt n) atTop (𝓝 0))
    (Gperp : ∀ n, S.Ω n → V (S.p n))
    (Vn : ∀ n, S.Ω n → ℝ) (hVn_nn : ∀ n ω, 0 ≤ Vn n ω)
    (τperpSq : ℕ → ℝ) (hτperp_pos : ∀ n, 0 < τperpSq n)
    (hperp_eq : ∀ n ω,
      let uθ : V (S.p n) := ‖S.θt n‖⁻¹ • S.θt n
      let Pperp : V (S.p n) →L[ℝ] V (S.p n) :=
        ContinuousLinearMap.id ℝ (V (S.p n)) - (innerSL ℝ uθ).smulRight uθ
      let epsPerp : V (S.p n) →L[ℝ] V n := (S.noise n ω).eps ∘L Pperp
      ContinuousLinearMap.adjoint epsPerp (wZero (S.noise n ω) (S.θt n) + ((S.D n).A (S.θt n) - (S.D n).b)) -
        Gperp n ω = (Real.sqrt (Vn n ω / τperpSq n) - 1) • Gperp n ω)
    (CV CG : ℝ) (hCV : 0 ≤ CV) (hCG : 0 ≤ CG)
    (hV_int : ∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (Real.sqrt n * (Vn n ω / τperpSq n - 1)) ^ 2) (S.P n))
    (hV_bd : ∀ᶠ n : ℕ in atTop, ∫ ω, (Real.sqrt n * (Vn n ω / τperpSq n - 1)) ^ 2 ∂(S.P n) ≤ CV)
    (hG_int : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ (hDualNorm (Hn (S.D n)) (Gperp n ω) / Real.sqrt ((S.p n : ℝ) / S.peff n)) ^ 2) (S.P n))
    (hG_bd : ∀ᶠ n in atTop,
      ∫ ω, (hDualNorm (Hn (S.D n)) (Gperp n ω) / Real.sqrt ((S.p n : ℝ) / S.peff n)) ^ 2 ∂(S.P n) ≤ CG)
    (mDim : ℕ → ℕ) (μw : ∀ n, Fin (mDim n) → ℝ)
    (hμ_pos : ∀ n, 0 < n → 0 < ∑ k : Fin (mDim n), (μw n k) ^ 2)
    (Xchi : ∀ n, Fin (mDim n) → S.Ω n → ℝ)
    (hX_meas : ∀ n k, Measurable (Xchi n k))
    (hX_mean : ∀ n k, ∫ ω, Xchi n k ω ∂(S.P n) = 0)
    (hX_var : ∀ n k, ∫ ω, (Xchi n k ω) ^ 2 ∂(S.P n) = 2)
    (hX_m3 : ∀ n k, ∫ ω, |Xchi n k ω| ^ 3 ∂(S.P n) ≤ 22)
    (hX_int3 : ∀ n k, Integrable (fun ω ↦ |Xchi n k ω| ^ 3) (S.P n))
    (hX_int2 : ∀ n k, Integrable (fun ω ↦ (Xchi n k ω) ^ 2) (S.P n))
    (hX_int1 : ∀ n k, Integrable (Xchi n k) (S.P n))
    (hX_indep : ∀ n k, IndepFun (Xchi n k)
      (fun ω ↦ ∑ j ∈ Finset.univ.erase k, μw n j * Xchi n j ω) (S.P n))
    (hZ_noAtoms : ∀ n, 0 < n → NoAtoms ((S.P n).map (fun ω ↦
      (Real.sqrt (2 * ∑ k : Fin (mDim n), (μw n k) ^ 2))⁻¹ * ∑ k : Fin (mDim n), μw n k * Xchi n k ω)))
    (sdS : ℕ → ℝ) (C1 C2 C3 C4 : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hSdiff_int : ∀ᶠ n in atTop,
      Integrable (fun ω ↦
        |((⟪(S.noise n ω).eps (‖S.θt n‖⁻¹ • S.θt n), wZero (S.noise n ω) (S.θt n)⟫ -
            (n : ℝ) * (S.D n).σ2sq * ‖S.θt n‖) -
          ∑ k : Fin (mDim n), μw n k * Xchi n k ω)|) (S.P n))
    (hSdiff_bd : ∀ᶠ n in atTop,
      ∫ ω, |((⟪(S.noise n ω).eps (‖S.θt n‖⁻¹ • S.θt n), wZero (S.noise n ω) (S.θt n)⟫ -
            (n : ℝ) * (S.D n).σ2sq * ‖S.θt n‖) -
          ∑ k : Fin (mDim n), μw n k * Xchi n k ω)| ∂(S.P n) ≤
        C1 * Real.sqrt ((S.p n : ℝ) / S.peff n))
    (hσS_bd : ∀ᶠ n in atTop,
      Real.sqrt (2 * ∑ k : Fin (mDim n), (μw n k) ^ 2) ≤ C2 * Real.sqrt ((n : ℝ) / S.peff n))
    (hsdS_bd : ∀ᶠ n in atTop,
      |sdS n - Real.sqrt (2 * ∑ k : Fin (mDim n), (μw n k) ^ 2)| ≤
        C3 * ((S.p n : ℝ) / Real.sqrt n) / Real.sqrt (S.peff n))
    (hμ_ratio : ∀ᶠ n in atTop,
      (⨆ k : Fin (mDim n), |μw n k|) / Real.sqrt (∑ k : Fin (mDim n), (μw n k) ^ 2) ≤
        C4 / Real.sqrt n) :
    let EH : ∀ n, S.Ω n → ℝ := fun n ω ↦ relHessUpper (S.D n) (S.noise n ω) (K n) (S.sigTail R n)
    IsBigOP1 S.P (fun n ω ↦
      EH n ω / (Real.sqrt (((S.p n : ℝ) + (R n : ℝ)) / n) + S.sigTail R n / Real.sqrt n)) ∧
    IsLittleOP1 S.P EH ∧
    ∃ (Wtilde : ∀ n, S.Ω n → V (S.p n)) (gS : ∀ n, S.Ω n → ℝ) (δstar : ∀ n, S.Ω n → V (S.p n)),
      (∀ n, 0 < n → HasLaw (gS n) (gaussianReal 0 1) (S.P n)) ∧
      IsBigOP1 S.P (fun n ω ↦
        hDualNorm (Hn (S.D n)) (scoreW (S.D n) (S.noise n ω) (S.θt n) - Wtilde n ω) /
          Real.sqrt ((S.p n : ℝ) / ((n : ℝ) * S.peff n))) ∧
      (∀ n ω, δstar n ω ∈ diffSimplex (S.θt n) ∧
        ∀ x ∈ diffSimplex (S.θt n),
          qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) (δstar n ω) ≤
          qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) x) ∧
      (∀ n, 0 < n → ∀ ω, EH n ω ≤ 1 / 2 →
        hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω) ≤
          4 * EH n ω * hNorm (Hn (S.D n)) (δstar n ω) +
            (1 + 4 * EH n ω) *
              hDualNorm (Hn (S.D n)) (scoreW (S.D n) (S.noise n ω) (S.θt n) - Wtilde n ω)) ∧
      (∀ n, 0 < n → ∀ ω (ae : V (S.p n)),
        |⟪ae, S.δ n ω - δstar n ω⟫| ≤
          Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) ae) /
            (Real.sqrt (n : ℝ) * (S.D n).η * Real.sqrt (S.D n).σ2sq) *
              hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω)) :=
  thm_qp_coupling steinW1 S η0 hη0 hηn hSig_symm hspec hp_pos R K hK hpR hσtail
    Gperp Vn hVn_nn τperpSq hτperp_pos hperp_eq CV CG hCV hCG hV_int hV_bd hG_int hG_bd
    mDim μw hμ_pos Xchi hX_meas hX_mean hX_var hX_m3 hX_int3 hX_int2 hX_int1 hX_indep
    hZ_noAtoms sdS C1 C2 C3 C4 hC1 hC2 hC3 hC4 hSdiff_int hSdiff_bd hσS_bd hsdS_bd hμ_ratio

/-- **Theorem `\ref{thm:qp-coupling}` Part 2**: high-dimensional localized Gaussian QP coupling
(`p ≫ n` allowed under `p_eff log(2p) ≪ n`, `R ≪ n`, `σ_{R+1}(A) ≪ √n`), using the scalar Stein bound and the proved monotone transport. The empirical-score
deterministic-Hessian optimizer rate follows from the panel inputs. The fitted-optimizer
rate, the localized Hessian remainder, and the stated score decomposition enter as hypotheses. -/
theorem qpCouplingLocalized
    (S : SCSeq) (η0 : ℝ) (hη0 : 1 ≤ η0) (hηn : ∀ n, (S.D n).η = η0)
    (c C : ℝ) (spec : ∀ n, Spec (S.D n) c C) (hp_panel : ∀ n, 2 ≤ S.p n)
    (fit : ∀ᶠ n in atTop, ‖(S.D n).A (S.θt n)-(S.D n).b‖ ≤
      Real.sqrt n * Real.sqrt C * Real.sqrt ((S.D n).peffInv (S.θt n)))
    (hpe_pos : ∀ n, 1 ≤ (S.D n).pe)
    (R : ℕ → ℕ)
    (hpeff_log : Tendsto (fun n ↦ S.peff n * Real.log (2 * (S.p n : ℝ)) / n) atTop (𝓝 0))
    (hR_n : Tendsto (fun n ↦ (R n : ℝ) / n) atTop (𝓝 0))
    (hσtail : Tendsto (fun n ↦ S.sigTail R n / Real.sqrt n) atTop (𝓝 0))
    (sn : ℕ → ℝ) (hsn_pos : ∀ n, 0 < sn n)
    (cs : ℝ) (hcs_pos : 0 < cs)
    (hsn_lb : ∀ᶠ n : ℕ in atTop,
      cs * (Real.sqrt ((n : ℝ) * Real.log (2 * (S.p n : ℝ)) / S.peff n) +
        ((R n : ℝ) + 1) / S.peff n) ≤ (n : ℝ) * sn n ^ 2)
    (Ltilde : ∀ n, S.Ω n → V (S.p n))
    (hLtail : ∀ η > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
      (S.P n).real {ω | ∃ d1 ∈ diffSimplex (S.θt n), ∃ d2 ∈ diffSimplex (S.θt n),
        M * (S.sigTail R n * Real.sqrt (Real.log (2 * (S.p n : ℝ)) / S.peff n)) <
          |⟪Ltilde n ω - (ContinuousLinearMap.adjoint (S.D n).A (wZero (S.noise n ω) (S.θt n)) +
            ⟪(S.noise n ω).eps (‖S.θt n‖⁻¹ • S.θt n), (S.D n).A (S.θt n) - (S.D n).b⟫ •
              (‖S.θt n‖⁻¹ • S.θt n)), d1 - d2⟫|} ≤ η)
    (Gperp : ∀ n, S.Ω n → V (S.p n))
    (Vn : ∀ n, S.Ω n → ℝ) (hVn_nn : ∀ n ω, 0 ≤ Vn n ω)
    (τperpSq : ℕ → ℝ) (hτperp_pos : ∀ n, 0 < τperpSq n)
    (hperp_eq : ∀ n ω,
      let uθ : V (S.p n) := ‖S.θt n‖⁻¹ • S.θt n
      let Pperp : V (S.p n) →L[ℝ] V (S.p n) :=
        ContinuousLinearMap.id ℝ (V (S.p n)) - (innerSL ℝ uθ).smulRight uθ
      let epsPerp : V (S.p n) →L[ℝ] V n := (S.noise n ω).eps ∘L Pperp
      ContinuousLinearMap.adjoint epsPerp (wZero (S.noise n ω) (S.θt n) + ((S.D n).A (S.θt n) - (S.D n).b)) -
        Gperp n ω = (Real.sqrt (Vn n ω / τperpSq n) - 1) • Gperp n ω)
    (CV : ℝ) (hCV : 0 ≤ CV)
    (hV_int : ∀ᶠ n : ℕ in atTop, Integrable (fun ω ↦ (Real.sqrt n * (Vn n ω / τperpSq n - 1)) ^ 2) (S.P n))
    (hV_bd : ∀ᶠ n : ℕ in atTop, ∫ ω, (Real.sqrt n * (Vn n ω / τperpSq n - 1)) ^ 2 ∂(S.P n) ≤ CV)
    (hG_inf : IsBigOP1 S.P (fun n ω ↦
      (⨆ j : Fin (S.p n), |Gperp n ω j|) /
        Real.sqrt ((n : ℝ) * Real.log (2 * (S.p n : ℝ)) / S.peff n)))
    (mDim : ℕ → ℕ) (μw : ∀ n, Fin (mDim n) → ℝ)
    (hμ_pos : ∀ n, 0 < n → 0 < ∑ k : Fin (mDim n), (μw n k) ^ 2)
    (Xchi : ∀ n, Fin (mDim n) → S.Ω n → ℝ)
    (hX_meas : ∀ n k, Measurable (Xchi n k))
    (hX_mean : ∀ n k, ∫ ω, Xchi n k ω ∂(S.P n) = 0)
    (hX_var : ∀ n k, ∫ ω, (Xchi n k ω) ^ 2 ∂(S.P n) = 2)
    (hX_m3 : ∀ n k, ∫ ω, |Xchi n k ω| ^ 3 ∂(S.P n) ≤ 22)
    (hX_int3 : ∀ n k, Integrable (fun ω ↦ |Xchi n k ω| ^ 3) (S.P n))
    (hX_int2 : ∀ n k, Integrable (fun ω ↦ (Xchi n k ω) ^ 2) (S.P n))
    (hX_int1 : ∀ n k, Integrable (Xchi n k) (S.P n))
    (hX_indep : ∀ n k, IndepFun (Xchi n k)
      (fun ω ↦ ∑ j ∈ Finset.univ.erase k, μw n j * Xchi n j ω) (S.P n))
    (hZ_noAtoms : ∀ n, 0 < n → NoAtoms ((S.P n).map (fun ω ↦
      (Real.sqrt (2 * ∑ k : Fin (mDim n), (μw n k) ^ 2))⁻¹ * ∑ k : Fin (mDim n), μw n k * Xchi n k ω)))
    (sdS : ℕ → ℝ) (C1 C2 C3 C4 : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hSdiff_int : ∀ᶠ n in atTop,
      Integrable (fun ω ↦
        |((⟪(S.noise n ω).eps (‖S.θt n‖⁻¹ • S.θt n), wZero (S.noise n ω) (S.θt n)⟫ -
            (n : ℝ) * (S.D n).σ2sq * ‖S.θt n‖) -
          ∑ k : Fin (mDim n), μw n k * Xchi n k ω)|) (S.P n))
    (hSdiff_bd : ∀ᶠ n in atTop,
      ∫ ω, |((⟪(S.noise n ω).eps (‖S.θt n‖⁻¹ • S.θt n), wZero (S.noise n ω) (S.θt n)⟫ -
            (n : ℝ) * (S.D n).σ2sq * ‖S.θt n‖) -
          ∑ k : Fin (mDim n), μw n k * Xchi n k ω)| ∂(S.P n) ≤
        C1 * Real.sqrt (((R n : ℝ) + 1) / S.peff n))
    (hσS_bd : ∀ᶠ n in atTop,
      Real.sqrt (2 * ∑ k : Fin (mDim n), (μw n k) ^ 2) ≤ C2 * Real.sqrt ((n : ℝ) / S.peff n))
    (hsdS_bd : ∀ᶠ n in atTop,
      |sdS n - Real.sqrt (2 * ∑ k : Fin (mDim n), (μw n k) ^ 2)| ≤
        C3 * (((R n : ℝ) + 1) / Real.sqrt n) / Real.sqrt (S.peff n))
    (hμ_ratio : ∀ᶠ n in atTop,
      (⨆ k : Fin (mDim n), |μw n k|) / Real.sqrt (∑ k : Fin (mDim n), (μw n k) ^ 2) ≤
        C4 / Real.sqrt n)
    (hδh_rate : IsBigOP1 S.P (fun n ω ↦ hNorm (Hn (S.D n)) (S.δ n ω) / (Real.sqrt (n : ℝ) * sn n)))
    (hR_sup : ∀ M : ℝ, 1 ≤ M → ∃ supR : ∀ n, S.Ω n → ℝ,
      (∀ n ω δ, δ ∈ diffSimplex (S.θt n) → hNorm (Hn (S.D n)) δ ≤ M * Real.sqrt (n : ℝ) * sn n →
        |hessRem (S.D n) (S.noise n ω) δ| ≤ supR n ω) ∧
      IsBigOP1 S.P (fun n ω ↦
        supR n ω / (((S.peff n * Real.log (2 * (S.p n : ℝ)) / n) ^ (1 / 4 : ℝ) +
          Real.sqrt ((R n : ℝ) / n)) * (n : ℝ) * sn n ^ 2))) :
    Tendsto (epsLoc S R) atTop (𝓝 0) ∧
    ∃ (Wtilde : ∀ n, S.Ω n → V (S.p n)) (gS : ∀ n, S.Ω n → ℝ) (δstar : ∀ n, S.Ω n → V (S.p n)),
      (∀ n, 0 < n → HasLaw (gS n) (gaussianReal 0 1) (S.P n)) ∧
      (∀ n ω, δstar n ω ∈ diffSimplex (S.θt n) ∧
        ∀ x ∈ diffSimplex (S.θt n),
          qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) (δstar n ω) ≤
          qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) x) ∧
      IsBigOP1 S.P (fun n ω ↦ hNorm (Hn (S.D n)) (δstar n ω) / (Real.sqrt (n : ℝ) * sn n)) ∧
      IsBigOP1 S.P (fun n ω ↦
        hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω) / (epsLoc S R n * Real.sqrt (n : ℝ) * sn n)) ∧
      (∀ n, 0 < n → ∀ ω (ae : V (S.p n)),
        |⟪ae, S.δ n ω - δstar n ω⟫| ≤
          Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) ae) /
            (Real.sqrt (n : ℝ) * (S.D n).η * Real.sqrt (S.D n).σ2sq) *
              hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω)) :=
by
  have hp_pos (n) : 1 ≤ S.p n := le_trans (by decide : 1 ≤ 2) (hp_panel n)
  have hspec : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n, ∀ x : V n,
      c*‖x‖^2 ≤ ⟪x,op (S.D n).Sig x⟫ ∧ ⟪x,op (S.D n).Sig x⟫ ≤ C*‖x‖^2 :=
    ⟨c,C,(spec 0).c_pos,(spec 0).cC,fun n x ↦ ⟨(spec n).lo x,(spec n).up x⟩⟩
  have hpos (n : ℕ) (hn : 0 < n) : 0 < (n : ℝ)*(S.D n).η^2*(S.D n).σ2sq := by
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have hσ : 0 < (S.D n).σ2sq := div_pos ((mul_pos hp (spec n).c_pos).trans_le (spec n).trace_bounds.1) hp
    have hη : 0 < (S.D n).η := by rw [hηn n]; linarith
    positivity
  obtain ⟨K,hK,budget⟩ := score_budget_rate S R sn spec hp_panel hpe_pos fit hpeff_log hσtail hcs_pos hsn_lb
  have hδdet_rate := empirical_optimizer_rate S sn hsn_pos hpos R spec hp_pos hK budget
  exact thm_qp_coupling_localized steinW1 S η0 hη0 hηn hspec hp_pos hpe_pos R
    hpeff_log hR_n hσtail sn hsn_pos cs hcs_pos hsn_lb Ltilde hLtail
    Gperp Vn hVn_nn τperpSq hτperp_pos hperp_eq CV hCV hV_int hV_bd hG_inf
    mDim μw hμ_pos Xchi hX_meas hX_mean hX_var hX_m3 hX_int3 hX_int2 hX_int1 hX_indep
    hZ_noAtoms sdS C1 C2 C3 C4 hC1 hC2 hC3 hC4 hSdiff_int hSdiff_bd hσS_bd hsdS_bd hμ_ratio
    hδh_rate hδdet_rate hR_sup

-- ---- \ref{cor:cft-eiv} ----
-- > \begin{corollary}[Marginal prediction bounds with a Gaussian score]\label{cor:cft-eiv}
-- > Suppose the assumptions of \Cref{thm:qp-coupling} hold together with either (G) $p+R\ll n$, $\widehat{\mathcal D}(w)$ is the global set, and its tuning sequences satisfy \eqref{eq:cft-valid-global}, or (L) $\peff\log(2p)\ll n$ and $R\ll n$, $\widehat{\mathcal D}(w)$ is the localized set, and its tuning sequences satisfy \eqref{eq:cft-valid-local}. Let $\tilde W_n$ and $\delta^\star$ be as in part~1 of \Cref{thm:qp-coupling} under (G) and as in part~2 under (L). Fix $\alpha\in(0,1)$, write $B=b_e-a_e'\stheta$, and for $\sigma_\tau>0$ set
-- > \[
-- > d_{\mathrm{coup}}=\frac{D_a}{\sqrt n\,\eta\sigmatwo}\norm{\hdelta-\delta^\star}_{H_n}
-- > \qquad\text{and}\qquad
-- > \rho_{\mathrm{cross}}^2=
-- > \frac{\cov(e_{\mathrm{post}},W_n)\cov(W_n)^{-1}\cov(W_n,e_{\mathrm{post}})}
-- > {\sigma_\tau^2}.
-- > \]
-- > \begin{enumerate}
-- > \item Let $G'\sim N\{0,\cov(W_n)\}$ be independent of $(X,y)$. For $0<l<u<1$ let $q_{l,L_a}$ denote the conditional $l$-quantile of $L_a(G')$ given $(X,y)$ and $q_{u,U_a}$ the conditional $u$-quantile of $U_a(G')$. Then
-- > \[
-- > \P\big(q_{l,L_a}-d_{\mathrm{coup}}\le a_e'\hdelta\le q_{u,U_a}+d_{\mathrm{coup}}\big)\ge u-l-o(1).
-- > \]
-- > \item Assume $\sigma_e^2$ is bounded above and away from zero and
-- > \[
-- > \frac{D_a}{\sigmatwo}\sqrt{\frac{p}{n}}\left\{\sqrt{\frac{p+R}{n}}+\frac{\sigma_{R+1}(A)}{\sqrt{n}}\right\}\longrightarrow0
-- > \quad\text{under (G)},
-- > \qquad
-- > \varepsilon_n^{\mathrm{loc}}D_a s_n\ll\sigmatwo\sigma_\tau
-- > \quad\text{under (L)}.
-- > \]
-- > Assume further that either $\psi_{col}=0$, or $p\ll\sqrt n$ under (G), or $\eta>1$ with $n^{-1/2}\norm{A\stheta-b}\ll\sigma_\tau$ and conditions~1--3 of \Cref{prop:decoupling-krylov-relaxed}. Let $(G',Z')$ be a draw independent of $(X,y,x_e)$ from the joint Gaussian law of $(\tilde W_n,-e_{\mathrm{post}})$, and let $c_L$ and $c_U$ denote the conditional $\alpha/2$- and $(1-\alpha/2)$-quantiles of $L(G')+Z'$ and $U(G')+Z'$ given $(X,y,x_e)$. If $\limsup_{n\to\infty}\rho_{\mathrm{cross}}^2<1$, then
-- > \[
-- > \P\big(\tau+B\in[\hat\tau+c_L,\,\hat\tau+c_U]\big)\ge1-\alpha-o(1).
-- > \]
-- > The same bound holds with $G'$ and $Z'$ drawn independently from their respective marginals if $\rho_{\mathrm{cross}}^2\to0$.
-- > \item Under the assumptions of part~2 without any condition on $\rho_{\mathrm{cross}}^2$, for any $\alpha_1,\alpha_2>0$ with $\alpha_1+\alpha_2=\alpha$, let $q_{\alpha_1/2,L}$ and $q_{1-\alpha_1/2,U}$ denote the conditional $\alpha_1/2$- and $(1-\alpha_1/2)$-quantiles of $L(G')$ and $U(G')$ given $(X,y,x_e)$. Then
-- > \[
-- > \P\big(\tau+B\in[\hat\tau+q_{\alpha_1/2,L}-z_{1-\alpha_2/2}\sigma_\tau,\,\hat\tau+q_{1-\alpha_1/2,U}+z_{1-\alpha_2/2}\sigma_\tau]\big)\ge1-\alpha-o(1).
-- > \]
-- > \end{enumerate}
-- > \end{corollary}
-- Assumes: the QP coupling. Independent score and shock draws also use Gaussian KL and Pinsker.
/-- **Corollary `\ref{cor:cft-eiv}` Part 1**. Marginal signal coverage for quantiles at levels l and u. -/
theorem cftSignal
    (S : SCSeq) (η0 : ℝ) (hη0 : 1 ≤ η0) (hηn : ∀ n, (S.D n).η = η0)
    (hσ2 : ∀ n, 0 < n → 0 < (S.D n).σ2sq)
    -- Coupled Gaussian score `W̃_n` with law `μW n`, and Gaussian QP optimizer `δ^⋆`
    (μW : ∀ n, Measure (V (S.p n))) [∀ n, IsProbabilityMeasure (μW n)]
    (Wtilde : ∀ n, S.Ω n → V (S.p n))
    (hW_law : ∀ n, HasLaw (Wtilde n) (μW n) (S.P n))
    (δstar : ∀ n, S.Ω n → V (S.p n))
    (hstar_mem : ∀ n ω, δstar n ω ∈ diffSimplex (S.θt n))
    (hstar_min : ∀ n ω, ∀ x ∈ diffSimplex (S.θt n),
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) (δstar n ω) ≤
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) x)
    -- Measurability of the oracle ellipsoid functionals
    (hU_meas : ∀ n, Measurable (oracleUpper (Hn (S.D n)) (S.θt n) (S.D n).ae))
    (hL_meas : ∀ n, Measurable (oracleLower (Hn (S.D n)) (S.θt n) (S.D n).ae))
    -- Padding sequences `ω_n`, `γ_n` and high-probability event `ℰ_n`
    (ωn γn : ℕ → ℝ) (hγ0 : ∀ n, 0 ≤ γn n) (hγ1 : ∀ n, γn n < 1)
    (E : ∀ n, Set (S.Ω n))
    (hE_inf : ∀ n, ∀ ω ∈ E n, ∀ j : Fin (S.p n), |S.θh n ω j - S.θt n j| ≤ ωn n)
    (hE_EH : ∀ n, ∀ ω ∈ E n, ∀ δ : V (S.p n),
      |⟪δ, (Hhat (S.D n) (S.noise n ω) - Hn (S.D n)) δ⟫| ≤ γn n * ⟪δ, Hn (S.D n) δ⟫)
    (hE_prob : Tendsto (fun n ↦ (S.P n).real (E n)ᶜ) atTop (𝓝 0))
    {l u : ℝ} (hl : 0 < l) (hlu : l < u) (hu : u < 1) :
    let qU : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μW n) (padUpper (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae (ωn n) (γn n)) u
    let qL : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μW n) (padLower (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae (ωn n) (γn n)) l
    let rad : ∀ n, S.Ω n → ℝ := fun n ω ↦
      Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) (S.D n).ae) /
        (Real.sqrt (n : ℝ) * (S.D n).η * Real.sqrt (S.D n).σ2sq) *
          hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω)
    -- Finite-sample coverage bounds with `P(ℰ_nᶜ) → 0`
    (∀ n, 0 < n → u-l-2*(S.P n).real (E n)ᶜ ≤
      (S.P n).real {ω | qL n ω - rad n ω ≤ ⟪(S.D n).ae, S.δ n ω⟫ ∧
        ⟪(S.D n).ae, S.δ n ω⟫ ≤ qU n ω + rad n ω}) ∧
    Tendsto (fun n ↦ 2*(S.P n).real (E n)ᶜ) atTop (𝓝 0) :=
  signal_interval S η0 hη0 hηn hσ2 μW Wtilde hW_law δstar hstar_mem hstar_min hU_meas hL_meas ωn γn hγ0 hγ1 E hE_inf hE_EH hE_prob hl hlu hu

/-- Part 2, with the joint score and post-treatment draw. -/
theorem cftJoint
    (S : SCSeq) (η0 : ℝ) (hη0 : 1 ≤ η0) (hηn : ∀ n, (S.D n).η = η0)
    (hσ2 : ∀ n, 0 < n → 0 < (S.D n).σ2sq)
    (μ : ∀ n, Measure (V (S.p n) × ℝ)) [∀ n, IsProbabilityMeasure (μ n)]
    (Wtilde : ∀ n, S.Ω n → V (S.p n))
    (hjoint_law : ∀ n, HasLaw
      (fun ω ↦ (Wtilde n ω, -((S.noise n ω).nue - ⟪(S.noise n ω).epse, S.θt n⟫)))
      (μ n) (S.P n))
    (δstar : ∀ n, S.Ω n → V (S.p n))
    (hstar_mem : ∀ n ω, δstar n ω ∈ diffSimplex (S.θt n))
    (hstar_min : ∀ n ω, ∀ x ∈ diffSimplex (S.θt n),
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) (δstar n ω) ≤
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) x)
    (hU_meas : ∀ n, Measurable (oracleUpper (Hn (S.D n)) (S.θt n) (S.D n).ae))
    (hL_meas : ∀ n, Measurable (oracleLower (Hn (S.D n)) (S.θt n) (S.D n).ae))
    -- Padding event `ℰ_n` with `P(ℰ_nᶜ) → 0`
    (ωn γn : ℕ → ℝ) (hγ0 : ∀ n, 0 ≤ γn n) (hγ1 : ∀ n, γn n < 1)
    (E : ∀ n, Set (S.Ω n))
    (hE_inf : ∀ n, ∀ ω ∈ E n, ∀ j : Fin (S.p n), |S.θh n ω j - S.θt n j| ≤ ωn n)
    (hE_EH : ∀ n, ∀ ω ∈ E n, ∀ δ : V (S.p n),
      |⟪δ, (Hhat (S.D n) (S.noise n ω) - Hn (S.D n)) δ⟫| ≤ γn n * ⟪δ, Hn (S.D n) δ⟫)
    (hE_prob : Tendsto (fun n ↦ (S.P n).real (E n)ᶜ) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let cU : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μ n)
        (fun wz ↦ padUpper (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae (ωn n) (γn n) wz.1 + wz.2)
        (1 - α / 2)
    let cL : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μ n)
        (fun wz ↦ padLower (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae (ωn n) (γn n) wz.1 + wz.2)
        (α / 2)
    let rCoup : ∀ n, S.Ω n → ℝ := fun n ω ↦
      Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) (S.D n).ae) /
        (Real.sqrt (n : ℝ) * (S.D n).η * Real.sqrt (S.D n).σ2sq) *
          hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω) +
        |⟪(S.noise n ω).epse, S.δ n ω⟫|
    let err : ℕ → ℝ := fun n ↦
      2 * (S.P n).real (E n)ᶜ
    (∀ n, 0 < n →
      1 - α - err n ≤
        (S.P n).real {ω |
          (S.noise n ω).τhat (S.D n) (S.θh n ω) + cL n ω - rCoup n ω ≤
            (S.D n).τ + ((S.D n).be - ⟪(S.D n).ae, S.θt n⟫) ∧
          (S.D n).τ + ((S.D n).be - ⟪(S.D n).ae, S.θt n⟫) ≤
            (S.noise n ω).τhat (S.D n) (S.θh n ω) + cU n ω + rCoup n ω}) ∧
    Tendsto err atTop (𝓝 0) :=
  joint_prediction S η0 hη0 hηn hσ2 μ Wtilde hjoint_law δstar hstar_mem hstar_min hU_meas hL_meas ωn γn hγ0 hγ1 E hE_inf hE_EH hE_prob hα0 hα1

/-- **Corollary `\ref{cor:cft-eiv}` Part 2**: convolved prediction interval under EIV
(no Bonferroni split, no beta-min). -/
theorem cftIndependent
    (S : SCSeq) (η0 : ℝ) (hη0 : 1 ≤ η0) (hηn : ∀ n, (S.D n).η = η0)
    (hσ2 : ∀ n, 0 < n → 0 < (S.D n).σ2sq)
    (hστ : ∀ n, 0 < S.στ n)
    (M : ∀ n, V (S.p n) →L[ℝ] V (S.p n))
    (αvec : ∀ n, V (S.p n))
    (hα_lt : ∀ n, ‖αvec n‖ ^ 2 < S.στ n ^ 2)
    (hρ_zero : Tendsto (fun n ↦ ‖αvec n‖ ^ 2 / S.στ n ^ 2) atTop (𝓝 0))
    (Wtilde : ∀ n, S.Ω n → V (S.p n))
    (hjoint_law : ∀ n, HasLaw
      (fun ω ↦ (Wtilde n ω, -((S.noise n ω).nue - ⟪(S.noise n ω).epse, S.θt n⟫)))
      (jointGaussLaw (M n) (αvec n) (S.στ n ^ 2)) (S.P n))
    (δstar : ∀ n, S.Ω n → V (S.p n))
    (hstar_mem : ∀ n ω, δstar n ω ∈ diffSimplex (S.θt n))
    (hstar_min : ∀ n ω, ∀ x ∈ diffSimplex (S.θt n),
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) (δstar n ω) ≤
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) x)
    (hU_meas : ∀ n, Measurable (oracleUpper (Hn (S.D n)) (S.θt n) (S.D n).ae))
    (hL_meas : ∀ n, Measurable (oracleLower (Hn (S.D n)) (S.θt n) (S.D n).ae))
    (ωn γn : ℕ → ℝ) (hγ0 : ∀ n, 0 ≤ γn n) (hγ1 : ∀ n, γn n < 1)
    (E : ∀ n, Set (S.Ω n))
    (hE_inf : ∀ n, ∀ ω ∈ E n, ∀ j : Fin (S.p n), |S.θh n ω j - S.θt n j| ≤ ωn n)
    (hE_EH : ∀ n, ∀ ω ∈ E n, ∀ δ : V (S.p n),
      |⟪δ, (Hhat (S.D n) (S.noise n ω) - Hn (S.D n)) δ⟫| ≤ γn n * ⟪δ, Hn (S.D n) δ⟫)
    (hE_prob : Tendsto (fun n ↦ (S.P n).real (E n)ᶜ) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let μProd : ∀ n, Measure (V (S.p n) × ℝ) := fun n ↦ indepGaussProduct (M n) (S.στ n ^ 2)
    let cU : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μProd n)
        (fun wz ↦ padUpper (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae (ωn n) (γn n) wz.1 + wz.2)
        (1 - α / 2)
    let cL : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μProd n)
        (fun wz ↦ padLower (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae (ωn n) (γn n) wz.1 + wz.2)
        (α / 2)
    let rCoup : ∀ n, S.Ω n → ℝ := fun n ω ↦
      Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) (S.D n).ae) /
        (Real.sqrt (n : ℝ) * (S.D n).η * Real.sqrt (S.D n).σ2sq) *
          hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω) +
        |⟪(S.noise n ω).epse, S.δ n ω⟫|
    let err : ℕ → ℝ := fun n ↦
      2 * (S.P n).real (E n)ᶜ +
        2 * Real.sqrt (-(1 / 2 : ℝ) * Real.log (1 - ‖αvec n‖ ^ 2 / S.στ n ^ 2))
    (∀ n, 0 < n →
      1 - α - err n ≤
        (S.P n).real {ω |
          (S.noise n ω).τhat (S.D n) (S.θh n ω) + cL n ω - rCoup n ω ≤
            (S.D n).τ + ((S.D n).be - ⟪(S.D n).ae, S.θt n⟫) ∧
          (S.D n).τ + ((S.D n).be - ⟪(S.D n).ae, S.θt n⟫) ≤
            (S.noise n ω).τhat (S.D n) (S.θh n ω) + cU n ω + rCoup n ω}) ∧
    Tendsto err atTop (𝓝 0) :=
  independent_prediction gaussianKLPinsker S η0 hη0 hηn hσ2 hστ M αvec hα_lt hρ_zero
    Wtilde hjoint_law δstar hstar_mem hstar_min hU_meas hL_meas
    ωn γn hγ0 hγ1 E hE_inf hE_EH hE_prob hα0 hα1

/-- **Corollary `\ref{cor:cft-eiv}` Part 1 (localized)**. Marginal signal coverage for the localized feasible set. -/
theorem cftSignalLocalized
    (S : SCSeq) (η0 : ℝ) (hη0 : 1 ≤ η0) (hηn : ∀ n, (S.D n).η = η0)
    (hσ2 : ∀ n, 0 < n → 0 < (S.D n).σ2sq)
    (μW : ∀ n, Measure (V (S.p n))) [∀ n, IsProbabilityMeasure (μW n)]
    (Wtilde : ∀ n, S.Ω n → V (S.p n))
    (hW_law : ∀ n, HasLaw (Wtilde n) (μW n) (S.P n))
    (δstar : ∀ n, S.Ω n → V (S.p n))
    (hstar_min : ∀ n ω, ∀ x ∈ diffSimplex (S.θt n),
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) (δstar n ω) ≤
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) x)
    (stilde rtilde ωn τn : ℕ → ℝ)
    (hst_nn : ∀ n, 0 ≤ stilde n) (hrt_nn : ∀ n, 0 ≤ rtilde n)
    (hU_meas : ∀ n, Measurable (oracleUpperLoc (S.D n) (S.θt n) (S.D n).ae (stilde n) (rtilde n)))
    (hL_meas : ∀ n, Measurable (oracleLowerLoc (S.D n) (S.θt n) (S.D n).ae (stilde n) (rtilde n)))
    (Eloc Estar : ∀ n, Set (S.Ω n))
    (hEloc_inf : ∀ n, ∀ ω ∈ Eloc n, ∀ j : Fin (S.p n), |S.θh n ω j - S.θt n j| ≤ ωn n)
    (hEloc_R : ∀ n, ∀ ω ∈ Eloc n, ∀ δ ∈ locSlice (S.D n) (S.θt n) (stilde n) (rtilde n),
      |⟪δ, (Hhat (S.D n) (S.noise n ω) - Hn (S.D n)) δ⟫| ≤ τn n)
    (hEstar : ∀ n, ∀ ω ∈ Estar n, δstar n ω ∈ locSlice (S.D n) (S.θt n) (stilde n) (rtilde n))
    (hEloc_prob : Tendsto (fun n ↦ (S.P n).real (Eloc n)ᶜ) atTop (𝓝 0))
    (hEstar_prob : Tendsto (fun n ↦ (S.P n).real (Estar n)ᶜ) atTop (𝓝 0))
    {l u : ℝ} (hl : 0 < l) (hlu : l < u) (hu : u < 1) :
    let qU : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μW n)
        (padUpperLoc (S.D n) (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae (ωn n) (stilde n) (τn n))
        u
    let qL : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μW n)
        (padLowerLoc (S.D n) (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae (ωn n) (stilde n) (τn n))
        l
    let rad : ∀ n, S.Ω n → ℝ := fun n ω ↦
      Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) (S.D n).ae) /
        (Real.sqrt (n : ℝ) * (S.D n).η * Real.sqrt (S.D n).σ2sq) *
          hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω)
    (∀ n, 0 < n → u-l-2*((S.P n).real (Eloc n)ᶜ + (S.P n).real (Estar n)ᶜ) ≤
      (S.P n).real {ω | qL n ω - rad n ω ≤ ⟪(S.D n).ae, S.δ n ω⟫ ∧
        ⟪(S.D n).ae, S.δ n ω⟫ ≤ qU n ω + rad n ω}) ∧
    Tendsto (fun n ↦ 2*((S.P n).real (Eloc n)ᶜ + (S.P n).real (Estar n)ᶜ)) atTop (𝓝 0) :=
  signal_interval_localized S η0 hη0 hηn hσ2 μW Wtilde hW_law δstar hstar_min stilde rtilde ωn τn hst_nn hrt_nn hU_meas hL_meas Eloc Estar hEloc_inf hEloc_R hEstar hEloc_prob hEstar_prob hl hlu hu

/-- Part 2, with the joint score and post-treatment draw. -/
theorem cftJointLocalized
    (S : SCSeq) (η0 : ℝ) (hη0 : 1 ≤ η0) (hηn : ∀ n, (S.D n).η = η0)
    (hσ2 : ∀ n, 0 < n → 0 < (S.D n).σ2sq)
    (μ : ∀ n, Measure (V (S.p n) × ℝ)) [∀ n, IsProbabilityMeasure (μ n)]
    (Wtilde : ∀ n, S.Ω n → V (S.p n))
    (hjoint_law : ∀ n, HasLaw
      (fun ω ↦ (Wtilde n ω, -((S.noise n ω).nue - ⟪(S.noise n ω).epse, S.θt n⟫)))
      (μ n) (S.P n))
    (δstar : ∀ n, S.Ω n → V (S.p n))
    (hstar_min : ∀ n ω, ∀ x ∈ diffSimplex (S.θt n),
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) (δstar n ω) ≤
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) x)
    (stilde rtilde ωn τn : ℕ → ℝ)
    (hst_nn : ∀ n, 0 ≤ stilde n) (hrt_nn : ∀ n, 0 ≤ rtilde n)
    (hU_meas : ∀ n, Measurable (oracleUpperLoc (S.D n) (S.θt n) (S.D n).ae (stilde n) (rtilde n)))
    (hL_meas : ∀ n, Measurable (oracleLowerLoc (S.D n) (S.θt n) (S.D n).ae (stilde n) (rtilde n)))
    (Eloc Estar : ∀ n, Set (S.Ω n))
    (hEloc_inf : ∀ n, ∀ ω ∈ Eloc n, ∀ j : Fin (S.p n), |S.θh n ω j - S.θt n j| ≤ ωn n)
    (hEloc_R : ∀ n, ∀ ω ∈ Eloc n, ∀ δ ∈ locSlice (S.D n) (S.θt n) (stilde n) (rtilde n),
      |⟪δ, (Hhat (S.D n) (S.noise n ω) - Hn (S.D n)) δ⟫| ≤ τn n)
    (hEstar : ∀ n, ∀ ω ∈ Estar n, δstar n ω ∈ locSlice (S.D n) (S.θt n) (stilde n) (rtilde n))
    (hEloc_prob : Tendsto (fun n ↦ (S.P n).real (Eloc n)ᶜ) atTop (𝓝 0))
    (hEstar_prob : Tendsto (fun n ↦ (S.P n).real (Estar n)ᶜ) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let cU : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μ n)
        (fun wz ↦ padUpperLoc (S.D n) (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae
          (ωn n) (stilde n) (τn n) wz.1 + wz.2)
        (1 - α / 2)
    let cL : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μ n)
        (fun wz ↦ padLowerLoc (S.D n) (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae
          (ωn n) (stilde n) (τn n) wz.1 + wz.2)
        (α / 2)
    let rCoup : ∀ n, S.Ω n → ℝ := fun n ω ↦
      Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) (S.D n).ae) /
        (Real.sqrt (n : ℝ) * (S.D n).η * Real.sqrt (S.D n).σ2sq) *
          hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω) +
        |⟪(S.noise n ω).epse, S.δ n ω⟫|
    let err : ℕ → ℝ := fun n ↦
      2 * ((S.P n).real (Eloc n)ᶜ + (S.P n).real (Estar n)ᶜ)
    (∀ n, 0 < n →
      1 - α - err n ≤
        (S.P n).real {ω |
          (S.noise n ω).τhat (S.D n) (S.θh n ω) + cL n ω - rCoup n ω ≤
            (S.D n).τ + ((S.D n).be - ⟪(S.D n).ae, S.θt n⟫) ∧
          (S.D n).τ + ((S.D n).be - ⟪(S.D n).ae, S.θt n⟫) ≤
            (S.noise n ω).τhat (S.D n) (S.θh n ω) + cU n ω + rCoup n ω}) ∧
    Tendsto err atTop (𝓝 0) :=
  joint_prediction_localized S η0 hη0 hηn hσ2 μ Wtilde hjoint_law δstar hstar_min stilde rtilde ωn τn hst_nn hrt_nn hU_meas hL_meas
    Eloc Estar hEloc_inf hEloc_R hEstar hEloc_prob hEstar_prob hα0 hα1

/-- **Corollary `\ref{cor:cft-eiv}` Part 2 (localized `p ≫ n` regime)**: convolved prediction
interval under EIV (no Bonferroni split, no beta-min, `p ≫ n` allowed). -/
theorem cftIndependentLocalized
    (S : SCSeq) (η0 : ℝ) (hη0 : 1 ≤ η0) (hηn : ∀ n, (S.D n).η = η0)
    (hσ2 : ∀ n, 0 < n → 0 < (S.D n).σ2sq)
    (hστ : ∀ n, 0 < S.στ n)
    (M : ∀ n, V (S.p n) →L[ℝ] V (S.p n))
    (αvec : ∀ n, V (S.p n))
    (hα_lt : ∀ n, ‖αvec n‖ ^ 2 < S.στ n ^ 2)
    (hρ_zero : Tendsto (fun n ↦ ‖αvec n‖ ^ 2 / S.στ n ^ 2) atTop (𝓝 0))
    (Wtilde : ∀ n, S.Ω n → V (S.p n))
    (hjoint_law : ∀ n, HasLaw
      (fun ω ↦ (Wtilde n ω, -((S.noise n ω).nue - ⟪(S.noise n ω).epse, S.θt n⟫)))
      (jointGaussLaw (M n) (αvec n) (S.στ n ^ 2)) (S.P n))
    (δstar : ∀ n, S.Ω n → V (S.p n))
    (hstar_min : ∀ n ω, ∀ x ∈ diffSimplex (S.θt n),
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) (δstar n ω) ≤
      qpObj (Hn (S.D n)) (gpop (S.D n) (S.θt n)) (Wtilde n ω) x)
    (stilde rtilde ωn τn : ℕ → ℝ)
    (hst_nn : ∀ n, 0 ≤ stilde n) (hrt_nn : ∀ n, 0 ≤ rtilde n)
    (hU_meas : ∀ n, Measurable (oracleUpperLoc (S.D n) (S.θt n) (S.D n).ae (stilde n) (rtilde n)))
    (hL_meas : ∀ n, Measurable (oracleLowerLoc (S.D n) (S.θt n) (S.D n).ae (stilde n) (rtilde n)))
    (Eloc Estar : ∀ n, Set (S.Ω n))
    (hEloc_inf : ∀ n, ∀ ω ∈ Eloc n, ∀ j : Fin (S.p n), |S.θh n ω j - S.θt n j| ≤ ωn n)
    (hEloc_R : ∀ n, ∀ ω ∈ Eloc n, ∀ δ ∈ locSlice (S.D n) (S.θt n) (stilde n) (rtilde n),
      |⟪δ, (Hhat (S.D n) (S.noise n ω) - Hn (S.D n)) δ⟫| ≤ τn n)
    (hEstar : ∀ n, ∀ ω ∈ Estar n, δstar n ω ∈ locSlice (S.D n) (S.θt n) (stilde n) (rtilde n))
    (hEloc_prob : Tendsto (fun n ↦ (S.P n).real (Eloc n)ᶜ) atTop (𝓝 0))
    (hEstar_prob : Tendsto (fun n ↦ (S.P n).real (Estar n)ᶜ) atTop (𝓝 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let μProd : ∀ n, Measure (V (S.p n) × ℝ) := fun n ↦ indepGaussProduct (M n) (S.στ n ^ 2)
    let cU : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μProd n)
        (fun wz ↦ padUpperLoc (S.D n) (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae
          (ωn n) (stilde n) (τn n) wz.1 + wz.2)
        (1 - α / 2)
    let cL : ∀ n, S.Ω n → ℝ := fun n ω ↦
      quantileOf (μProd n)
        (fun wz ↦ padLowerLoc (S.D n) (Hhat (S.D n) (S.noise n ω)) (S.θh n ω) (S.D n).ae
          (ωn n) (stilde n) (τn n) wz.1 + wz.2)
        (α / 2)
    let rCoup : ∀ n, S.Ω n → ℝ := fun n ω ↦
      Real.sqrt (DaSqAt (S.D n).A ((n : ℝ) * (S.D n).η ^ 2 * (S.D n).σ2sq) (S.D n).ae) /
        (Real.sqrt (n : ℝ) * (S.D n).η * Real.sqrt (S.D n).σ2sq) *
          hNorm (Hn (S.D n)) (S.δ n ω - δstar n ω) +
        |⟪(S.noise n ω).epse, S.δ n ω⟫|
    let err : ℕ → ℝ := fun n ↦
      2 * ((S.P n).real (Eloc n)ᶜ + (S.P n).real (Estar n)ᶜ) +
        2 * Real.sqrt (-(1 / 2 : ℝ) * Real.log (1 - ‖αvec n‖ ^ 2 / S.στ n ^ 2))
    (∀ n, 0 < n →
      1 - α - err n ≤
        (S.P n).real {ω |
          (S.noise n ω).τhat (S.D n) (S.θh n ω) + cL n ω - rCoup n ω ≤
            (S.D n).τ + ((S.D n).be - ⟪(S.D n).ae, S.θt n⟫) ∧
          (S.D n).τ + ((S.D n).be - ⟪(S.D n).ae, S.θt n⟫) ≤
            (S.noise n ω).τhat (S.D n) (S.θh n ω) + cU n ω + rCoup n ω}) ∧
    Tendsto err atTop (𝓝 0) :=
  independent_prediction_localized gaussianKLPinsker S η0 hη0 hηn hσ2 hστ M αvec hα_lt hρ_zero
    Wtilde hjoint_law δstar hstar_min stilde rtilde ωn τn hst_nn hrt_nn
    hU_meas hL_meas Eloc Estar hEloc_inf hEloc_R hEstar hEloc_prob hEstar_prob hα0 hα1


/-- **Corollary `\ref{cor:cft-eiv}` Parts 2–3 (Gaussian-smoothed endpoint removal of `r_coup`)**:
un-inflated prediction interval `[τ̂ + c_L, τ̂ + c_U]` covering `τ + B` without `r_coup` under
Lipschitz continuity of the smoothed oracle distribution functions. -/
theorem cftSmoothedCoverage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {αType : Type*} [MeasurableSpace αType]
    (μOracle μSim : Measure αType) [IsProbabilityMeasure μOracle] [IsProbabilityMeasure μSim]
    (Zoracle : Ω → αType) (hZ_law : HasLaw Zoracle μOracle P)
    (fL fU : αType → ℝ) (hfL_m : Measurable fL) (hfU_m : Measurable fU)
    (target τhat cL cU : Ω → ℝ)
    {α δq ηn ξn tv Klip : ℝ}
    (hη0 : 0 ≤ ηn) (hξ0 : 0 ≤ ξn)
    (hq_lo : 0 < α / 2 + δq) (hq_hi : α / 2 + δq < 1)
    (hq_u_lo : 0 < 1 - α / 2 - δq) (hq_u_hi : 1 - α / 2 - δq < 1)
    (hlaw_tv : ∀ B : Set αType, MeasurableSet B → |μOracle.real B - μSim.real B| ≤ tv)
    (hlipU : ∀ a b : ℝ, a ≤ b → cdfOf μSim fU b - cdfOf μSim fU a ≤ Klip * (b - a))
    (hlipL : ∀ a b : ℝ, a ≤ b → cdfOf μSim fL b - cdfOf μSim fL a ≤ Klip * (b - a))
    (Egood Ecoup : Set Ω)
    (hgood_U : ∀ ω ∈ Egood, quantileOf μSim fU (1 - α / 2 - δq) - ηn ≤ cU ω)
    (hgood_L : ∀ ω ∈ Egood, cL ω ≤ quantileOf μSim fL (α / 2 + δq) + ηn)
    (hcoup : ∀ ω ∈ Ecoup,
      fL (Zoracle ω) - ξn ≤ target ω - τhat ω ∧ target ω - τhat ω ≤ fU (Zoracle ω) + ξn) :
    1 - α - 2 * δq - 2 * Klip * (ηn + ξn) - 2 * tv - P.real Egoodᶜ - P.real Ecoupᶜ ≤
      P.real {ω : Ω | τhat ω + cL ω ≤ target ω ∧ target ω ≤ τhat ω + cU ω} :=
  cft_smoothed_interval P μOracle μSim Zoracle hZ_law fL fU hfL_m hfU_m target τhat cL cU
    hη0 hξ0 hq_lo hq_hi hq_u_lo hq_u_hi hlaw_tv hlipU hlipL Egood Ecoup
    hgood_U hgood_L hcoup

-- ---- \ref{prop:cft-feasible} ----
-- > \begin{proposition}[Nested KKT-screened feasible prediction intervals]
-- > \label{prop:cft-feasible}
-- > Fix $\alpha\in(0,1)$, $\alpha_1,\alpha_2>0$ with $\alpha_1+\alpha_2=\alpha$, and deterministic $\omega_n\ge0$, and write $B=b_e-a_e'\stheta$ and $a_{\max}=\max_{1\le j\le p}\norm{A_{\cdot j}}$.
-- > \begin{enumerate}
-- > \item For every realization of $(X,y,x_e)$ and every $0\le\kappa_1\le\kappa_2\le\infty$, we have $\widehat{\mathcal D}(\kappa_1;w)\subseteq\widehat{\mathcal D}(\kappa_2;w)$ for all $w\in\R^p$,
-- > \[
-- > \mathcal I(0)\subseteq\mathcal I(\kappa_1)\subseteq\mathcal I(\kappa_2)\subseteq\mathcal I(\infty),
-- > \qquad\text{and}\qquad
-- > \mathcal I_{\mathrm{Bonf}}(0)\subseteq\mathcal I_{\mathrm{Bonf}}(\kappa_1)\subseteq\mathcal I_{\mathrm{Bonf}}(\kappa_2)\subseteq\mathcal I_{\mathrm{Bonf}}(\infty).
-- > \]
-- > Also $\operatorname{supp}(\htheta)\subseteq\widehat S(0)$. Writing $s_0=\abs{\widehat S(0)}$ and $0<\hat\mu_{(s_0+1)}\le\cdots\le\hat\mu_{(p)}$ for the sorted positive sample slacks when $s_0<p$, the paths $\kappa\mapsto\mathcal I(\kappa)$ and $\kappa\mapsto\mathcal I_{\mathrm{Bonf}}(\kappa)$ are step functions constant between consecutive distinct values of $\hat\mu_{(k)}$, taking at most $p-\abs{\operatorname{supp}(\htheta)}+1$ values on $[0,\infty]$.
-- > \item Every sample satisfies $\norm{\hat\mu-\mu_{\mathrm{pop}}}_\infty\le2\norm{\hat g-g_{\mathrm{pop}}}_\infty$. For any coupled Gaussian-QP minimizer $\delta^\star$ as in \Cref{thm:qp-coupling}, every donor $j$ with $\stheta_j=0$ and $\mu_{\mathrm{pop},j}>\norm{e_j-\stheta}_{H_n}\norm{\delta^\star}_{H_n}+2\norm{\tilde W_n}_\infty$ satisfies $\stheta_j+\delta^\star_j=\delta^\star_j=0$. Under the assumptions of \Cref{thm:qp-coupling} with $\peff\log(2p)\ll n$ and $R\ll n$, any threshold sequence $\kappa_n\in(0,\infty]$ that is either $\infty$ or satisfies $\kappa_n\gg(a_{\max}+\sqrt n\,\eta\sigmainf)\sqrt n\,s_n$ obeys
-- > \[
-- > \P\Big(S_{\mathrm{det}}^-(\kappa_n)\subseteq\widehat S(\kappa_n)\subseteq S_{\mathrm{det}}^+(\kappa_n)
-- > \ \text{and}\ 
-- > \stheta_j=\htheta_j=\delta^\star_j=0\ \text{for all }j\notin S_{\mathrm{det}}^-(\kappa_n)\Big)\longrightarrow1.
-- > \]
-- > \item Suppose the assumptions of \Cref{thm:qp-coupling} hold together with $\sigma_e^2$ bounded above and away from zero, $n^{-1/2}\norm{A\stheta-b}\ll\sigma_\tau$, $\peff\norm{\widehat\Omega-\Omega_0}=o_P(1)$, $\hat\sigma_\tau/\sigma_\tau\to_P1$, and $0\le\hat\gamma_0=o_P(n/\peff)$. Let $\kappa_n\in(0,\infty]$ satisfy either $\kappa_n=\infty$ with $p+R\ll n$, or $\peff\log(2p)\ll n$, $\kappa_n\gg(a_{\max}+\sqrt n\,\eta\sigmainf)\sqrt n\,s_n$, and $\abs{S_{\mathrm{det}}^+(\kappa_n)}+R\ll n$. Write $S^-=S_{\mathrm{det}}^-(\kappa_n)$, $S^+=S_{\mathrm{det}}^+(\kappa_n)$, and $D_{a,S^+}^2=a_{e,S^+}'\{I_{\abs{S^+}}+(n\eta^2\sigmatwo^2)^{-1}A_{S^+}'A_{S^+}\}^{-1}a_{e,S^+}$. Assume $\omega_n\gg\sqrt{\abs{S^-}/(n\,\peff)}$, $D_{a,S^+}\lesssim\sigmatwo\sqrt{n/\abs{S^+}}$, and either $\psi_{col}=0$, or $\abs{S^-}\ll\sqrt n$, or $\eta>1$ with conditions~1--3 of \Cref{prop:decoupling-krylov-relaxed}. Then
-- > \[
-- > \P\big(\tau+B\in\mathcal I_{\mathrm{Bonf}}(\kappa)\ \text{for all }\kappa\in[\kappa_n,\infty]\big)
-- > =\P\big(\tau+B\in\mathcal I_{\mathrm{Bonf}}(\kappa_n)\big)\ge1-\alpha-o(1).
-- > \]
-- > If $\rho_{\mathrm{cross}}^2\to0$, then
-- > \[
-- > \P\big(\tau+B\in\mathcal I(\kappa)\ \text{for all }\kappa\in[\kappa_n,\infty]\big)
-- > =\P\big(\tau+B\in\mathcal I(\kappa_n)\big)\ge1-\alpha-o(1).
-- > \]
-- > Setting $\kappa_n=\infty$ recovers the unscreened plug-in intervals $\mathcal I(\infty)$ and $\mathcal I_{\mathrm{Bonf}}(\infty)$ under $p+R\ll n$.
-- > \end{enumerate}
-- > \end{proposition}
-- Assumes: zero borrowed premises for the deterministic KKT slack Lipschitz bound, sandwich,
-- boundary superefficiency of `δ^⋆`, draw-by-draw nesting, ray-shrinkage `γ = 0` feasibility,
-- and simultaneous-to-pointwise path equivalence; Gaussian-smoothed coverage uses `cftSmoothedCoverage`.
/-- **Proposition `\ref{prop:cft-feasible}` Part 1**: deterministic draw-by-draw ordering of the
uninflated (`γ = 0`) KKT-screened CFT extrema across `S₁ ⊆ S₂`. -/
theorem screenedCFTNesting {p : ℕ} {Hhat : V p →L[ℝ] V p} {chat : ℝ} (hchat : 0 < chat)
    (hpd : ∀ v : V p, chat * ‖v‖ ^ 2 ≤ ⟪v, Hhat v⟫)
    {θh : V p} (hθh : ∀ j : Fin p, 0 ≤ θh j) (xe : V p) {ω : ℝ} (hω : 0 ≤ ω)
    {S₁ S₂ : Set (Fin p)} (hS : S₁ ⊆ S₂) (w : V p) :
    screenedUpper Hhat θh xe ω S₁ w ≤ screenedUpper Hhat θh xe ω S₂ w ∧
    screenedLower Hhat θh xe ω S₂ w ≤ screenedLower Hhat θh xe ω S₁ w :=
  screenedExtrema_mono hchat hpd hθh xe hω hS w

/-- **Proposition `\ref{prop:cft-feasible}` Part 2 (Lipschitz KKT slacks)**:
`‖μ̂ - μ_pop‖_∞ ≤ 2 ‖ĝ - g_pop‖_∞`. -/
theorem kktSlackLip {p : ℕ} (hp : 1 ≤ p) (g₁ g₂ : V p) (j : Fin p) :
    |kktSlack hp g₁ j - kktSlack hp g₂ j| ≤
      2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun l ↦ |g₁ l - g₂ l|) :=
  kktSlack_lip hp g₁ g₂ j

/-- **Proposition `\ref{prop:cft-feasible}` Part 2 (KKT sandwich)**:
`‖μ̂ - μ_pop‖_∞ < κ / 2` implies `S_det⁻(κ) ⊆ Ŝ(κ) ⊆ S_det⁺(κ)`. -/
theorem kktSandwichTheorem {p : ℕ} (μhat μpop : Fin p → ℝ) {κ : ℝ}
    (herr : ∀ j : Fin p, |μhat j - μpop j| < κ / 2) :
    ({j : Fin p | μpop j ≤ κ / 2} ⊆ {j : Fin p | μhat j ≤ κ}) ∧
    ({j : Fin p | μhat j ≤ κ} ⊆ {j : Fin p | μpop j ≤ (3 / 2) * κ}) :=
  kktSandwich μhat μpop herr

/-- **Proposition `\ref{prop:cft-feasible}` Part 2 (boundary superefficiency of `δ^⋆`)**:
every boundary donor `θ̃_j = 0` whose population KKT slack exceeds the coupled curvature and score
fluctuation satisfies `δ^⋆_j = 0`. -/
theorem kktBoundarySuperefficiency {p : ℕ} (hp : 1 ≤ p)
    {H : V p →L[ℝ] V p} {c : ℝ} (hH : IsSymmPD H c)
    {θt g W δstar : V p} (hθt : θt ∈ simplex p)
    (hg_min : ∀ x ∈ simplex p, ⟪g, θt⟫ ≤ ⟪g, x⟫)
    (hstar_mem : δstar ∈ diffSimplex θt)
    (hstar_min : ∀ x ∈ diffSimplex θt, qpObj H g W δstar ≤ qpObj H g W x)
    (j : Fin p) (hθt_j : θt j = 0)
    (hgap : hNorm H (EuclideanSpace.single j 1 - θt) * hNorm H δstar +
        2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun l ↦ |W l|) <
      kktSlack hp g j) :
    δstar j = 0 :=
  kktBoundarySupereff hp hH hθt hg_min hstar_mem hstar_min j hθt_j hgap

/-- **Proposition `\ref{prop:cft-feasible}` Part 3 (ray-shrinkage `γ = 0` feasibility)**:
shrinking `u₀ ∈ D₀⁻(G)` to `(1 - δ) u₀` yields uninflated (`γ = 0`) membership in `D̂(κ_n; G̃)`. -/
theorem screenedRayShrinkage {p : ℕ} {H Hhat : V p →L[ℝ] V p} {c : ℝ} (hH : IsSymmPD H c)
    {θh θt : V p} (hθt : θt ∈ simplex p) (hθh : ∀ j : Fin p, 0 ≤ θh j)
    {ω : ℝ} (hω : 0 ≤ ω) (hinf : ∀ j : Fin p, |θh j - θt j| ≤ ω)
    {S : Set (Fin p)} {u₀ G Gtilde : V p}
    (hu₀_mem : u₀ ∈ diffSimplex θt) (hu₀_supp : ∀ j : Fin p, j ∉ S → u₀ j = 0)
    (hu₀_ell : ⟪u₀, H u₀⟫ + 2 * ⟪G, u₀⟫ ≤ 0)
    {EH δ dualErr : ℝ} (hEH0 : 0 ≤ EH) (hδ_lo : 2 * EH ≤ δ) (hδ1 : δ ≤ 1)
    (hRn : |⟪u₀, (Hhat - H) u₀⟫| ≤ EH * ⟪u₀, H u₀⟫)
    (hG_diff : |⟪Gtilde - G, u₀⟫| ≤ dualErr * hNorm H u₀)
    (hlarge : 4 * dualErr ≤ δ * hNorm H u₀) :
    ((1 - δ) • u₀) ∈ screenedPadSimplex θh ω S ∧
    ⟪(1 - δ) • u₀, Hhat ((1 - δ) • u₀)⟫ + 2 * ⟪Gtilde, (1 - δ) • u₀⟫ ≤ 0 :=
  screened_ray_shrinkage hH hθt hθh hω hinf hu₀_mem hu₀_supp hu₀_ell hEH0 hδ_lo hδ1 hRn hG_diff hlarge

/-- **Proposition `\ref{prop:cft-feasible}` Parts 1 and 3 (simultaneous path coverage)**:
deterministic nesting equates simultaneous coverage over `[κ_n, ∞)` to pointwise coverage at `κ_n`. -/
theorem screenedSimultaneousCoverage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (target : Ω → ℝ) (cL cU : ℝ → Ω → ℝ) (κn : ℝ)
    (hL_anti : ∀ ⦃κ₁ κ₂ : ℝ⦄, κn ≤ κ₁ → κ₁ ≤ κ₂ → ∀ ω, cL κ₂ ω ≤ cL κ₁ ω)
    (hU_mono : ∀ ⦃κ₁ κ₂ : ℝ⦄, κn ≤ κ₁ → κ₁ ≤ κ₂ → ∀ ω, cU κ₁ ω ≤ cU κ₂ ω) :
    {ω : Ω | ∀ κ : ℝ, κn ≤ κ → cL κ ω ≤ target ω ∧ target ω ≤ cU κ ω} =
      {ω : Ω | cL κn ω ≤ target ω ∧ target ω ≤ cU κn ω} ∧
    P.real {ω : Ω | ∀ κ : ℝ, κn ≤ κ → cL κ ω ≤ target ω ∧ target ω ≤ cU κ ω} =
      P.real {ω : Ω | cL κn ω ≤ target ω ∧ target ω ≤ cU κn ω} :=
  simultaneous_coverage_of_nested P target cL cU κn hL_anti hU_mono

end Decoupling.Inference

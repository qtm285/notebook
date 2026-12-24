import SDID.Bias
import SDID.Bootstrap
import SDID.Contrast
import SDID.Coupling
import SDID.Deletion
import SDID.Placebo
import SDID.Prediction
import SDID.Profile
import SDID.Ranks
import SDID.Schur
import SDID.Scores
import SDID.Sparse

/-! The quotations are complete environments from main.tex at e63e028f.
Each definition states the part proved in Lean. See the companion README
for the normalization, hypotheses and outstanding steps. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set InferenceToolkit
open scoped Topology InnerProductSpace ProbabilityTheory Classical
namespace SDID.Reader

-- ---- \ref{thm:coupling} stochastic weight rates given simultaneous Local control; Gaussian coupling construction and derivation from Assumption 1 remain open ----
-- > \begin{theorem}[Joint approximation of the two weight vectors]\label{thm:coupling}
-- > Under Assumption~\ref{ass:qp} there is a coupling in \eqref{eq:qp} such that for each $j$
-- > \begin{equation}\label{eq:weight-rate}
 -- > \norm{\hat u_j}_{\cH_j}+\norm{u_j^\star}_{\cH_j}
 -- > +\norm{E_j\hat u_j}=O_P(s_j),\qquad
 -- > \norm{\hat u_j-u_j^\star}_{\cH_j}=O_P(\rate_j s_j).
-- > \end{equation}
-- > The coupling retains $w$ and any fixed number of additional deterministic linear forms $b_0$ in the panel shocks. Thus $(\wcheck,e_0,w,b_0)$ is jointly Gaussian with the covariance of $(W,e_0,w,b_0)$.
-- > \end{theorem}
-- proved by: weightApproximationProof from SDID.ReaderProofs
/-- Both stochastic rates from joint local control on the translated simplices. Gaussian construction is separate. -/
def weightApproximation : Prop :=
  ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      {H : ℕ → Bool → Type} [∀ n j, NormedAddCommGroup (H n j)]
      [∀ n j, InnerProductSpace ℝ (H n j)]
      (F : ∀ n j, Ω n → Fits (H n j)) (s ρ : ℕ → Bool → ℝ),
    (∀ n j, 0 < s n j) → (∀ n j, 0 < ρ n j) →
    (∀ j, Tendsto (fun n => ρ n j) atTop (𝓝 0)) →
    (∀ n j ω, (F n j ω).valid) →
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop,
      (Pr n).real {ω | ¬ ∀ j, let f := F n j ω
        Local f.Δ f.W f.Z f.R f.noise (s n j) (ρ n j) M} ≤ ε) →
    ∀ j, ReaderProbability.BigOp Pr (fun n ω => let f := F n j ω
      ‖f.x‖ + ‖f.y‖ + f.noise f.x) (fun n => s n j) ∧
      ReaderProbability.BigOp Pr (fun n ω => let f := F n j ω
        ‖f.x - f.y‖) (fun n => ρ n j * s n j)

-- ---- \ref{lem:blocks} weighted Gaussian squares on a finite net and pairwise sum bounds; covering, projection and dyadic-grid steps remain open ----
-- > \begin{lemma}[Sparse blocks]\label{lem:blocks}
-- > Let $B$ be a centered Gaussian $m\times d$ matrix whose vectorized covariance has operator norm at most $1/m$. For $0<t\le 2$ put
-- > $S_t=\{x:\norm{x}_1\le2,\ \norm x\le t\}$ and $a=\sqrt{\log(2d)/m}$. Then
-- > \begin{align}
 -- > \sup_{S_t}\left|\norm{Bx}^2-\E\norm{Bx}^2\right|
   -- > &=O_P(ta+a^2),\label{eq:sparse1}\\
 -- > \sup_{S_t}\norm{\Pi Bx}&=O_P(t\sqrt{r/m}+a),\label{eq:sparse2}
-- > \end{align}
-- > for any deterministic rank-$r$ projection $\Pi$. For an $m\times d$ Gaussian matrix $G$ with centered entries and vectorized covariance bounded by $I$,
-- > \begin{equation}\label{eq:sparse3}
 -- > \sup_{x\in S_t,\,y\in S_u}|y'Gx|
 -- > =O_P\{u\sqrt{\log(2d)}+t\sqrt{\log(2m)}\}.
-- > \end{equation}
-- > The bounds hold with any fixed multiple of the indicated covariance bounds. They hold simultaneously on dyadic grids of $O(\log(2d))$ radii for \eqref{eq:sparse1}--\eqref{eq:sparse2}, with failure probability $O(d^{-A_0})$ for any fixed $A_0>0$ by increasing the constants.
-- > \end{lemma}
-- proved by: sparseBlocksProof from SDID.ReaderProofs
/-- Weighted Gaussian squares on a finite net and the transfer from block pairs. The covering and projection steps remain open. -/
def sparseBlocks : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ι : Type} [Fintype ι] {m : ℕ} (G : ι → Ω → Fin m → ℝ)
      (b : ι → Fin m → ℝ) (C u : ℝ),
    0 < m → 0 < C → 0 ≤ u →
    (∀ j, MeasurePreserving (G j) P (GaussianChevet.gaussPi m)) →
    (∀ j i, 0 ≤ b j i) → (∀ j i, b j i ≤ C) →
    P.real {ω | ∃ j, u ≤ |∑ i, b j i * (G j ω i ^ 2 - 1)|} ≤
      Fintype.card ι * (2 * (Real.exp (-(u ^ 2 / (8 * m * C ^ 2))) +
        Real.exp (-(u / (8 * C)))))) ∧
  (∀ {I : Type} [Fintype I] (x l : I → ℝ) (first d t : ℝ),
    0 ≤ d → 2*d ≤ t → first ≤ t → ∑ i, l i ≤ 2 →
    (∀ i, x i ≤ d * l i) →
    first + ∑ i, x i ≤ 2*t) ∧
  (∀ {I J : Type} [Fintype I] [Fintype J] (B : I → J → ℝ)
      (x : I → ℝ) (y : J → ℝ) (t u A : ℝ),
    0 ≤ A → (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
    ∑ i, x i ≤ 2 * t → ∑ j, y j ≤ 2 * u →
    (∀ i j, |B i j| ≤ A * x i * y j) →
    |∑ i, ∑ j, B i j| ≤ 4 * A * t * u)

-- ---- \ref{lem:local} deterministic component combination and radial extension from radius s; stochastic and moment bounds under Assumption 1 remain open ----
-- > \begin{lemma}[Local objective]\label{lem:local}
-- > Under Assumption~\ref{ass:qp}, suppress the index $j$ on a single regression. Write $m,d,\alpha,s,\ell,\rate$ for its scales and $D,E,r,w$ for its blocks. Put
-- > \[
 -- > \mathcal R(x)=2(Dx)'Ex+\norm{Ex}^2-\E\norm{Ex}^2.
-- > \]
-- > For $x$ in the translated simplex with $\norm x_{\cH}\le t$, at any deterministic $t\ge s$,
-- > \begin{equation}\label{eq:local}
 -- > \sup\norm{Ex}=O_P(t),\quad
 -- > \sup|\mathcal R(x)|=O_P(\rate^2 t^2),\quad
 -- > \sup|W'x|+\sup|\wcheck'x|=O_P(st).
-- > \end{equation}
-- > The bounds at $t=s$ imply the bounds at all larger radii by homogeneity. At every fixed $t/s\ge1$ they hold in each fixed moment as well.
-- > \end{lemma}
-- proved by: localObjectiveProof from SDID.ReaderProofs
/-- Noise, curvature and score bounds from their component estimates, with the extension from radius s. -/
def localObjective : Prop :=
  (∀ (t r a b μ v e d₁ d₂ : ℝ),
    0 ≤ t → 0 ≤ r → 0 ≤ a → 0 ≤ b → 0 ≤ μ → 0 ≤ e →
    a + (b + μ) * t ≤ r * t → r ≤ 1 → v ≤ t ^ 2 →
    |e ^ 2 - v| ≤ t * a + a ^ 2 →
    |d₁| ≤ t * (t * b + a) → |d₂| ≤ μ * t * e →
    e ≤ 2 * t ∧ |2 * (d₁ + d₂) + e ^ 2 - v| ≤ 6 * r * t ^ 2) ∧
  (∀ {d : ℕ} (x a b c : Fin d → ℝ) (low s t : ℝ),
    0 ≤ s → s ≤ t → ∑ i, |x i| ≤ 2 → |low| ≤ s * t →
    (∀ i, |a i| ≤ s^2) → (∀ i, |b i| ≤ s^2) → (∀ i, |c i| ≤ s^2) →
    |low + ∑ i, x i * (a i + b i + c i)| ≤ 7*s*t) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (Δ : Set E) (W Z : E →ₗ[ℝ] ℝ) (R noise : E → ℝ) (s ρ M : ℝ),
    0 < s → Convex ℝ Δ → (0 : E) ∈ Δ →
    (∀ a : ℝ, 0 ≤ a → ∀ x ∈ Δ, R (a • x) = a^2 * R x ∧ noise (a • x) = a * noise x) →
    (∀ x ∈ Δ, ‖x‖ ≤ s →
      |W x| ≤ M*s^2 ∧ |Z x| ≤ M*s^2 ∧ |R x| ≤ M*ρ^2*s^2 ∧
      |W x - Z x| ≤ M*ρ^2*s^2 ∧ noise x ≤ M*s) →
    Local Δ W Z R noise s ρ M)

-- ---- \ref{lem:couple} fixed-data Gaussian refresh, covariance match and deterministic score bound; panel regression and stochastic rate remain open ----
-- > \begin{lemma}[One draw for both fits]\label{lem:couple}
-- > With Assumption~\ref{ass:qp}, the Gaussian score in Theorem~\ref{thm:coupling} can be constructed with
-- > \[
 -- > \sup_{u_j\in\Delta_j,\ \norm{u_j}_{\cH_j}\le s_j}
 -- > |u_j'(W_j-\wcheck_j)|=O_P(\rate_j^2 s_j^2)
-- > \]
-- > for both $j$, where $\Delta_j$ is the corresponding translated simplex.
-- > \end{lemma}
-- proved by: scoreCouplingProof from SDID.ReaderProofs
/-- For fixed conditioning data the rank-one refresh preserves the full marginal and makes the two products independent. Includes the covariance and norm comparisons for the remaining replacements. -/
def scoreCoupling : Prop :=
  (∀ {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
      (P : Measure Ω) [IsProbabilityMeasure P] (U : I → Ω → ℝ)
      (V : J → Ω → ℝ) (T : Bool → Ω → ℝ) (p : I → ℝ),
    HasGaussianLaw (fun ω => (fun i => U i ω, fun k => T k ω, fun j => V j ω)) P →
    IdentDistrib (T true) (T false) P P →
    (∀ i k, cov[U i,T k; P] = p i * cov[T false,T k; P]) →
    (∀ i j, cov[U i,V j; P] = p i * cov[T false,V j; P]) →
    (∀ j, cov[T true,V j; P] = 0) →
    let Z := fun ω i => U i ω - p i * T false ω + p i * T true ω
    HasGaussianLaw (fun ω => (Z ω, fun j => V j ω)) P ∧
    IndepFun Z (fun ω j => V j ω) P ∧ IdentDistrib Z (fun ω i => U i ω) P P ∧
    (∑ i, p i ^ 2 = 1 → ∀ ω, ∑ i, (Z ω i - U i ω)^2 = (T true ω - T false ω)^2)) ∧
  (∀ {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
      (P : Measure Ω) [IsProbabilityMeasure P] (L Q Z : I → Ω → ℝ) (keep : Set I),
    HasGaussianLaw (fun ω i => L i ω) P →
    HasGaussianLaw (fun ω i => Z i ω) P →
    IndepFun (fun ω i => L i ω) (fun ω i => Z i ω) P →
    (∀ i, MemLp (Q i) 2 P) → (∀ i j, cov[L i, Q j; P] = 0) →
    (∀ i j, cov[Q i, Q j; P] = cov[Z i, Z j; P]) →
    (∀ i ∈ keep, Q i = 0 ∧ Z i = 0) →
    HasGaussianLaw (fun ω i => (L i + Z i) ω) P ∧
    (∀ i j, cov[L i + Q i, L j + Q j; P] = cov[L i + Z i, L j + Z j; P]) ∧
    (∀ i ∈ keep, L i + Q i = L i + Z i)) ∧
  (∀ {d : ℕ} (u a b : Fin d → ℝ) (s A B ρ M : ℝ),
    0 ≤ A → 0 ≤ B → 0 ≤ s →
    ∑ i, |u i| ≤ 2 → ∑ i, u i ^ 2 ≤ s ^ 2 →
    (∀ i, |a i| ≤ A) → ∑ i, b i ^ 2 ≤ B ^ 2 →
    2 * A + s * B ≤ M * ρ ^ 2 * s ^ 2 →
    |∑ i, u i * (a i + b i)| ≤ M * ρ ^ 2 * s ^ 2)

-- ---- \ref{prop:bias} first two bounds given residual and factor-energy inequalities; derivation from the two matches and final c_Z refinement remain open ----
-- > \begin{proposition}[Identification by the two matches]\label{prop:bias}
-- > Suppose $S_T\succeq c_T I$ and $S_N\succeq c_N I$ for positive $c_T,c_N$. Let $q_0$ be any feasible pair and put
-- > \[
 -- > d^2=\norm{f(q_0)}^2+R(q_0)-\min_{q\in\cQ} R(q).
-- > \]
-- > If $\tx'(I-\Pi_{\cS})\tx\succeq\kappa I_K$ with $\kappa>0$, let $d_f=(1+\mx{\tx}/\sqrt\kappa)d$. Then
-- > \begin{equation}\label{eq:bias}
 -- > \norm{\tb-\beta_0}\le d/\sqrt\kappa,\qquad
 -- > |B|\le\frac{d_f^2}{2\sqrt{c_Tc_N}}+\norm{z(\tq)}\norm{\tb-\beta_0}.
-- > \end{equation}
-- > If also $\norm{\Pi_{\cS}\tx}_F\le c_Z\norm{f(\tq)}$, the slope bound improves to $c_Z d_f^2/\lambda_{\min}(\tg)$ whenever this is smaller.
-- > \end{proposition}
-- proved by: identificationProof from SDID.ReaderProofs
/-- First two bounds given the residual comparison and factor-energy inequality. The last refinement remains open. -/
def identification : Prop :=
  ∀ {E H V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (S : Submodule ℝ E) [S.HasOrthogonalProjection]
      (X : H →L[ℝ] E) (f : E) (h z : H) (v w : V)
      (k cT cN d : ℝ),
    0 < k → 0 < cT → 0 < cN → f ∈ S →
    (∀ b, k * ‖b‖ ≤ ‖Sᗮ.starProjection (X b)‖) →
    ‖f - X h‖ ≤ d →
    (cT * ‖v‖)^2 + (cN * ‖w‖)^2 ≤ ‖f‖^2 →
    ‖h‖ ≤ d / k ∧
    |⟪v,w⟫_ℝ - ⟪z,h⟫_ℝ| ≤ ((1 + ‖X‖ / k) * d)^2 / (2*cT*cN) + ‖z‖ * ‖h‖

-- ---- \ref{prop:correlated_example} deterministic scalar profile identities and excess-loss bounds; stochastic convergence and estimator bias limits remain open ----
-- > \begin{proposition}[Two different sources of slope bias]\label{prop:correlated_example}
-- > Take fixed $\delta>2$ in the first example and $\delta>1$ in the second. Let $m$ tend to infinity. Use nonnegative penalties. In the second example take $\zeta_\omega\lesssim1$ and $\zeta_\lambda\asymp1$. Set $v_m=\sqrt{\log(2m)/m}$.
-- > \begin{enumerate}
-- > \item In \eqref{eq:shared}, let $q_I$ minimize the sample loss at $\hat\beta_{\rr}$ up to $O_P(v_m)$. For any $q$ with $\ell(q,\hat\beta(q))\le\ell(q_I,\hat\beta(q_I))$,
-- > \[
 -- > \norm{q-q_U}=O_P(\sqrt{v_m}),\quad
 -- > |\hat\beta(q)-\beta_0|=O_P(v_m),\quad
 -- > \hpp(q,\hat\beta(q))-\tau\to_P0 .
-- > \]
-- > In contrast $\hpp_{\rr}-\tau\le-(\delta-2)/2+o_P(1)$.
-- > \item With the unmatched treated history, $\hpp_{\rr}-\tau\to_P0$, whereas for a global joint fit $|\hpp-\tau|\ge(\delta-1)/2-o_P(1)$.
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: slopeExamplesProof from SDID.ReaderProofs
/-- The two scalar profiles and finite bounds from excess objective values. -/
def slopeExamples : Prop :=
  (∀ (t v h : ℝ), let r := t^2 + v^2
    (1-h)^2 * r + 2*h^2 = 2*r/(2+r) + (2+r)*(h - r/(2+r))^2 ∧
    (1+h*t)^2 + h^2*(1+v^2) =
      1/(1+t^2) + (1+t^2)*(h + t/(1+t^2))^2 + h^2*v^2) ∧
  (∀ (t v h hhat penalty ε : ℝ), let r := t^2 + v^2
    r ≤ 2 → 0 ≤ penalty → (1-h)^2 * r + 2*h^2 + penalty ≤ ε →
    |hhat - r/(2+r)| ≤ ε → r ≤ 2 * ε ∧ penalty ≤ ε ∧ |hhat| ≤ 2 * ε) ∧
  (∀ (t v h penalty ε : ℝ),
    t^2 ≤ 1 → 0 ≤ penalty → (1+h*t)^2 + h^2*(1+v^2) + penalty ≤ 1/2 + ε →
    1 - t^2 ≤ 4*ε ∧ (h + t/(1+t^2))^2 ≤ ε ∧ h^2*v^2 ≤ ε ∧ penalty ≤ ε)

-- ---- \ref{lem:schur} ----
-- > \begin{lemma}[Curvature after fitting the slope]\label{lem:schur}
-- > Work on the linear space $\cV$ of differences summing to zero in each block. Suppose $\tg\succ0$. Put
-- > \[
 -- > 1-\chi=\sup_{u\in\cV\setminus\{0\}}\frac{\norm{\Pi_{\tx}Du}^2}{\norm u_{\cH}^2},
 -- > \qquad \eta_b=\sup_{\norm u_{\cH}=1,\,u\in\cV}\norm{M_bu}_{\tg^{-1}}.
-- > \]
-- > Then $\chi>0$ and $\effH\succeq c_*\cH$ on $\cV$ for
-- > $c_*=\chi/2-(2-\chi)\eta_b^2/\chi$.
-- > If $\tx'(I-\Pi_{\cS})\tx\succeq\kappa I$ and $\norm{(I-\Pi_{\cS})Du}\le\theta\norm u_{\cH}$ there, then
-- > $\sqrt{1-\chi}\le\sqrt{1-\kappa/\mx{\tx}^2}+\theta$.
-- > \end{lemma}
-- proved by: curvatureProof from SDID.ReaderProofs
/-- In curvature coordinates both conclusions follow from positive penalties and the stated design separation. The slope correction is expressed in the observation space. -/
def curvature : Prop :=
  (∀ {U H : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      (D M : U →L[ℝ] H) (Y : Submodule ℝ H) (penalty : U → ℝ),
    (∀ u, ‖D u‖^2 + penalty u = ‖u‖^2) → (∀ u, u ≠ 0 → 0 < penalty u) →
    let P := Y.starProjection.comp D
    let χ := 1 - ‖P‖^2
    0 < χ ∧ ∀ u, (χ / 2 - (2 - χ) * ‖M‖^2 / χ) * ‖u‖^2 ≤
      ‖u‖^2 - ‖P u + M u‖^2) ∧
  (∀ {U H K : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      (D : U →L[ℝ] H) (X : K →L[ℝ] H) (S : Submodule ℝ H) (κ θ : ℝ),
    0 < ‖X‖ → 0 < κ → 0 ≤ θ → (∀ u, ‖D u‖ ≤ ‖u‖) →
    (∀ h, κ * ‖h‖^2 ≤ ‖X h - S.starProjection (X h)‖^2) →
    (∀ u, ‖D u - S.starProjection (D u)‖ ≤ θ * ‖u‖) →
    ‖X.toLinearMap.range.starProjection.comp D‖ ≤ Real.sqrt (1 - κ / ‖X‖^2) + θ)

-- ---- \ref{thm:joint} joint, coupling and profile rates on localization given joint_control; derivation from Assumption 2 remains open ----
-- > \begin{theorem}[Joint SDIDC]\label{thm:joint}
-- > Under Assumption~\ref{ass:joint}, a global solution with $\hat h=\hat\delta_\beta=\hat\beta-\tb$ satisfies
-- > \begin{align}
 -- > \norm{\hat u}_{\cH}+\norm{\hat h}_{\tg}+
 -- > \norm{u^\star}_{\cH}+\norm{h^\star}_{\tg}&=O_P(s),\label{eq:joint-rate}\\
 -- > \norm{\hat u-u^\star}_{\cH}+\norm{\hat h-h^\star}_{\tg}
 -- > &=O_P\{(\rate_\omega+\rate_\lambda+\sqrt{\delta_X})s\},\label{eq:joint-couple}\\
 -- > \norm{\hat h-\tg^{-1}(C_b\hat u-W_b)}_{\tg}&=O_P(\delta_X s).\label{eq:profile-rate}
-- > \end{align}
-- > The same conclusions hold without the global conditions for a stationary solution conditional on localization, in the following sense. The probability of violating any of these bounds \emph{and} lying in the indicated ball can be made arbitrarily small by increasing the constant in the bound.
-- > \end{theorem}
-- proved by: jointFitProof from SDID.ReaderProofs
/-- All three rates on the localization event under joint_control, with exact profile, loss and directional identities. -/
def jointFit : Prop :=
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      {H : ℕ → Type} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
      (inside : ∀ n, Set (Ω n)) (t r distance : ∀ n, Ω n → ℝ)
      (h Cu W : ∀ n, Ω n → H n) (s ρ δ : ℕ → ℝ) (κ : ℝ),
    0 < κ → (∀ n, 0 < s n ∧ 0 ≤ ρ n ∧ 0 ≤ δ n) →
    (∀ n ω, 0 ≤ t n ω ∧ 0 ≤ r n ω) →
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, κ ≤ M ∧ ∀ᶠ n in atTop,
      (Pr n).real {ω | ω ∈ inside n ∧ ¬ joint_control (s n) κ M (ρ n) (δ n)
        (t n ω) (r n ω) (distance n ω) (h n ω) (Cu n ω) (W n ω)} ≤ ε) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (Pr n).real {ω | ω ∈ inside n ∧ (C*s n < t n ω + r n ω ∨
        C*(ρ n*s n) < distance n ω ∨
        C*(δ n*s n) < ‖h n ω - (Cu n ω - W n ω)‖)} ≤ ε) ∧
  (∀ {U H : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (C : U →ₗ[ℝ] H) (b : H) (l : U →ₗ[ℝ] ℝ) (Δ : Set U) (u : U) (h : H),
    u ∈ Δ →
    ((∀ v ∈ Δ, ∀ k, joint C b l u h ≤ joint C b l v k) ↔
      IsMinOn (profile C b l) Δ u ∧ h = C u - b)) ∧
  (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (r w D E X U : H),
    ‖r + w + (D - X + E - U)‖^2 - ‖r + w‖^2 =
      (‖D + E‖^2 + 2 * ⟪r + w,D + E⟫_ℝ - 2 * (⟪X,D⟫_ℝ + ⟪r,U⟫_ℝ) +
        ‖X‖^2 - 2 * ⟪r + w,X⟫_ℝ) +
      (‖U‖^2 - 2 * ⟪D-X,U⟫_ℝ) +
      (-2 * ⟪w,U⟫_ℝ - 2 * ⟪E,X⟫_ℝ - 2 * ⟪E,U⟫_ℝ)) ∧
  (∀ {E : Type} (F L radius : E → ℝ) (x y : E) (r δ : ℝ),
    L x ≤ L y → |L x - F x| ≤ δ → |L y - F y| ≤ δ →
    (r ≤ radius x → F y + 2 * δ < F x) → radius x < r) ∧
  (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (h Cu W : H) (s B : ℝ),
    0 < s →
    (∀ k : H, ‖k‖ ≤ s → ∃ a b c d e : ℝ,
      2 * ⟪h - (Cu - W), k⟫_ℝ + b = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |poly a b c d e t| ≤ B) →
    2 * s * ‖h - (Cu - W)‖ ≤ 43 * B)

-- ---- \ref{cor:joint} profile substitution, bilinear bound and CLT transfer given a vanishing normalized remainder ----
-- > \begin{corollary}[Treatment contrast after profiling]\label{cor:joint}
-- > Under Theorem~\ref{thm:joint} for a localized fit, suppose $\effs\gtrsim\sig$ and
-- > \[
 -- > D_z\delta_Xs+sL_z(s)+\mathcal B(s,s)=o(\effs).
-- > \]
-- > Suppose also that the two linear noise terms are $o_P(\effs)$, for example by the deterministic checks in Lemma~\ref{lem:innov} below. With $e_s=\rate_\omega+\rate_\lambda+\sqrt{\delta_X}$, if
-- > \[
 -- > e_s\{\norm{\effd}_{\cH^{-1}}s+Js^2\}=o(\effs),
-- > \]
-- > then
-- > \begin{equation}\label{eq:joint-limit}
 -- > \hpp-\tc=\effe-\effd'u^\star+u_\omega^{\star\prime}A u_\lambda^\star+o_P(\effs).
-- > \end{equation}
-- > If the expression in braces is itself $o(\effs)$, then $(\hpp-\tc)/\effs\Rightarrow\cN(0,1)$.
-- > \end{corollary}
-- proved by: jointLimitProof from SDID.ReaderProofs
/-- Profile substitution, product comparison, and the limit given a vanishing normalized remainder bound. -/
def jointLimit : Prop :=
  (∀ {U H : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (a : U →ₗ[ℝ] ℝ) (C : U →ₗ[ℝ] H) (B : U → ℝ)
      (u v : U) (h z zhat W : H) (e N : ℝ),
    let T := e - a u + B u - ⟪zhat,h⟫_ℝ + N
    let d := fun x => a x + ⟪z, C x⟫_ℝ
    |T - (e + ⟪z,W⟫_ℝ - d v + B v)| ≤
      |N| + ‖zhat - z‖ * ‖h‖ + ‖z‖ * ‖h - (C u - W)‖ + |d (u - v)| + |B u - B v|) ∧
  (∀ {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      (A : U →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : ℝ) (x u : U) (y v : V),
    (∀ a b, |A a b| ≤ J * ‖a‖ * ‖b‖) →
    |A x y - A u v| ≤ J * ‖x-u‖ * ‖y‖ + J * ‖u‖ * ‖y-v‖) ∧
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      (T G D B R : ∀ n, Ω n → ℝ),
    (∀ n, IdentDistrib (G n) id (Pr n) (gaussianReal 0 1)) →
    (∀ n, AEMeasurable (T n) (Pr n)) →
    (∀ n ω, |T n ω - (G n ω - D n ω + B n ω)| ≤ R n ω) →
    VanishesInProbability Pr atTop R →
    VanishesInProbability Pr atTop (fun n ω => T n ω - (G n ω - D n ω + B n ω)) ∧
    (VanishesInProbability Pr atTop (fun n ω => B n ω - D n ω) →
      TendstoInDistribution T atTop id Pr (gaussianReal 0 1)))

-- ---- \ref{cor:xs} deterministic slope inversion, objective perturbation and contrast bound; stochastic rates and asymptotic normality remain open ----
-- > \begin{corollary}[Residualize, then fit SDID]\label{cor:xs}
-- > Suppose $K$ is fixed, $G_{\rr}\succeq cI$ for $c>0$, $\mx{\Sigma}\lesssim1$ and $\sup_{q\in\cQ}\mx{X(q)}\lesssim1$. Evaluate Assumption~\ref{ass:qp} on $\panel L^{\tb_{\rr}}$ and suppose it holds with $1/\alpha_\lambda\lesssim T_{pre}$. Then $b_{\rr}=O_P(M_0^{-1/2})$ and Theorem~\ref{thm:coupling} holds for the fitted weights with $\rate_j$ replaced by
-- > \[
 -- > \rate_j+\frac{(\alpha_j/M_0)^{1/4}+M_0^{-1/2}}{s_j}=o(1).
-- > \]
-- > Suppose $\mathcal B(s_\omega,s_\lambda)=o(\sig)$, the linear noise terms vanish at scale $\sig$ by Lemma~\ref{lem:innov}, and the maximum of $\norm{z(\tq+u)-z(\tq)}$ on $\Delta$ with $\norm{u_j}_{\cH_j}\le s_j$ is $o(\sig\sqrt{M_0})$.
-- > If $D_{\rm app}=o(\sig)$ with the new rates, then
-- > \[
 -- > \hpp_{\rr}-\tc_{\rr}=\check\tau-\tc_{\rr}-z(\tq)'b_{\rr}+o_P(\sig),
-- > \]
-- > where $\check\tau$ uses \eqref{eq:exact} on the population residuals.
-- > If $D_{\rm fix}=o(\sig)$ and $\sigma_{\rr}=\sd\{e_0-z(\tq)'b_{\rr}\}\gtrsim\sig$, the estimate is asymptotically normal about $\tc_{\rr}$ with scale $\sigma_{\rr}$.
-- > \end{corollary}
-- proved by: twoStepProof from SDID.ReaderProofs
/-- Slope equation, perturbation of the objective, and treatment contrast with the first-step shock retained. -/
def twoStep : Prop :=
  (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (G : H ≃ₗ[ℝ] H) (b score : H) (c : ℝ),
    0 < c → (∀ h, c * ‖h‖^2 ≤ ⟪G h,h⟫_ℝ) → G b = score →
    b = G.symm score ∧ ‖b‖ ≤ ‖score‖ / c) ∧
  (∀ {U : Type} [NormedAddCommGroup U] (Δ : Set U) (Q F L : U → ℝ)
      (x y : U) (ε η : ℝ),
    x ∈ Δ → y ∈ Δ → IsMinOn L Δ x →
    (∀ u ∈ Δ, ‖u - y‖^2 ≤ Q u - Q y) →
    (∀ u ∈ Δ, |F u - Q u| ≤ ε) → (∀ u ∈ Δ, |L u - F u| ≤ η) →
    ‖x - y‖ ^ 2 ≤ 2 * (ε + η)) ∧
  (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (z zhat b : H) (e N signal fitted : ℝ),
    |(e + fitted - ⟪zhat,b⟫_ℝ + N) - (e + signal - ⟪z,b⟫_ℝ)| ≤
      |N| + ‖zhat-z‖ * ‖b‖ + |fitted - signal|)

-- ---- \ref{prop:jk} deletion algebra, variance transfer from independent squares with var(L_i^2) <= 4 delta_n v_i, and Gaussian coverage ----
-- > \begin{proposition}[Deletion variance]\label{prop:jk}
-- > Suppose $N_{tr}\to\infty$, $\norm{\somega}_\infty/\sqrt{\alpha_\omega}\to0$ and replacing the fitted inputs to \eqref{eq:delete} by their population counterparts changes the centered deletion vector by $o_P(\sqrt{V_0})$ in Euclidean norm. Then the fixed jackknife satisfies
-- > \begin{equation}\label{eq:jk}
 -- > \hat V_{\rm fixed}=V_0+o_P(V_0).
-- > \end{equation}
-- > If $(\hpp-\tc)/\effs\Rightarrow\cN(0,1)$ and $V_0/\effs^2\to r^2$ for $0\le r<\infty$, limiting coverage of $\hpp\pm\zq\sqrt{\hat V_{\rm fixed}}$ is $2\Phi(r\zq)-1$. Here $\Phi$ is the standard normal distribution function and $z_p$ its $p$ quantile.
-- > \end{proposition}
-- proved by: fixedJackknifeProof from SDID.ReaderProofs
/-- Deletion algebra, normalized variance transfer from independent squares, and Gaussian coverage including r = 0. -/
def fixedJackknife : Prop :=
  (∀ (T C X w : ℝ), w < 1 →
    T - (C - w * X) / (1 - w) - (T - C) = w / (1 - w) * (X - C) ∧
    (T - w * X) / (1 - w) - C - (T - C) = -(w / (1 - w)) * (X - T)) ∧
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      {N : ℕ → ℕ} (L t : ∀ n, Fin (N n) → Ω n → ℝ) (v : ∀ n, Fin (N n) → ℝ)
      (δ : ℕ → ℝ),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ n, iIndepFun (L n) (Pr n)) →
    (∀ n i, MemLp (fun ω => L n i ω ^ 2) 2 (Pr n)) →
    (∀ n i, ∫ ω, L n i ω ^ 2 ∂Pr n = v n i) → (∀ n, ∑ i, v n i = 1) →
    (∀ n i, variance (fun ω => L n i ω ^ 2) (Pr n) ≤ 4 * δ n * v n i) →
    VanishesInProbability Pr atTop (fun n ω => ∑ i, (t n i ω - L n i ω) ^ 2) →
    VanishesInProbability Pr atTop (fun n ω => ∑ i, t n i ω ^ 2 - 1)) ∧
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      (S V : ∀ n, Ω n → ℝ) (a : ℕ → ℝ) (r z : ℝ),
    0 ≤ r → 0 ≤ z → Tendsto a atTop (𝓝 (r ^ 2)) →
    TendstoInDistribution S atTop id Pr (gaussianReal 0 1) →
    VanishesInProbability Pr atTop (fun n ω => V n ω - 1) →
    Tendsto (fun n => (Pr n).real {ω | |S n ω| ≤ z * Real.sqrt (a n * V n ω)})
      atTop (𝓝 (2 * cdf (gaussianReal 0 1) (r*z) - 1)))

-- ---- \ref{prop:refit} conditional CLT and variance transfer from independent centered draws given second/fourth-moment and refit bounds; Part 1 separate ----
-- > \begin{proposition}[Refitting across units]\label{prop:refit}
-- > Suppose $\max_i\E l_i^2=o(V)$.
-- > \begin{enumerate}
-- > \item For fully refitted deletions suppose
-- > $\norm{H_N(t+l-d^*)}=o_P(\sqrt V)$ for a deterministic vector $d^*$ with $\norm{H_Nd^*}=O(\sqrt V)$. Then
-- > $\hat V=V+\norm{H_Nd^*}^2+o_P(V)$.
-- > \item Let $m_i$ be unit multiplicities in $N$ independent uniform draws of rows. For a refitted estimate $\hpp^*$ suppose
-- > \[
 -- > \E_*\left|\hpp^*-\hpp-\sum_i(m_i-1)l_i\right|^2=o_P(V)
-- > \]
-- > where $\E_*$ averages over resampling given the panel. Then $\var_*(\hpp^*)/V\to_P1$ and the conditional distribution of $(\hpp^*-\hpp)/\sqrt V$ converges in probability to the standard normal law.
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: refittedProof from SDID.ReaderProofs
/-- Conditional CLT and variance from independent centered draws, second and fourth moments, and mean square refitting error. For the deletion transfer see fixedJackknife. -/
def refitted : Prop :=
  (∀ {Ω B : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (B n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      (Q : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (Q n)]
      {N : ℕ → ℕ} (X : ∀ n, Ω n → Fin (N n) → B n → ℝ),
    (∀ n ω, iIndepFun (X n ω) (Q n)) →
    (∀ n ω i, Measurable (X n ω i)) → (∀ n ω i, MemLp (X n ω i) 2 (Q n)) →
    (∀ n ω i, ∫ b, X n ω i b ∂Q n = 0) →
    (∀ n ω i, Integrable (fun b => |X n ω i b| ^ (4 : ℝ)) (Q n)) →
    VanishesInProbability Pr atTop (fun n ω => ∑ i, variance (X n ω i) (Q n) - 1) →
    VanishesInProbability Pr atTop (fun n ω => ∑ i, ∫ b, |X n ω i b| ^ (4 : ℝ) ∂Q n) →
    VanishesInProbability Pr atTop (fun n ω => variance (∑ i, X n ω i) (Q n) - 1) ∧
    CondTracks Pr Q (fun n p => ∑ i, X n p.1 i p.2)) ∧
  (∀ {Ω B : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (B n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      (Q : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (Q n)]
      (X R : ∀ n, Ω n → B n → ℝ),
    (∀ n ω, MemLp (X n ω) 2 (Q n)) → (∀ n ω, MemLp (R n ω) 2 (Q n)) →
    VanishesInProbability Pr atTop (fun n ω => variance (X n ω) (Q n) - 1) →
    CondTracks Pr Q (fun n p => X n p.1 p.2) →
    VanishesInProbability Pr atTop (fun n ω => ∫ i, R n ω i ^ 2 ∂Q n) →
    VanishesInProbability Pr atTop (fun n ω => variance (X n ω + R n ω) (Q n) - 1) ∧
    CondTracks Pr Q (fun n p => (X n p.1 + R n p.1) p.2))

-- ---- \ref{prop:cells} exact uniform-weight and fixed-slope variances only; large-penalty joint SDIDC and resampling consistency remain open ----
-- > \begin{proposition}[A slope whose uncertainty survives averaging]\label{prop:cells}
-- > Let $N_{co}=N_{tr}=m$ be even and $T_{pre},T_{post}$ fixed. Let the effects be constant, $\panel L=0$ and errors be independent of variance $\sigma^2$ with $c_{\trt}=1$. Take the slope and effect fixed. Suppose the covariate is zero pre-treatment and constant over post dates, with balanced signs $d_i$ on controls and value $\delta$ on treated units. At uniform weights, joint adjustment has variance
-- > \[
 -- > V=(2+\delta^2)v/m,\qquad v=\sigma^2(1/T_{pre}+1/T_{post}).
-- > \]
-- > For joint SDIDC with both penalties $\zeta_j\ge m^3$, the fully refitted jackknife and the refitted unit bootstrap are ratio consistent for $V$, while the fixed jackknife estimates $2v/m$ to first order. Redraw bootstrap samples missing the treated group or either control sign.
-- > \end{proposition}
-- proved by: signGroupsProof from SDID.ReaderProofs
/-- Uniform-weight variance and fixed-slope variance for independent row contributions with balanced signs. -/
def signGroups : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m : ℕ} (d : Fin m → ℝ) (δ v : ℝ) (X : Fin m ⊕ Fin m → Ω → ℝ),
    0 < m → (∀ i, d i ^ 2 = 1) → ∑ i, d i = 0 →
    iIndepFun X P → (∀ i, MemLp (X i) 2 P) → (∀ i, variance (X i) P = v) →
    variance (∑ i, row_coeff d δ i • X i) P = (2 + δ ^ 2) * v / m ∧
    variance (∑ i, row_coeff d 0 i • X i) P = 2 * v / m

-- ---- \ref{prop:placebo} pre-fit ratio stability and uniform rank limit given rank_event; derivation from weak dependence and unequal-scale raw ranks remain open ----
-- > \begin{proposition}[Centered pre-treatment errors]\label{prop:placebo}
-- > Suppose $N_{tr}=1$ and $N_{co},T_{pre}\to\infty$. Let $\cJ$ comprise a deterministic fraction $1-o(1)$ of the controls and suppose \eqref{eq:weak} holds. Uniformly in $j\in\cJ\cup\{0\}$ assume $v_j/v_0\to1$ and, at the true null,
-- > \[
 -- > t_j=a_j\sqrt{v_j}G_j+o_P(\sqrt{v_0}).
-- > \]
-- > Assume the norm of the population unit-fit residual is $o(a_j\sigma_2)$ and the change in that centered fit from estimating weights and slope has root mean square $o_P(a_j\sigma_2)$. Suppose $S$ has bounded eigenvalues bounded away from zero. Then
-- > \[
 -- > R_j/(a_j\sigma_2)\to_P1,\qquad
 -- > \frac{1+\sum_{j=1}^{N_{co}}1\{|t_j|/R_j\ge|t_0|/R_0\}}{N_{co}+1}
 -- > \ \Rightarrow\ \operatorname{Unif}(0,1).
-- > \]
-- > Uniform probability bounds here mean that the largest individual failure probability vanishes. For raw ranks, if $a_j/a_0\to r>0$ uniformly on $\cJ$, limiting coverage is $2\Phi(r\zq)-1$.
-- > \end{proposition}
-- proved by: placeboRanksProof from SDID.ReaderProofs
/-- Pre-fit normalization and uniform ranks given the empirical survival bound, perturbation control and the ideal rank law. -/
def placeboRanks : Prop :=
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      {H : ℕ → Type} [∀ n, NormedAddCommGroup (H n)]
      (w r : ∀ n, Ω n → H n),
    InferenceToolkit.VanishesInProbability Pr atTop (fun n ω => ‖w n ω‖^2 - 1) →
    InferenceToolkit.VanishesInProbability Pr atTop (fun n ω => ‖r n ω‖) →
    InferenceToolkit.VanishesInProbability Pr atTop (fun n ω => ‖w n ω + r n ω‖ - 1)) ∧
  (∀ {I : Type} [Fintype I] (X G : I → ℝ) (x g η : ℝ),
    |x - g| ≤ η →
    let bad := ∑ i, if η < |X i - G i| then (1 : ℝ) else 0
    upper G (g + 2 * η) - bad ≤ upper X x ∧ upper X x ≤ upper G (g - 2 * η) + bad) ∧
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      {J : ℕ → ℕ} (X G : ∀ n, Ω n → Fin (J n) → ℝ)
      (x g : ∀ n, Ω n → ℝ) (F : ℝ → ℝ),
    (∀ n, 0 < J n) → (∀ a b, |F a - F b| ≤ |a - b|) →
    (∀ n, IdentDistrib (fun ω => F (g n ω)) id (Pr n) uniform01) →
    (∀ n, AEMeasurable (fun ω => upper (X n ω) (x n ω) / Fintype.card (Fin (J n))) (Pr n)) →
    (∀ η : ℝ, 0 < η → Tendsto (fun n => (Pr n).real
      {ω | ¬ rank_event (X n ω) (G n ω) (x n ω) (g n ω) η F}) atTop (𝓝 0)) →
    TendstoInDistribution (fun n ω => upper (X n ω) (x n ω) / Fintype.card (Fin (J n)))
      atTop id Pr uniform01)

-- ---- \ref{cor:placebo} all-subset second-moment limit given vanishing squared-score covariance and replacement error; centering and random subsampling remain open ----
-- > \begin{corollary}[Placebo standard error]\label{cor:placebo}
-- > Suppose $t_j=b_j^0+s_j^0G_j+r_j$, with \eqref{eq:weak} for all subsets,
-- > $\max_j(|b_j^0|+s_j^0)=O(s_0)$ for a positive scale $s_0$ and $\overline{r_j^2}=o_P(s_0^2)$. Then the variance across placebos equals
-- > \[
 -- > \overline{(s_j^0)^2}+\overline{(b_j^0-\bar b^0)^2}+o_P(s_0^2).
-- > \]
-- > The conclusion holds also for independent uniform draws of subsets if the number of draws diverges.
-- > \end{corollary}
-- proved by: placeboVarianceProof from SDID.ReaderProofs
/-- Variance across all subsets from moment, covariance and centered replacement bounds. -/
def placeboVariance : Prop :=
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      {J : ℕ → ℕ} (X : ∀ n, Fin (J n) → Ω n → ℝ),
    (∀ n j, MemLp (X n j) 2 (Pr n)) →
    Tendsto (fun n => ∑ i, ∑ j, |cov[X n i, X n j; Pr n]|) atTop (𝓝 0) →
    VanishesInProbability Pr atTop
      (fun n ω => ∑ j, X n j ω - ∑ j, ∫ a, X n j a ∂Pr n)) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → ℝ) (b s : ℝ),
    MemLp G 2 P → (∫ ω, G ω ∂P) = 0 → (∫ ω, G ω ^ 2 ∂P) = 1 →
    (∫ ω, (b + s * G ω)^2 ∂P) = b^2 + s^2) ∧
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      {J : ℕ → ℕ} (Z t : ∀ n, Fin (J n) → Ω n → ℝ)
      (b s : ∀ n, Fin (J n) → ℝ) (K : ℝ),
    (∀ n j, MemLp (fun ω => Z n j ω ^ 2) 2 (Pr n)) →
    (∀ n j, ∫ ω, Z n j ω ^ 2 ∂Pr n = b n j ^ 2 + s n j ^ 2) →
    (∀ n, ∑ j, (b n j^2 + s n j^2) ≤ K) →
    Tendsto (fun n => ∑ i, ∑ j,
      |cov[fun ω => Z n i ω ^ 2, fun ω => Z n j ω ^ 2; Pr n]|) atTop (𝓝 0) →
    VanishesInProbability Pr atTop (fun n ω => ∑ j, (t n j ω - Z n j ω)^2) →
    VanishesInProbability Pr atTop
      (fun n ω => ∑ j, t n j ω ^ 2 - ∑ j, (b n j ^ 2 + s n j ^ 2)))

-- ---- \ref{prop:shift} Part 1 (exact finite-sample size under group invariance with ties) proved in full; Part 2 asymptotic uniformity remains open ----
-- > \begin{proposition}[Time shifts]\label{prop:shift}
-- > If the joint null panel and covariates are invariant in distribution under cyclic shifts, the rank test using weak inequalities has rejection probability at most $\alpha$. Alternatively, if the standardized signed estimates for the actual shift and all but $o(T)$ shifts admit the Gaussian expansion of Proposition~\ref{prop:placebo} with common scale up to relative $o(1)$ and satisfy \eqref{eq:weak}, the rank $p$-value is asymptotically uniform.
-- > \end{proposition}
-- proved by: timeShiftsProof from SDID.ReaderProofs
/-- Finite-sample size under invariance, including ties. The second part uses the conditional rank limit above. -/
def timeShifts : Prop :=
  ∀ {Ω G : Type} [MeasurableSpace Ω] [AddGroup G] [Fintype G]
      (P : Measure Ω) [IsProbabilityMeasure P] (T : G → Ω → Ω)
      (stat : Ω → ℝ) (α : ℝ),
    0 ≤ α → Measurable stat → (∀ g, MeasurePreserving (T g) P P) →
    (∀ i j ω, T i (T j ω) = T (i+j) ω) →
    P.real {ω | upper (fun i => |stat (T i ω)|) |stat ω| / Fintype.card G ≤ α} ≤ α

-- ---- \ref{thm:cft} padded feasibility, quantile comparisons and coverage given endpoint anti-concentration and coupling; conditional/empirical quantiles and Wald limit remain open ----
-- > \begin{theorem}[Gaussian prediction bounds]\label{thm:cft}
-- > Suppose $\tc-\hpp=Z_0+\effd'u^\star+o_P(\effs)$, $\effs>0$, and $\var(Z_0\mid\effW)\gtrsim\effs^2$. Use \eqref{eq:set} or a deterministic enlargement within $\cV$ containing zero. Then the interval described above covers $\tc$ with limiting lower probability at least $1-\alpha$.

-- > For simulated bounds, suppose that conditional on the sample one can couple the computed endpoints with a fresh draw of these reference endpoints so that
-- > \begin{equation}\label{eq:plugin}
 -- > (\hat L-L)_++(U-\hat U)_+=o_P(\effs)
-- > \end{equation}
-- > in joint probability. The same conclusion holds using conditional quantiles, or empirical quantiles of a diverging number of independent conditional draws. If the absolute support bounds before adding the shock are $o_P(\effs)$ for the computed draws and $\hat\sigma_{\rm eff}/\effs\to_P1$ for their Gaussian shock, the two offsets are $\pm\zq\effs+o_P(\effs)$.
-- > \end{theorem}
-- proved by: predictionProof from SDID.ReaderProofs
/-- Padded feasibility and coverage under endpoint anti-concentration. Simulated bounds use one-sided quantile comparisons. -/
def prediction : Prop :=
  (∀ {I : Bool → Type} [∀ j, Fintype (I j)] (q qhat : ∀ j, I j → ℝ)
      (π : Bool → ℝ) (H g W a : (∀ j, I j → ℝ) → ℝ)
      (u : ∀ j, I j → ℝ) (Z L U : ℝ),
    feasible q 0 u → (∀ j i, q j i - qhat j i ≤ π j) →
    0 ≤ g u → H u + 2 * (g u + W u) ≤ 0 →
    (∀ v, feasible qhat π v → H v + 2 * W v ≤ 0 →
      L ≤ Z + a v ∧ Z + a v ≤ U) →
    feasible qhat π u ∧ H u + 2 * W u ≤ 0 ∧ L ≤ Z + a u ∧ Z + a u ≤ U) ∧
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      (D L U Z : ∀ n, Ω n → ℝ) (x y : ℕ → ℝ) (C α : ℝ),
    0 < C → (∀ n ω, L n ω ≤ Z n ω ∧ Z n ω ≤ U n ω) →
    InferenceToolkit.VanishesInProbability Pr atTop (fun n ω => D n ω - Z n ω) →
    (∀ n, (Pr n).real {ω | L n ω < x n} ≤ α / 2 ∧
      (Pr n).real {ω | y n < U n ω} ≤ α / 2) →
    (∀ n, ∀ t : ℝ, 0 < t →
      (Pr n).real {ω | L n ω < x n + t} ≤ (Pr n).real {ω | L n ω < x n} + C*t ∧
      (Pr n).real {ω | y n - t < U n ω} ≤ (Pr n).real {ω | y n < U n ω} + C*t) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      1 - α - ε ≤ (Pr n).real {ω | x n ≤ D n ω ∧ D n ω ≤ y n}) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (L Lhat : Ω → ℝ) (x p δ η q : ℝ),
    p + δ ≤ Q.real {ω | L ω ≤ x} →
    Q.real {ω | η < Lhat ω - L ω} ≤ δ →
    (∀ y, p ≤ Q.real {ω | Lhat ω ≤ y} → q ≤ y) → q ≤ x + η) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (U Uhat : Ω → ℝ) (y p δ η q : ℝ),
    Q.real {ω | U ω < y} ≤ 1 - p - δ →
    Q.real {ω | η < U ω - Uhat ω} < δ →
    (∀ x, Q.real {ω | Uhat ω < x} < 1 - p → x ≤ q) → y - η ≤ q) ∧
  (∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
      (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
      (D L U ql qu : ∀ n, Ω n → ℝ) (α : ℝ),
    (∀ δ : ℝ, 0 < δ → ∃ (x y η : ℕ → ℝ) (bad : ∀ n, Set (Ω n)),
      Tendsto (fun n => (Pr n).real (bad n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        (∀ ω ∉ bad n, L n ω - η n ≤ D n ω ∧ D n ω ≤ U n ω + η n ∧
          ql n ω ≤ x n + η n ∧ y n - η n ≤ qu n ω) ∧
        (Pr n).real {ω | L n ω < x n + 2 * η n} ≤ α / 2 + δ ∧
        (Pr n).real {ω | y n - 2 * η n < U n ω} ≤ α / 2 + δ) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      1 - α - ε ≤ (Pr n).real {ω | ql n ω ≤ D n ω ∧ D n ω ≤ qu n ω})

end SDID.Reader

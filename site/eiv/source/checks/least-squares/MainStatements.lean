import Inference.NormalCut
import Inference.OracleDefinitions
import Assumptions
import Decoupling.AssemblyC

/-!
# Theorem 1, the fixed-weight proposition, Theorem 2, the relaxed proposition, and strong-factor bias

Statement-only reader surface for `least-squares.tex`. Every declaration here is a
proposition-valued `def` linked to its proof in `MainProofs.lean` or `InferenceProofs.lean` via `-- proved by:`.
Theorem 1′ uses the same panel conditions as fixed-weight transfer.
Its first conclusion is `statementTypicality` and the other two are
included in `statementC`.
All five Gaussian and analytical inputs (Stampacchia, Stein IBP, Bellec–Zhang, Gaussian
Poincaré, Gaussian Lipschitz concentration) and the causal `AR(d)` covariance bundle are
proved from `SomeBounds` and local lemmas, so every headline takes zero borrowed premises.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace ReaderProbability Decoupling.ReaderNotation

namespace Decoupling

-- ---- \ref{theorem:summary-strong-factors} ----
-- > \begin{theorem}[Strong factors and stationary autoregressive noise under no-run-up]
-- > \label{theorem:summary-strong-factors}
-- > Under Setting~\ref{setting:sc} and Assumption~\ref{assu:simple-sc} with $C_\phi>0$ in \eqref{eq:no-run-up} sufficiently large depending only on $(d,\phi)$ (specifically $C_\phi\ge C_{\phi,0}$ from Lemma~\ref{lem:ard-krylov-tail} in Appendix~\ref{sec:decoupling-the-weights}), the synthetic-control estimator satisfies
-- > \begin{equation}
-- > \label{eq:intro-linearity}
-- > \begin{aligned}
-- > \hat\tau-\tau&=\nu_e-\varepsilon_e'\stheta+o_P(\sigma_\tau),\\
-- > \frac{\hat\tau-\tau}{\sigma_\tau}&\Rightarrow N(0,1).
-- > \end{aligned}
-- > \end{equation}
-- > \end{theorem}
-- proved by: statementAProof from MainProofs
/-- **Statement A** (Theorem 1: strong factors and stationary causal `AR(d)` noise under
no-run-up). Lean proves the expansion and normal limit with all five items of
Assumption 1. The threshold is chosen from `φ` before the variance, horizon and
panel. Strong factors imply `D_a ≲ ησ₂`. -/
def statementA {d : ℕ} [NeZero d] (φ : Fin d → ℝ) : Prop :=
  ∃ Cφ₀ : ℝ, ∀ Cφ ≥ Cφ₀,
    ∀ («σ_ξ²» : ℝ) (ne : ℕ) (S : SCSeq),
      SettingSC S → AssumptionSimpleSC φ «σ_ξ²» ne Cφ S → S.AsymptoticLinearity

-- ---- \ref{theorem:summary-typicality} conclusion 1 only; conclusions 2--3 are proved in prop:fixed-weight-transfer ----
-- > \begin{theoremprime}[The limit under general noise]
-- > \label{theorem:summary-typicality}
-- > In Setting~\ref{setting:sc}, suppose Assumption~\ref{assu:general-sc} holds.
-- > \begin{enumerate}
-- > \item If $\sigma_\psi/\sigma_e$ is bounded away from one, then
-- > \begin{equation}
-- > \label{eq:oracle-theorem}
-- > \sup_{t\in\R}\,\abs{\P(\hat\tau\le t)-\P(\check\tau\le t)}\to0.
-- proved by: statementTypicalityProof from InferenceProofs
/-- **Theorem 1′, conclusion 1.** Lean proves uniform convergence of the CDFs
under Setting 1, Assumption 2 and a predictable share bounded away from
one. No restriction on fixed-weight bias is needed. -/
def statementTypicality (S : SCSeq) : Prop :=
  SettingSC S → AssumptionGeneralSC S →
    Inference.Oracle.Nondegenerate S →
    let T := Inference.extendPanel S
    ∃ W δ, Inference.Oracle.Limit T W δ ∧
      Tendsto (fun n ↦ ⨆ t : ℝ, |Inference.cdfOf (S.P n) (S.«τ̂» n) t -
        Inference.cdfOf (T.P n) (Inference.Oracle.checkTau T δ n) t|) atTop (𝓝 0)

-- ---- \ref{prop:fixed-weight-transfer} ----
-- > \begin{proposition}[Fixed-weight equivalence and pre-treatment predictions]
-- > \label{prop:fixed-weight-transfer}
-- > In Setting~\ref{setting:sc}, suppose conditions 1, 2(a) and 3 of Assumption~\ref{assu:general-sc} hold and $\neff\gg n\bar\kappa_R$. Then
-- > \begin{equation}\label{eq:inference-prediction-transfer}
-- > \hat\tau-\tilde\tau=o_P(\sigma_\tau)
-- > \qquad\text{and}\qquad
-- > \frac{\norm{X(\htheta-\stheta)}}{\sqrt n}=o_P(\sigma_\tau).
-- > \end{equation}
-- > The second bound holds without the condition on $\neff$. If also $\abs{b_e-a_e'\stheta}=o(\sigma_\tau)$, then the expansion and normal limit in \eqref{eq:intro-linearity} hold. In that case, every nonnegative estimator $\hat\sigma_\tau$ with $\P\{\hat\sigma_\tau^2\ge(1-\epsilon)\sigma_\tau^2\}\to1$ for each $\epsilon>0$ satisfies $\liminf_{n\to\infty}\P(\abs{\hat\tau-\tau}\le z_{0.975}\,\hat\sigma_\tau)\ge0.95$, where $z_{0.975}$ is the $97.5$th percentile of the standard normal distribution.
-- > \end{proposition}
-- proved by: statementCProof from MainProofs
/-- **Statement C** (`prop:fixed-weight-transfer`). Lean proves pre-treatment
prediction without a target condition, fixed-weight equivalence for `n_eff ≫ n κ̄_R`,
and the expansion and normal limit with negligible bias. The last two conclusions
are parts 2 and 3 of Theorem 1′. For any nonnegative standard error satisfying
the one-sided variance condition, the interval has limiting coverage at least 95%. -/
def statementC (S : SCSeq) (R : ℕ → ℕ) (K : (n : ℕ) → Submodule ℝ (V n)) : Prop :=
  let «τ̂» := S.«τ̂»; let «τ̃» := S.«τ̃»; let X := S.X
  let «θ̂» := S.«θ̂»; let «θ̃» := S.«θ̃»
  let σ_τ := S.σ_τ; let aₑ := S.aₑ; let bₑ := S.bₑ
  SettingSC S → GeneralConditions S R K →
  ((fun n ω ↦ ‖X n ω («θ̂» n ω - «θ̃» n)‖ / Real.sqrt n) =oₚ[S.P] σ_τ) ∧
  (S.TargetRate R →
    ((fun n ω ↦ «τ̂» n ω - «τ̃» n ω) =oₚ[S.P] σ_τ) ∧
    (((fun n ↦ |bₑ n - ⟪aₑ n, «θ̃» n⟫|) ≪ σ_τ) →
      S.AsymptoticLinearity ∧
      ∀ «σ̂_τ» : ∀ n, S.Ω n → ℝ, (∀ n ω, 0 ≤ «σ̂_τ» n ω) →
        (∀ ε > (0 : ℝ), (fun n ↦ (S.P n).real
          {ω | (1 - ε) * σ_τ n ^ 2 ≤ «σ̂_τ» n ω ^ 2}) ⟶ 1) →
        (0.95 : ℝ) ≤ liminf (fun n ↦ (S.P n).real
          {ω | |«τ̂» n ω - S.τ n| ≤ Inference.normalCut 0.975 * «σ̂_τ» n ω}) atTop))

-- ---- \ref{thm:decoupling-krylov} ----
-- > \begin{theorem}[Decoupling for general covariance under Krylov-space typicality]
-- > \label{thm:decoupling-krylov}
-- > In Setting~\ref{setting:sc}, with $A_R$, $P_{A_R,b}$, $\psi_{col}$, and $h$ as defined in Sections~\ref{sec:sc-deviation} and~\ref{sec:sc-general}, suppose conditions 1, 2(a) and 3 of Assumption~\ref{assu:general-sc} hold.
-- > Then the dependent autocorrelation term satisfies
-- > \psi_{col}'\varepsilon(\htheta-\stheta)=o_P(\sigma_\tau).
-- > \end{theorem}
-- proved by: statementBProof from MainProofs
/-- **Statement B** (Theorem 2: decoupling for general covariance under Krylov-space typicality).
Lean proves the dependent-term bound under conditions 1, 2(a) and 3.
The effective-period condition 2(b) is unnecessary. -/
def statementB (S : SCSeq) (R : ℕ → ℕ) (K : (n : ℕ) → Submodule ℝ (V n)) : Prop :=
  let ψ_col := S.ψ_col; let ε := S.ε; let «θ̂» := S.«θ̂»; let «θ̃» := S.«θ̃»
  let σ_τ := S.σ_τ
  SettingSC S → GeneralConditions S R K →
  ((fun n ω ↦ ⟪ψ_col n, ε n ω («θ̂» n ω - «θ̃» n)⟫) =oₚ[S.P] σ_τ)

-- ---- \ref{prop:decoupling-krylov-relaxed} ----
-- > \begin{proposition}[Decoupling and inference at a general typicality level]
-- > \label{prop:decoupling-krylov-relaxed}
-- > In Setting~\ref{setting:sc}, suppose there are integers $R=R_n\ge 0$ and numbers $t_n\ge 0$ such that, with $\bar\kappa_R=\sqrt{\peff\log(2p)/n}+R\,\peff/n$ as in \eqref{eq:dof-scale}:
-- > \item \emph{Approximately low rank:} $\bar\kappa_R\to 0$ and $\sigma_{R+1}(A)\,\bar\kappa_R\to 0$.
-- > \item \emph{Krylov-space typicality at level $t_n$:} for all sufficiently
-- > large $n$, whenever $\psi_{col}\ne 0$, with $h=\psi_{col}/\norm{\psi_{col}}$ and
-- > $m=\ceil{\log n}+1$, every vector $v\in\operatorname{span}(\Sigmacol h,\Sigmacol^2 h,\dots,\Sigmacol^m h)$
-- > satisfies
-- > \norm{P_{A_R,b}v}\le t_n\norm{v}.
-- > \item \emph{Level relative to the degrees-of-freedom scale:} $t_n\sqrt{n}\,\bar\kappa_R\lesssim 1$.
-- > \item \emph{Ridge:} $\bar\kappa_R\ll\eta^2-1$ along the $n$ with $\psi_{col}\ne0$.
-- > Then $\psi_{col}'\varepsilon(\htheta-\stheta)=o_P(\sigma_\tau)$. If in addition $D_a\lesssim\eta\sigmatwo$ and
-- > $\abs{b_e-a_e'\stheta}\ll\sigma_\tau$, then the expansion and normal limit in \eqref{eq:intro-linearity} hold.
-- > \end{proposition}
-- proved by: statementRelaxedProof from MainProofs
/-- **Relaxed statement** (decoupling and inference at a general typicality level `t_n`).
Lean proves both conclusions for `η_n > 1`. The ridge rate applies only
where the predictor is nonzero, and inference uses `D_a ≲ ησ₂`. -/
def statementRelaxed (S : SCSeq) (R : ℕ → ℕ) (K : (n : ℕ) → Submodule ℝ (V n))
    (t : ℕ → ℝ) : Prop :=
  let «κ̄» := S.«κ̄» R; let σ_tail := S.σ_tail R
  let ψ_col := S.ψ_col; let ε := S.ε; let «θ̂» := S.«θ̂»; let «θ̃» := S.«θ̃»
  let Dₐ := S.Dₐ; let σ₂ := S.σ₂; let σ_τ := S.σ_τ; let aₑ := S.aₑ; let bₑ := S.bₑ
  SettingSC S →
  S.RankApproxSeq R K → (∀ n, 0 ≤ t n) →
  («κ̄» ⟶ 0) →
  ((fun n ↦ σ_tail n * «κ̄» n) ⟶ 0) →
  S.KrylovTypicalLevel K t →
  ((fun n ↦ t n * Real.sqrt n * «κ̄» n) ≲ (fun _ ↦ 1)) →
  S.RidgeRate R →
  ((fun n ω ↦ ⟪ψ_col n, ε n ω («θ̂» n ω - «θ̃» n)⟫) =oₚ[S.P] σ_τ) ∧
  ((Dₐ ≲ (fun n ↦ S.η n * σ₂ n)) →
    ((fun n ↦ |bₑ n - ⟪aₑ n, «θ̃» n⟫|) ≪ σ_τ) →
    S.AsymptoticLinearity)

-- ---- \ref{proposition:sc-strong-factors-bias} ----
-- > \begin{proposition}
-- >   \label{proposition:sc-strong-factors-bias}
-- >   In the setting of Section~\ref{sec:sc-setting},
-- >   suppose $\bar A\ne0$, with $\kappa_{\mathrm{sf}},\rho$ as in
-- >   \eqref{eq:strong-factor-parameters}, and
-- >   $\{n_e/(n+n_e)\}(\rho/\kappa_{\mathrm{sf}})^2<1$.
-- >   The fixed-weight estimate's bias satisfies
-- > \begin{equation*}
-- > \begin{aligned}
-- > \abs{\E \tilde\tau - \tau}
-- > &\le \frac{\rho}{\kappa_{\mathrm{sf}}}
-- > \sqrt{\frac{1}{1-\frac{n_e}{n}\left\{(\rho/\kappa_{\mathrm{sf}})^2-1\right\}}}
-- > \,n^{-1/2}\norm{A\tilde\theta-b}.
-- > \end{aligned}
-- > \end{equation*}
-- > \end{proposition}
-- proved by: strongFactorBiasProof from MainProofs
/-- **Strong-factor bias bound** (`proposition:sc-strong-factors-bias`). Lean states the bound
for `|b_e - a_e'θ̃|`, which equals `|E τ̃ - τ|` because the noise has mean zero. Lean is
slightly more general: it holds at every sample size and for any `η` (it uses only that `θ̃`
minimizes `‖Aθ - b‖² + nη²σ₂²‖θ‖²` over the simplex), with no condition on the noise. -/
def strongFactorBiasStatement {n p ne : ℕ} (D : SCData n p)
    («Ā» : Matrix (Fin (n + ne)) (Fin (p + D.pe)) ℝ) («θ̃» : V p) : Prop :=
  let A := D.A; let b := D.b; let aₑ := D.ae; let bₑ := D.be
  let «κ_sf²» := factorStrengthSq «Ā»
  let «ρ²» := relPostSizeSq «Ā»
  let R := «ρ²» / «κ_sf²»
  FullSignal ne D «Ā» → D.IsOracle «θ̃» → «Ā» ≠ 0 →
  ((ne : ℝ) / (n + ne)) * R < 1 →
  |bₑ - ⟪aₑ, «θ̃»⟫| ≤
    Real.sqrt R * Real.sqrt (1 / (1 - (ne / n : ℝ) * (R - 1))) *
      (Real.sqrt n)⁻¹ * ‖A «θ̃» - b‖

end Decoupling

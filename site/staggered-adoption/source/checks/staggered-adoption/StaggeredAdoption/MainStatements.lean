import Volterra
import ClockExpansion
import Refit
import StateMultipliers
import ExitBalance
import Frailty
import ClockTransport
import ShiftFactorization
import ForwardBalance

/-! # Staggered adoption under a change of hazard
Statements aligned with `main.tex` (`cbb6513`). The scope of each verification is given beside the linked statement. -/

noncomputable section
namespace StaggeredHazard
open Real Filter Topology

-- ---- \ref{thm:proportional-nonid} ----
-- > \begin{theorem}[Non-identification of proportional-hazard shifts]
-- > \label{thm:proportional-nonid}
-- > Let $Y_{i,1}(g) = \1\{g > 1\}$ be continuous-time pure survival at horizon $t = 1$ with constant $X_i$ and observed survival $S_{\mathrm{obs}}(u) := \frac12(1 + e^{-2u})$ on $[0, 1]$. Under $\tilde\lambda_i(u) = \kappa\lambda_i(u)$, let Model~A assign every unit deterministic cumulative hazard $\Lambda_A(u) = -\log S_{\mathrm{obs}}(u)$, giving $\psi_A(\kappa) = S_{\mathrm{obs}}(1)^\kappa$, and let Model~B draw $U_i \in \{0, 2\}$ equiprobably with $\Lambda_i(u) = U_i u$, giving $\psi_B(\kappa) = \frac12(1 + e^{-2\kappa})$. Then:
-- > \begin{enumerate}[label=(\arabic*),nosep]
-- >   \item At $\kappa = 1$, Models~A and~B induce the same survival curve $S_{\mathrm{obs}}(u)$ for all $u \in [0, 1]$.
-- >   \item For $0 < \kappa < 1$, $\psi_B(\kappa) < \psi_A(\kappa)$; for $\kappa > 1$, $\psi_A(\kappa) < \psi_B(\kappa)$.
-- >   \item Both $\psi_A$ and $\psi_B$ are differentiable at $\kappa = 1$, with $\psi_A'(1) = S_{\mathrm{obs}}(1)\log S_{\mathrm{obs}}(1) < -e^{-2} = \psi_B'(1)$.
-- >   \item As $\kappa \to 1$, $\psi_B(\kappa) - \psi_A(\kappa) \to 0$.
-- > \end{enumerate}
-- > \end{theorem}
/-- 1. Pure survival at one year. Model A scales the marginal cumulative hazard
−log S(u), where S(u) = (1 + exp(−2u))/2. Model B scales each individual's hazard, 0 or 2 with equal probability.
At the observed law κ = 1, the two models agree at every time in [0,1]. -/
theorem proportionalHazard :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, homogeneousSurvival 1 u = observed u ∧
      frailtySurvival 1 u = observed u) ∧
    (∀ κ : ℝ, 0 < κ → κ < 1 → frailtySurvival κ 1 < homogeneousSurvival κ 1) ∧
    (∀ κ : ℝ, 1 < κ → homogeneousSurvival κ 1 < frailtySurvival κ 1) ∧
    (HasDerivAt (fun κ => homogeneousSurvival κ 1) (observed 1 * log (observed 1)) 1 ∧
      HasDerivAt (fun κ => frailtySurvival κ 1) (-exp (-2)) 1 ∧
      observed 1 * log (observed 1) < -exp (-2)) ∧
    Tendsto (fun κ => frailtySurvival κ 1 - homogeneousSurvival κ 1) (𝓝 1) (𝓝 0) :=
  ⟨fun u _ => observational_equivalence u, fun _ => finite_shift_below,
    fun _ => finite_shift_above, infinitesimal_shift, finite_gap_tends_to_zero⟩

-- ---- \ref{prop:proportional-bias-decomp} Part (2) binary witness (0, p) only; Part (1) continuous-time bias decomposition and general Part (2) omitted ----
-- > \begin{proposition}[Exact bias decomposition and discrete proportional-odds gap]
-- > \label{prop:proportional-bias-decomp}
-- > \begin{enumerate}[label=(\arabic*)]
-- >   \item Under Assumption~\ref{ass:unconfoundedness}(a) for $Y_{i,t}(g) = \1\{g > t\}$, let $\delta\lambda_i(u) := \lambda_i(u) - \tilde\lambda(u, X_i)$, $\delta\Lambda_i(t) := \int_0^t \delta\lambda_i(u)\,du$, and $b(\tilde\lambda_i) := -\kappa e^{-\kappa\tilde\Lambda_i(t)}$. Then \eqref{eq:rb-onestep} has population bias
-- >   \begin{equation}
-- >   \label{eq:prop-bias-decomp}
-- >     \Bias(\kappa)
-- >     = \oE\!\left[\int_0^t \bigl(\tilde\gamma(u, X_i)S_i(u) - b(\tilde\lambda_i)\bigr)\,\delta\lambda_i(u)\,du\right]
-- >     - \oE\!\left[e^{-\kappa\tilde\Lambda_i(t)}\Bigl(e^{-\kappa\delta\Lambda_i(t)} - 1 + \kappa\delta\Lambda_i(t)\Bigr)\right].
-- >   \end{equation}
-- >   Whenever $\Pr(\delta\Lambda_i(t) \ne 0) > 0$, the second term is nonzero and independent of $\tilde\gamma$.
-- >   \item In discrete time at $t = 1$, the proportional-odds shift $\frac{\tilde\lambda_i}{1 - \tilde\lambda_i} = \kappa\frac{\lambda_i}{1 - \lambda_i}$ induces survival $\tilde S_i(1; \kappa) = \frac{1 - \lambda_i}{1 + (\kappa - 1)\lambda_i}$. Replacing $\lambda_i$ by $\bar\lambda(X_i) := \E[\lambda_i \mid X_i]$ incurs derivative bias
-- >   \[
-- >     \left.\frac{d}{d\kappa}\right|_{\kappa=1}\oE\bigl[\tilde S(\bar\lambda(X_i); \kappa) - \tilde S_i(1; \kappa)\bigr]
-- >     = -\oE\bigl[\Var(\lambda_i \mid X_i)\bigr],
-- >   \]
-- >   which equals $-p^2/4$ when $\lambda_i \mid X_i$ takes values $0$ and $p$ with probability $1/2$ each.
-- > \end{enumerate}
-- > \end{proposition}
/-- Part (2), binary witness: for individual one-period hazards `0` and `p` with
probability `1/2` each, the derivative of the shifted pooled risk at `κ = 1` exceeds
that of the shifted mixture by `p^2 / 4` (equivalently, the survival derivative bias
is `-p^2 / 4`). -/
theorem proportionalOddsGap (p : ℝ) :
    deriv (fun κ => shiftedOddsRisk κ (p / 2)) 1 -
      deriv (fun κ => (shiftedOddsRisk κ 0 + shiftedOddsRisk κ p) / 2) 1 = p ^ 2 / 4 :=
  odds_derivative_gap p

open PanelRevision.Section4BiasLoss
variable {Ω H B G : Type*} [Fintype Ω] [AddCommGroup B] [Module ℝ B]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

-- ---- \ref{thm:additive-orthogonality} Parts (2)--(3) in discrete time on finite Omega for quadratic/positive-part losses; Part (1) continuous-time stochastic transport and O(1/T_eff) rate remain open ----
-- > \begin{theorem}[Orthogonality of additive and competing-risks hazard shifts]
-- > \label{thm:additive-orthogonality}
-- > Suppose Assumption~\ref{ass:unconfoundedness} holds and forced and natural adoption at date $u$ share conditional mean endpoint $\mu_i(u) = \E[Y_{i,t}(u) \mid \F_{i,u}]$.
-- > \begin{enumerate}[label=(\arabic*)]
-- >   \item Under \eqref{eq:add-shift-ct} in continuous time, suppose both terms below are absolutely integrable. Then
-- >   \begin{equation}
-- >   \label{eq:add-decomp-ct}
-- >     \psi_{\mathrm{add}}(\epsilon)
-- >     = \oE\bigl[Y_{i,t}\,e^{-\epsilon H_i(A_i \wedge t)}\bigr]
-- >     + \oE\!\left[\int_0^t \epsilon h(u, H_{i,u})\,e^{-\epsilon H_i(u)}\,\mu_i(u)\,R_{i,u}\,du\right].
-- >   \end{equation}
-- >   For pure survival $Y_{i,t}(g) = \1\{g > t\}$, the second term vanishes, $\psi_{\mathrm{add}}(\epsilon) = \oE[\1\{A_i > t\}e^{-\epsilon H_i(t)}]$, and $\psi_{\mathrm{add}}'(0) = -\oE[\1\{A_i > t\}H_i(t)]$ along admissible shifts.
-- >   \item Under \eqref{eq:add-shift-dt} over periods $s \in \{0, \dots, k\}$ with $\ell_{i,s} := S_i^{\mathrm{clk}}(s)\delta_s(H_{i,s})$ and both terms below absolutely integrable,
-- >   \begin{equation}
-- >   \label{eq:add-decomp-dt}
-- >     \psi_{\mathrm{clk}}
-- >     = \oE\bigl[S_i^{\mathrm{clk}}(A_i \wedge (k+1))\,Y_{i,t}\bigr]
-- >     + \oE\!\left[\sum_{s=0}^{k} \1\{A_i > s\}\,\ell_{i,s}\,\mu_i(s)\right].
-- >   \end{equation}
-- >   When $\lambda_{i,s} > 0$ a.e.\ where $\1\{A_i \ge s\}(1 - \lambda_{i,s})\ell_{i,s} > 0$ (or $\lambda_i(u) > 0$ a.e.\ where $R_{i,u}\epsilon h(u, H_{i,u}) \ne 0$), the latent event weight is $\gamma_i^\star(s) = \ell_{i,s}(1 - \lambda_{i,s})/\lambda_{i,s}$ on $\{A_i = s\}$ (or $\epsilon h(u, H_{i,u})e^{-\epsilon H_i(u)}/\lambda_i(u)$ on $dN_i(u)$).
-- >   \item Let $\tilde\phi \in \F$ minimize \eqref{eq:pop-balance} under quadratic or positive-part loss with source $dN_i(u)$ and target $\epsilon h(u, H_{i,u})e^{-\epsilon H_i(u)}R_{i,u}\,du$ (or their discrete analogs in~(2)), assuming finite first moment of the observed stopped-clock term, finite event-row second moment of $Y_{i,t}$, $\F \subset L_2(\sigma) \cap L_1(\abs{\tau})$, and $\mu \in L_1(\abs{\tau})$. Set $\tilde\psi_{\mathrm{add}} := \oE[Y_{i,t}e^{-\epsilon H_i(A_i \wedge t)}] + \oE[\int_0^t \dchis(\tilde\phi(u, H_{i,u}))Y_{i,t}\,dN_i(u)]$ (or its discrete analog). For every extended minimizer $(f^\star, \beta_\mu^\star)$ of \eqref{eq:extended-oracle} and every $\tilde\mu \in \F$ with $\Delta_i(u) := \mu_i(u) - \tilde\mu(u, H_{i,u})$,
-- >   \begin{equation}
-- >   \label{eq:add-bias-bound}
-- >     \abs{\tilde\psi_{\mathrm{add}} - \psi_{\mathrm{add}}}
-- >     \le \abs{\beta_\mu^\star}\!\left(\oE\!\left[\int_0^t \Delta_i(u)^2\,dN_i(u)\right] + \iota\rho(\tilde\mu)^2\right)
-- >   \end{equation}
-- >   (with $\sum_{s=0}^k \1\{A_i = s\}\Delta_i(s)^2$ in discrete time). Under Definition~\ref{ass:slope-stability} and $\oE[\int_0^t \Delta_i(u)^2\,dN_i(u)] + \iota\rho(\tilde\mu)^2 = O(1/\Teff)$, the bias is $O(1/\Teff)$ with no weight chaining.
-- > \end{enumerate}
-- > \end{theorem}
/-- 2. A finite competing clock on the common untreated history, with natural
events winning ties (Parts (2) and (3) in discrete time; path-conditioned
continuous-time factorization and pure-survival derivative are checked in
`ContinuousClock.lean`). Given the latent profile, adoption preserves the mean
endpoint μ at that date on natural-event cells. The no-adoption mark is shared. -/
theorem competingClock (M : ClockModel Ω H) {n : ℕ} (y μ : Ω → Fin n → ℝ) (never : Ω → ℝ)
    (transport : M.MeanTransport y μ) (d : B →ₗ[ℝ] (Fin n → H → ℝ)) (pen : B →ₗ[ℝ] G)
    (l : Loss) (θ f m : B) (β : ℝ) :
    M.counterfactual μ never = M.direct y never + ∑ z : Ω × Fin n, M.clockMass z * μ z.1 z.2 ∧
    (l ≠ .exponential → (M.balance d pen μ).Fits l θ f β →
    |M.estimate y never (fun s h => l.score (d θ s h)) - M.counterfactual μ never| ≤
      |β| * ((∑ z : Ω × Fin n, M.eventMass z * (μ z.1 z.2 - d m z.2 (M.history z.1 z.2))^2)
        + 2 * ‖pen m‖^2)) := by
  have direct : M.direct y never = M.direct μ never := M.transport_weighted transport _ _
  constructor
  · rw [direct, M.factorization]
  · intro hl fits
    unfold ClockModel.estimate
    rw [direct, M.transport_weighted transport (fun w s => l.score (d θ s (M.history w s)))]
    exact (M.biasBound μ never d pen l hl θ f m β fits).1

-- ---- \ref{prop:clock-witness} ----
-- > \begin{proposition}[Necessity of extended-slope stability]
-- > \label{prop:clock-witness}
-- > In a single-period competing-clock model ($k = 0$) with constant history, equiprobable types $U \in \{0, 1\}$ with hazards $\lambda(0) = 1/4$ and $\lambda(1) = 3/4$, clock $\delta \in [0, 1]$, zero no-adoption mark, and $a \in \R$, let Model~A give both types event distribution $\frac14\delta_a + \frac34\delta_0$ ($\mu_A \equiv a/4$) and let Model~B set $\mu_B(0) = a$, $\mu_B(1) = 0$. Then:
-- > \begin{enumerate}[label=(\arabic*),nosep]
-- >   \item Models~A and~B induce identical observed marked laws.
-- >   \item Their competing-clock counterfactual means satisfy $\psi_{\mathrm{clk},B} - \psi_{\mathrm{clk},A} = a\delta/4$.
-- >   \item In Model~B with $\F = \R$ and $\iota = 0$, $\tilde\mu = a/4$ has event-weighted squared residual $\oE[\1\{A_i = 0\}(\mu_B(U_i) - a/4)^2] = 3a^2/32$, whereas for $a \ne 0$ the quadratic extended slope is $\beta_\mu^\star = 8\delta/(3a)$.
-- > \end{enumerate}
-- > \end{proposition}
/-- With constant history and latent hazards 1/4 and 3/4, equal observed marked
laws can yield different shifted means even with overlap and mark transport.
The quadratic extended slope `β_μ^* = 8δ / (3a)` is also proved in
`ClockExample.extended_slope`. -/
theorem competingClockWitness (a δ : ℝ) (hδ : δ ∈ Set.Icc 0 1) :
    let M := ClockExample.model δ hδ
    (∀ g never, M.observed (ClockExample.eventA a g) (fun _ => never) =
      M.observed (ClockExample.eventB a g) (fun _ => never)) ∧
    M.counterfactual (ClockExample.eventB a id) (fun _ => 0) -
      M.counterfactual (ClockExample.eventA a id) (fun _ => 0) = a * δ / 4 ∧
    (∑ z : Bool × Fin 1, M.eventMass z * (ClockExample.eventB a id z.1 z.2 - a/4)^2) = 3*a^2/32 ∧
    (a ≠ 0 → ∀ b β, ClockExample.quadraticObjective δ a (δ/3) (8*δ/(3*a)) ≤
      ClockExample.quadraticObjective δ a b β) :=
  ⟨ClockExample.same_observed a δ hδ, ClockExample.shifted_gap a δ hδ, ClockExample.event_residual a δ hδ,
    ClockExample.extended_slope a δ⟩

open Forward
variable {U : Type*} [Fintype H] [Fintype U] [DecidableEq H] [DecidableEq U]

-- ---- \ref{thm:dynamic-never-adopt} Parts (1)--(2) on finite laws for quadratic/positive-part losses; general 1-Lipschitz links and Part (3) forced adoption at g <= k omitted ----
-- > \begin{theorem}[Forward-chained non-negative balancing for never-adoption]
-- > \label{thm:dynamic-never-adopt}
-- > Suppose Assumption~\ref{ass:unconfoundedness}(b) holds over $s = 0, \dots, k$ with $Y_{i,k} = Y_{i,k}(\infty)$ on $\{W_{i,k} = 0\}$, $\E[\abs{Y_{i,k}(\infty)} \mid H_{i,s}, U_i] \le M$ on $\{W_{i,s-1} = 0\}$ ($W_{i,-1} := 0$), and $\oE[\tilde\gamma_{i,s}] < \infty$ in \eqref{eq:stage-balance}--\eqref{eq:chained-weights} with $\dchis \ge 0$.
-- > \begin{enumerate}[label=(\arabic*)]
-- >   \item With $Q_{i,s}$ in \eqref{eq:bellman-Q}, regardless of $O(1)$ misspecification in $\tilde\gamma_{i,s-1}$,
-- >   \begin{equation}
-- >   \label{eq:telescope}
-- >     \Bias_k := \oE[\tilde\gamma_{i,k} Y_{i,k}] - \oE[Y_{i,k}(\infty)]
-- >     = \sum_{s=0}^k \oE\!\left[\tilde\gamma_{i,s-1}\Bigl((1 - W_{i,s})\dchis\!\bigl(\tilde\phi_s(H_{i,s})\bigr) - 1\Bigr)\,Q_{i,s}(H_{i,s}, U_i)\right].
-- >   \end{equation}
-- >   \item If $\dchis \ge 0$ is $1$-Lipschitz and $\F_s \subset L_2(\sigma_s) \cap L_1(\tau_s)$ for the stage-$s$ measures $(\sigma_s, \tau_s)$ in \eqref{eq:stage-balance}, then for any stagewise extended minimizers $(f_s^\star, \beta_s^\star)$ by $Q_{i,s}$ and any $\tilde Q_s \in \F_s$ with $\Delta_{i,s} := Q_{i,s}(H_{i,s}, U_i) - \tilde Q_s(H_{i,s})$,
-- >   \begin{equation}
-- >   \label{eq:dynamic-bias-bound}
-- >     \abs{\Bias_k}
-- >     \le \sum_{s=0}^k \abs{\beta_s^\star}\!\left(\oE\bigl[\tilde\gamma_{i,s-1}(1 - W_{i,s})\Delta_{i,s}^2\bigr] + \iota_s\rho_s(\tilde Q_s)^2\right).
-- >   \end{equation}
-- >   \item For forced adoption at $g\le k$, (1)--(2) hold for $\oE[\tilde\gamma_{i,g}Y_{i,k}]-\oE[Y_{i,k}(g)]$ with stages $0,\ldots,g$. Use $Y_{i,k}(g)$ in the moment bound and $Q_{i,s}$, and impose consistency on $\{A_i=g\}$. At stage $g$ replace $1-W_{i,g}$ by $\1\{A_i=g\}$ in \eqref{eq:stage-balance}--\eqref{eq:dynamic-bias-bound} and the stage hypotheses.
-- > \end{enumerate}
-- > \end{theorem}
/-- 3. Under never adoption (Parts (1) and (2)), within each at-risk (history, frailty) cell,
staying untreated preserves the mean never-adopt outcome. Each stage fits its
observable score against the actual nonnegative incoming weights. -/
theorem neverAdoption (P : Law Ω H U) (A : ℕ → Stage H B G) (n : ℕ)
    (seq : P.Sequential n) (hc : P.Consistent n) :
    P.weighted (score A) n P.observed - P.mean P.never =
      ∑ s ∈ Finset.range n, P.stageBias (score A) s ∧
    (Fits P A n → |P.weighted (score A) n P.observed - P.mean P.never| ≤
      ∑ s ∈ Finset.range n, |(A s).β| * (residualMoment P A s + 2 * ‖(A s).pen (A s).m‖^2)) :=
  ⟨neverAdopt_telescope P (score A) n seq hc, fun fit => (neverAdopt_bias_bound P A n seq hc fit).1⟩

end StaggeredHazard

open MeasureTheory ProbabilityTheory Filter InferenceToolkit
open scoped Topology NNReal
namespace StaggeredHazard.Reader
open Forward Volterra Sampling

-- ---- \ref{lem:mass} ----
-- > \begin{lemma}[Surviving mass]\label{lem:mass}
-- > For every predictable rate with finite integral up to exit, $M_i^\alpha=C_i\Gamma_i^\alpha$ satisfies
-- > \begin{equation}\label{eq:mass}
-- >  M_i^\alpha(T)-1=\int_\U dM_i^\alpha,\qquad
-- >  dM_i^\alpha=\Gamma_i^\alpha(u-)\{C_i(u)\alpha_i(u)\nu(du)-dN_i(u)\}.
-- > \end{equation}
-- > \end{lemma}
-- proved by: massProof from ReaderProofs
/-- Product rule on a grid and for one continuous exit with an integrable
rate, extended by zero after exit. -/
def survivingMass : Prop :=
  (∀ (Δ : ℝ) (α C : ℕ → ℝ), C 0 = 1 → ∀ n, C n * growth Δ α n - 1 =
      ∑ s ∈ Finset.range n, growth Δ α s * (C (s+1) * α s * Δ - (C s - C (s+1)))) ∧
  (∀ {T τ : ℝ}, 0 < τ → 0 ≤ T → ∀ {α : ℝ → ℝ}, IntervalIntegrable α volume 0 T →
    JumpProcess.weight τ α T - 1 =
    (∫ u in Set.Ioc 0 T, JumpProcess.risk τ u * JumpProcess.growth α u * α u) -
      if τ ≤ T then JumpProcess.growth α τ else 0)

-- ---- \ref{thm:volterra} continuous normalization/density/bias under bounded predictable tests and explicit Fubini integrability, plus finite-grid bias bound; sample normalization, unbounded tests and continuous Part (iii) rate remain open ----
-- > \begin{theorem}[Survival-weighted hazard balance]\label{thm:volterra}
-- > Suppose Assumption~\ref{ass:unconfoundedness}(b) holds, $\dchis\ge0$, $Y_T=Y_T(\infty)$ on survival, and the conditional first absolute moment of $Y_T(\infty)$ given $\F_{i,u}$ is bounded on the risk set. Let $\tilde\phi$ solve~\eqref{eq:volterra} with finite measures $\sigma=\sigma_{\tilde\phi}$ and $\tau=\tau_{\tilde\phi}$, $\sigma\alpha_{\tilde\phi}<\infty$ and differentiation under the integral valid in the constant direction.
-- > \begin{enumerate}[label=(\roman*),nosep]
-- > \item If $\rho(1)=0$, then $\oE M_{\tilde\phi}(T)=1$ and $\mathbb P_n M_{\hat\phi}(T)=1$ at every sample solution of~\eqref{eq:volterra-score}.
-- > \item For $Q$ in~\eqref{eq:bellman-Q}, the population bias is
-- > \begin{equation}\label{eq:volterra-bias}
-- >  \Bias_\infty=\oE M_{\tilde\phi}(T)Y_T-\oE Y_T(\infty)
-- >  =\sigma\{\dchis(\tilde\phi)Q\}-\tau Q .
-- > \end{equation}
-- > On latent rows the density $d\tau/d\sigma$ is $\lambda_i(u)$ in continuous time and $\lambda_{i,s}/\{\Delta(1-\lambda_{i,s})\}$ at visits with $\lambda_{i,s}<1$ throughout the risk set.
-- > \item Under the conditions of Lemma~\ref{lem:bregman-comparison} with response $Q$, each extended minimizer and $f\in\F$ give
-- > \[
-- >  |\Bias_\infty|\le|\beta_Q^\star|\{C_\chi\sigma(Q-f)^2+\iota\rho(f)^2\}.
-- > \]
-- > In particular, suppose $C_\chi$ and $|\beta_Q^\star|$ are bounded and one joint forecast $f$ satisfies
-- > \[
-- >  \oE[w_{\tilde\phi} C(Q-f)^2](u)\lesssim 1/\Teff(u)
-- >  \qquad\text{and}\qquad
-- >  \iota\rho(f)^2\lesssim\int_\U\nu(du)/\Teff(u).
-- > \]
-- > Then $|\Bias_\infty|\lesssim\int_\U\nu(du)/\Teff(u)$.
-- > \end{enumerate}
-- > \end{theorem}
-- proved by: volterraProof from ReaderProofs
/-- Continuous normalization, density and forecast projection, then one
joint grid fit over finite histories. The continuous intensity is specified
in the enlarged filtration. The grid bound is for quadratic and positive-part
loss with penalty scaled by √(η/2). -/
def survivalWeightedBalance : Prop :=
  (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ) (τ : Ω → ℝ) (α : Ω → ℝ → ℝ)
    (_time : 0 ≤ T) (_exit : ∀ᵐ w ∂P, 0 < τ w)
    (_rate : ∀ᵐ w ∂P, IntervalIntegrable (α w) volume 0 T)
    (_person : Integrable (fun w => PopulationBound.accrued T (τ w) (α w)) P)
    (_event : Integrable (fun w => PopulationBound.lost T (τ w) (α w)) P)
    (_constant : (∫ w, PopulationBound.accrued T (τ w) (α w) ∂P) = ∫ w, PopulationBound.lost T (τ w) (α w) ∂P),
    (∫ w, JumpProcess.weight (τ w) (α w) T ∂P) = 1) ∧
  (∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ} {E : JumpProcess.Exit Ω T} {F : Filtration ℝ≥0 m}
    (_L : JumpProcess.ExitLaw P F E) (α Q : Ω → ℝ → ℝ)
    (_pred : JumpProcess.Pred F T (fun w t => JumpProcess.growth (α w) t * Q w t)),
    Flow.events P E α Q = Flow.source P E α E.l Q) ∧
  (∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ} {E : JumpProcess.Exit Ω T} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] (_L : JumpProcess.ExitLaw P F E) (α Q : Ω → ℝ → ℝ) (Y Y₀ : Ω → ℝ)
    (_rate : ∀ᵐ w ∂P, IntervalIntegrable (α w) volume 0 T)
    (_consistency : ∀ᵐ w ∂P, T < E.τ w → Y w = Y₀ w)
    (_initial : Integrable Y₀ P)
    (_person : Integrable (fun w => PopulationBound.accrued T (E.τ w) (α w) * Y₀ w) P)
    (_event : Integrable (fun w => PopulationBound.lost T (E.τ w) (α w) * Y₀ w) P)
    (pre : MeasurableSpace (Ω × ℝ)) (_sub : pre ≤ Prod.instMeasurableSpace)
    (_cond : (Flow.rows P T)[(fun z => Y₀ z.1) | pre] =ᵐ[Flow.rows P T] Function.uncurry Q)
    (_a : Flow.Testable P E α α Y₀ Q pre) (_l : Flow.Testable P E α E.l Y₀ Q pre)
    (_full : JumpProcess.Pred F T (fun w t => JumpProcess.growth (α w) t * Y₀ w))
    (_pred : JumpProcess.Pred F T (fun w t => JumpProcess.growth (α w) t * Q w t)),
    (∫ w, JumpProcess.weight (E.τ w) (α w) T * Y w ∂P) - (∫ w, Y₀ w ∂P) =
      Flow.source P E α α Q - Flow.events P E α Q) ∧
  ∀ {Ω H U B G : Type*} [Fintype Ω] [Fintype H] [Fintype U]
    [DecidableEq H] [DecidableEq U] [AddCommGroup B] [Module ℝ B]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (P : Law Ω H U) (A : Model H B G) (θ : B) (pos : ∀ s h, 0 ≤ rate A θ s h)
    (n : ℕ),
  let D := Volterra.fit P A θ pos n
  ((∑ z : Fin n × Ω, residual P A θ z.1 z.2) = 0 →
    P.weighted (step A θ) n (fun _ => 1) = 1) ∧
  (∀ one, (∀ s h, A.d one s h = 1) → A.pen one = 0 →
    (∀ b, (D.design A.loss).objective (θ,0) ≤ (D.design A.loss).objective (b,0)) →
      P.weighted (step A θ) n (fun _ => 1) = 1) ∧
  (∀ w p : ℝ, p < 1 → w * (1-p) * A.Δ * (p / (A.Δ * (1-p))) = w * p) ∧
  (P.Sequential n → P.Consistent n →
    Volterra.bias P A θ n =
      ∑ z : Fin n × Ω, residual P A θ z.1 z.2 * P.continuation z.1 (P.key z.1 z.2) ∧
    (A.loss ≠ .exponential → ∀ (f m : B) (β : ℝ), D.Fits A.loss θ f β →
      |Volterra.bias P A θ n| ≤ |β| * ((∑ z : Fin n × Ω, D.source z *
        (D.response z - D.feature m z)^2) + 2 * ‖A.pen m‖^2)))


-- ---- \ref{lem:bregman-comparison} ----
-- > \begin{lemma}[Extended-problem Bregman bias bound]
-- > \label{lem:bregman-comparison}
-- > Let $\sigma$ be a finite non-negative measure and $\tau$ a finite signed measure on $Z$, let $\F$ be a linear function space with Hilbert seminorm $\rho(f) = \norm{P_{\mathrm{pen}}f}_{\mathcal H}$ and $\iota > 0$, and let $\chis : \R \to \R$ be convex and differentiable. Suppose $\tilde\phi \in \F$ minimizes \eqref{eq:pop-balance}, $(f^\star, \beta_\mu^\star) \in \F \times \R$ minimizes \eqref{eq:extended-oracle} with $\phi_\mu^\star = f^\star + \beta_\mu^\star\mu$, and $\tilde\mu \in \F$ with $\Delta := \mu - \tilde\mu$, where either (a)~$\dchis$ is globally $1$-Lipschitz ($C_\chi := 1$, $I := \R$) and $\F + \operatorname{span}\{\mu\} \subset L_2(\sigma) \cap L_1(\abs{\tau})$, or (b)~$\F + \operatorname{span}\{\mu\} \subset L_\infty(\sigma) \cap L_1(\abs{\tau})$ and $\tilde\phi, \phi_\mu^\star, \phi_\mu^\star - \beta_\mu^\star\Delta$ take values $\sigma$-a.e.\ in an interval $I \subseteq \R$ on which $\dchis$ is $C_\chi$-Lipschitz ($C_\chi > 0$). Then
-- > \begin{equation}
-- > \label{eq:abstract-bias-bound}
-- >   \left|\int \dchis(\tilde\phi)\,\mu\,d\sigma - \int \mu\,d\tau\right|
-- >   \le \abs{\beta_\mu^\star}\!\left(C_\chi\int \Delta^2\,d\sigma + \iota\rho(\tilde\mu)^2\right)
-- >   \le \abs{\beta_\mu^\star}\!\left(\sqrt{C_\chi\int \Delta^2\,d\sigma} + \sqrt{\iota}\,\rho(\tilde\mu)\right)^2.
-- > \end{equation}
-- > \end{lemma}
-- proved by: comparisonProof from ReaderProofs
/-- Both inequalities from the restricted and extended minima. Population
supplies integrability of losses and directional scores on the extended
class. The Lipschitz inequality is needed only at the fitted pair. -/
def forecastComparison : Prop :=
  ∀ {Ω X G : Type*} [MeasurableSpace Ω] [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (P : PanelRevision.Section4Bias.Population Ω X G) (F : Submodule ℝ X) (θ f μ m : X) (β L : ℝ)
    (_convex : ConvexOn ℝ Set.univ P.χ) (_dχ : ∀ x, HasDerivAt P.χ (P.link x) x)
    (_hθ : θ ∈ F) (_hf : f ∈ F) (_hm : m ∈ F) (_free : P.pen μ = 0)
    (_minimum : ∀ y ∈ F, PanelRevision.Section4Bias.loss P θ ≤ PanelRevision.Section4Bias.loss P y)
    (_extended : ∀ y, PanelRevision.Section4Bias.loss P (f + β • μ) ≤ PanelRevision.Section4Bias.loss P y)
    (_hL : 0 < L) (_lip : ∀ᵐ w ∂P.W,
      |P.link (P.eval (f + β • μ) w) - P.link (P.eval θ w)| ≤
      L * |P.eval (f + β • μ) w - P.eval θ w|)
    (_hΔ : Integrable (fun w => (P.eval (μ-m) w)^2) P.W),
    let V := L * (∫ w, (P.eval (μ-m) w)^2 ∂P.W)
    |PanelRevision.Section4Bias.test P θ μ| ≤ |β| * (V + 2 * ‖P.pen m‖^2) ∧
    |β| * (V + 2 * ‖P.pen m‖^2) ≤ |β| * (Real.sqrt V + Real.sqrt 2 * ‖P.pen m‖)^2

-- ---- \ref{lem:inf-decomp} ----
-- > \begin{lemma}[Exact decomposition]\label{lem:inf-decomp}
-- > Write $v=\hat\phi-\tilde\phi$, $\varepsilon=Z-\E(Z\mid\mathcal D)$ for the outcome noise given the design, and $\Delta_\omega=\mu-h_\omega$. For either sample measure, on the event of attainment, the error beyond $\Bias_N+(P-\oE)V$ is
-- > \begin{align*}
-- >  R_\varepsilon&=P[(\hat\gamma-\tilde\gamma)\varepsilon],\\
-- >  R_{\rm lin}&=(P-\oE)[I\omega v\Delta_\omega],\\
-- >  R_{\rm nl}&=P[(\hat\gamma-\tilde\gamma-I\omega v)\Delta_\omega]
-- > \end{align*}
-- > summed over these three terms. Hold $v$ fixed inside $\oE$.
-- > \end{lemma}
-- proved by: decompositionProof from ReaderProofs
/-- Exact identity on attainment under either linear trajectory average. -/
def exactDecomposition : Prop :=
  ∀ {W : Type*} (A : Averages W) (Y : Marks W) (F : Weights W),
    Equations A Y F → clockError A Y F - clockScore A Y F =
      noise A Y F + linearTerm A Y F + curvature A Y F

-- ---- \ref{thm:inf-main} rate, expansion and CLT conditional on local curvature, score control, remainder bounds and Moments; derivation from (a)--(c) and fit existence remain open ----
-- > \begin{theorem}[An extra clock]\label{thm:inf-main}
-- > Given the design $\mathcal D$ (all latent characteristics, dates and histories through the decision at exit or the cutoff), assume $Z_i$ has bounded conditional fourth moment, conditional variance at least $c>0$ and, on eligible events, conditional mean $\mu_i(A_i)$. Suppose $m1,\tau1\ge c$, $\mu$ is integrable on the target, and use one of the following conditions.
-- > \begin{enumerate}[label=(\alph*),nosep]
-- > \item Suppose $\oE L(h)^2\lesssim\|h\|_\iota^2$. For $\chis(x)=x^2/2,e^x$ or $x_+^2/2$, there is a bounded $b\in\F$ with $\rho(b)\lesssim1$, $a\sqrt\iota=o(1)$ and $\tau h=m\{\dchis(b)h\}$ for $h\in\F$. For $x_+^2/2$ also require
-- > \[
-- >  m(\1\{b>0\}h^2)+\iota\rho(h)^2\gtrsim\|h\|_\iota^2,\qquad
-- >  a^4m\{|b|\le K a(\sqrt\iota+r)\}=o(1)
-- > \]
-- > for each fixed $K$. For entropy require $a^3=o(\sqrt n)$ or a bounded $f\in\F$ with $m\{(\mu-f)^2\}+\iota\rho(f)^2\lesssim a^{-2}$ on latent event rows.
-- > \item For quadratic loss or entropy, $\iota\asymp1$ and $\|h-mh/(m1)\|_\infty\lesssim\rho(h)$ on both sets of rows.
-- > \item For signed quadratic loss take $|\tau h|\lesssim\|h\|_\iota$ for all $h\in\F$, and a bounded forecast $f$ satisfying the approximation bound in (a).
-- > \end{enumerate}
-- > Write $\omega=\ddchis(\tilde\phi)$, taking zero at the kink, and define
-- > \begin{align}
-- >  h_\omega=\tilde\mu_\omega&=\argmin_{h\in\F}\{\oE[I\omega(\mu-h)^2]+\iota\rho(h)^2\},\label{eq:projection}\\
-- >  V_i&=D_i+L_i(h_\omega)+\tilde\gamma_i(Z_i-h_\omega(e_i)),\quad
-- >  \Bias_N=\oE[\tilde\gamma\mu-L(\mu)].\notag
-- > \end{align}
-- > The population fits exist and with probability tending to one the sample fit exists. We have $\|\hat\phi-\tilde\phi\|_\iota=O_p(r)$ and
-- > \begin{equation}\label{eq:inf-main}
-- >  \hat\psi-\psi=\Bias_N+(\mathbb P_n-\oE)V+o_p(n^{-1/2}).
-- > \end{equation}
-- > With $s_V^2=n^{-1}\sum_i\Var_{P_i}V_i$ we have $c\le s_V^2\lesssim1$ and $\sqrt n(\hat\psi-\psi-\Bias_N)/s_V\Rightarrow N(0,1)$.
-- > \end{theorem}
-- proved by: clockProof from ReaderProofs
/-- Conditional on local curvature, score control, remainder estimates and score
moments. Derivation of these inputs in (a)–(c) is separate. -/
def extraClock : Prop :=
  ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Pr : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Pr n)]
    {W : ℕ → Type*}
    (A : ∀ n, Ω n → Averages (W n)) (Y : ∀ n, Marks (W n)) (F : ∀ n, Ω n → Weights (W n))
    (X : ∀ n, Fin n → Ω n → ℝ) (s r : ℕ → ℝ)
    (_mom : Moments Pr X s)
    (_meas : ∀ n, AEMeasurable (fun w => clockError (A n w) (Y n) (F n w)) (Pr n))
    (segment : ∀ n, Ω n → Segment)
    (b : ℝ → ℕ → ℝ) (_small : ∀ K > 0, Tendsto (fun (n : ℕ) => Real.sqrt n * b K n) atTop (𝓝 0))
    {good : ℝ → ∀ n, Ω n → Prop} (_loc : Localized Pr good)
    (_onGood : ∀ K > 0, ∀ n w, good K n w →
      (segment n w).Control K (r n) ∧
      Equations (A n w) (Y n) (F n w) ∧ clockScore (A n w) (Y n) (F n w) = fluct X n w ∧
      |noise (A n w) (Y n) (F n w)| + |linearTerm (A n w) (Y n) (F n w)| +
        |curvature (A n w) (Y n) (F n w)| ≤ b K n),
    let error := fun n w => clockError (A n w) (Y n) (F n w)
    ReaderProbability.BigOp Pr (fun n w => (segment n w).distance) r ∧ Expansion Pr error X ∧
      TendstoInDistribution (fun (n : ℕ) w => Real.sqrt n * error n w / s n)
        atTop id Pr (gaussianReal 0 1)

-- ---- \ref{thm:inf-chain} abstract metric contraction and CLT conditional on Refit, Moments and Taylor/derivative/penalty bounds; derivation from eq:stability and adjoint construction remain open ----
-- > \begin{theorem}[Survival-weighted hazard fit]\label{thm:inf-chain}
-- > Use~\eqref{eq:norm} with the new measures. Take a bounded reference index $b\in\F$ with $\alpha=\dchis\ge0$. On a fixed neighborhood of the range of $b$, assume $\alpha$ twice continuously differentiable with bounded derivatives and $\dot\alpha\gtrsim1$. Suppose for some $0<\epsilon<1$,
-- > \begin{equation}\label{eq:stability}
-- >  \|K_b^{-1}V_b\|_{K_b}\le 1-\epsilon,\qquad
-- >  a\|J_{\oE}(b)\|_{\iota,*}\le c_0
-- > \end{equation}
-- > for sufficiently small $c_0>0$. Here the first norm is the operator norm for the inner product $K_b$ and the second is dual to~\eqref{eq:norm}. In a ball of radius $c_1/a$ about $b$ in the $K_b$ norm, the population refit and, with probability tending to one, the sample refit have unique fixed points. Iteration from within the ball converges and $\|\hat\phi-\tilde\phi\|_\iota=O_p(r)$.

-- > If $a^3=o(\sqrt n)$, define $h_J\in\F$ by
-- > \[
-- >  DJ_{\oE}(\tilde\phi)[v,h_J]=\oE\{Y_T DM_{\tilde\phi}(T)[v]\}\qquad(v\in\F).
-- > \]
-- > Then~\eqref{eq:inf-main} holds for $\hat\psi_\infty$, $\psi=\oE Y_T(\infty)$, $\Bias_N=\Bias_\infty$ and
-- > \begin{equation}\label{eq:never-score}
-- >  V_i=M_{i,\tilde\phi}(T)Y_{i,T}-\int h_J\,dM_{i,\tilde\phi}.
-- > \end{equation}
-- > The normal limit follows whenever $s_V^2\gtrsim1$.
-- > \end{theorem}
-- proved by: chainProof from ReaderProofs
/-- The complete metric space E represents the local ball. The first
implication applies to either refit given the local inequalities and
solvability. The second takes the Taylor, derivative and penalty bounds. -/
def hazardFit : Prop :=
  (∀ {E G : Type*} [MetricSpace E] [Nonempty E] [CompleteSpace E]
    [NormedAddCommGroup G] (F : E → E → G) (R : E → E) (c : ℝ) (k : ℝ≥0),
    Refit F R c k → ∃ u, Converges R u ∧ ∀ x, dist x u ≤ ‖F x x‖ / c / (1 - k)) ∧
  (∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Pr : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Pr n)]
    (fit base : ∀ n, Ω n → Terminal) (pop : ℕ → Terminal)
    (X : ∀ n, Fin n → Ω n → ℝ) (s : ℕ → ℝ)
    (_mom : Moments Pr X s)
    (_meas : ∀ n, AEMeasurable (fun w => (fit n w).T - (pop n).T) (Pr n))
    (p D Dhat : ∀ n, Ω n → ℝ) (q : ℕ → ℝ)
    (b : ℝ → ℕ → ℝ) (_small : ∀ K > 0, Tendsto (fun (n : ℕ) => Real.sqrt n * b K n) atTop (𝓝 0))
    {good : ℝ → ∀ n, Ω n → Prop} (_loc : Localized Pr good)
    (_onGood : ∀ K > 0, ∀ n w, good K n w →
      (base n w).score - (pop n).score = fluct X n w ∧
      (fit n w).I = -p n w ∧ (pop n).I = -q n ∧
      |(fit n w).score - (base n w).score - Dhat n w| +
      |Dhat n w - D n w| + |D n w - (p n w - q n)| ≤ b K n),
    let error := fun n w => (fit n w).T - (pop n).T
    Expansion Pr error X ∧ TendstoInDistribution (fun (n : ℕ) w => Real.sqrt n * error n w / s n)
      atTop id Pr (gaussianReal 0 1))

-- ---- \ref{cor:forecast} grid product rule and expansion given high-probability Taylor, derivative and penalty bounds; eq:stability, pilot localization and continuous martingale calculus remain open ----
-- > \begin{corollary}[Observable hazard]\label{cor:forecast}
-- > Suppose under the pooled law the conditional adoption rate given the observable past is $\alpha_b$ (conditional odds divided by $\Delta$ on a grid), with the smoothness above, $\rho(b)\lesssim1$ and $\iota=o(n^{-1/2})$. Suppose the observable continuation forecast $q\in\F$, bounded with $\rho(q)\lesssim1$, is the value just before each decision of a bounded martingale $Q^{\rm obs}$, stopped at adoption and ending at $Y_T$ on survival. Require $[N,Q^{\rm obs}]=0$ and, on a grid, no forecast update at the decision instant itself. The bracket denotes quadratic covariation, here the sum of the products of simultaneous jumps. Then~\eqref{eq:stability} holds, the unweighted hazard fit starts in the stated ball with probability tending to one, and the expansion holds under $a^2=o(\sqrt n)$ with $(\tilde\phi,h_J)$ replaced by $(b,q)$ in both score and centering.
-- > \end{corollary}
-- proved by: forecastProof from ReaderProofs
/-- Grid product rule, vanishing incoming derivative on predictable
tests, and expansion given Taylor, penalty and derivative bounds with
r = a/√n and u = √η. -/
def observableHazard : Prop :=
  (∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Pr : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Pr n)]
    (fit base : ∀ n, Ω n → Terminal) (pop : ℕ → Terminal)
    (X : ∀ n, Fin n → Ω n → ℝ) (r u : ℕ → ℝ) (p Dhat : ∀ n, Ω n → ℝ)
    (_rate : Tendsto (fun n : ℕ => Real.sqrt n * (r n)^2) atTop (𝓝 0))
    (_ridge : Tendsto (fun n : ℕ => Real.sqrt n * (u n)^2) atTop (𝓝 0))
    {good : ℝ → ∀ n, Ω n → Prop} (_loc : Localized Pr good)
    (_onGood : ∀ K > 0, ∀ n w, good K n w →
      (base n w).score - (pop n).score = fluct X n w ∧
      (fit n w).I = -p n w ∧ (pop n).I = 0 ∧
      |(fit n w).score - (base n w).score - Dhat n w| ≤ K * (r n + u n)^2 ∧
      |Dhat n w| ≤ K * r n * (r n + u n) ∧ |p n w| ≤ K * ((u n)^2 + u n * r n)),
    Expansion Pr (fun n w => (fit n w).T - (pop n).T) X) ∧
  ∀ {W : Type*} (E : (W → ℝ) →ₗ[ℝ] ℝ)
    (n : ℕ) (dM h A : ℕ → W → ℝ) (predictable : ℕ → Set (W → ℝ)),
  (∀ M Q : ℕ → ℝ, M 0 = 1 → M n * Q n - (∑ s ∈ Finset.range n, Q s * (M (s+1) - M s)) =
    Q 0 + ∑ s ∈ Finset.range n, M (s+1) * (Q (s+1) - Q s)) ∧
  ((∀ j < n, ∀ f ∈ predictable j, E (f * dM j) = 0) →
    (∀ j < n, h j * A j ∈ predictable j) → E (∑ j ∈ Finset.range n, h j * A j * dM j) = 0) ∧
  (∀ (fit base pop : Terminal) (p Dhat rem : ℝ),
    fit.I = -p → pop.I = 0 → |fit.score - base.score - Dhat| ≤ rem →
    |(fit.T - pop.T) - (base.score - pop.score)| ≤ rem + |Dhat| + |p|)

-- ---- \ref{thm:inf-ratio} ----
-- > \begin{theorem}[Wald and Anderson--Rubin inference]\label{thm:inf-ratio}
-- > Suppose the preceding expansions apply, outcomes have bounded fourth moments and $\theta$ is bounded with $s^2=s_{V_N-\theta V_B}^2\gtrsim1$. Then
-- > \[
-- >  \sqrt n\{(\hat N-\theta\hat B)-(N-\theta B)-d\}/s\ \Rightarrow\ N(0,1).
-- > \]
-- > Suppose $d=o(n^{-1/2})$ and $\hat s(\theta)/s\ge 1-o_p(1)$.
-- > \begin{enumerate}[label=(\roman*),nosep]
-- > \item If $N=\theta B$ and $\sqrt n B\to\infty$, then $\sqrt n B(\hat N/\hat B-\theta)/s\Rightarrow N(0,1)$. The usual normal interval with standard error $\hat s(\hat N/\hat B)/(\sqrt n|\hat B|)$ has asymptotic coverage at least $1-\alpha$ if the same scale bound holds at the estimated ratio.
-- > \item Without a lower bound on $B$, the set
-- > \[
-- >  \{\theta_0:\sqrt n|\hat N-\theta_0\hat B|\le z_{1-\alpha/2}\hat s(\theta_0)\}
-- > \]
-- > covers any such $\theta$ satisfying $N=\theta B$ with asymptotic probability at least $1-\alpha$.
-- > \end{enumerate}
-- > \end{theorem}
-- proved by: ratioProof from ReaderProofs
/-- The centered contrast expansion and moments give the first limit.
Only the Wald ratio requires a strong denominator. -/
def ratio : Prop :=
  ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Pr n)]
    (N B θ s d : ℕ → ℝ) (Nhat Bhat se seW : ∀ n, Ω n → ℝ)
    (X : ∀ n, Fin n → Ω n → ℝ) (z : ℝ),
  let error := fun n w => contrast Nhat Bhat θ n w - (N n - θ n * B n) - d n
  Moments Pr X s → Expansion Pr error X → (∀ n, AEMeasurable (error n) (Pr n)) →
  TendstoInDistribution (fun (n : ℕ) w => Real.sqrt n * error n w / s n)
    atTop id Pr (gaussianReal 0 1) ∧
  ((∀ n, N n = θ n * B n) → Tendsto (fun (n : ℕ) => Real.sqrt n * d n / s n) atTop (𝓝 0) →
    0 ≤ z → ScaleFloor Pr (fun n w => se n w / s n) →
    Covers Pr z (fun n => {w | Real.sqrt n * |contrast Nhat Bhat θ n w| ≤ z * se n w}) ∧
    (Tendsto (fun (n : ℕ) => Real.sqrt n * B n) atTop atTop →
      ReaderProbability.BigOp Pr (fun (n : ℕ) w => Real.sqrt n * (Bhat n w - B n)) (fun _ => 1) →
      (∀ n, AEMeasurable (Nhat n) (Pr n)) → (∀ n, AEMeasurable (Bhat n) (Pr n)) →
      ScaleFloor Pr (fun n w => seW n w / s n) →
      TendstoInDistribution
        (fun (n : ℕ) w => Real.sqrt n * B n * (Nhat n w / Bhat n w - θ n) / s n)
        atTop id Pr (gaussianReal 0 1) ∧
      Covers Pr z (fun n => {w | Bhat n w ≠ 0 ∧
        |Nhat n w / Bhat n w - θ n| ≤ z * seW n w / (Real.sqrt n * |Bhat n w|)})))

-- ---- \ref{thm:inf-boot} conditional CLT and scale floor given score regularity, refit/normalization remainders and truncated-pair law; derivation from re-solving remains open ----
-- > \begin{theorem}[Re-solving with state multipliers]\label{thm:inf-boot}
-- > Take independent positive multipliers $\alpha_i$ independent of the data, identically distributed with mean one, variance $\tau_\alpha^2>0$ and finite fourth moment. Replace every sample average in a fit by $\mathbb P_n^\alpha h=\sum_i\alpha_i h_i/\sum_i\alpha_i$. Use the same draw for every horizon and both policies. For any fixed linear combination with bounded coefficients, estimate $\hat A$, score $V$ and $s_V^2\gtrsim1$ as above, conditionally in probability,
-- > \[
-- >  \frac{\sqrt n(\hat A^\alpha-\hat A)}{\tau_\alpha\varsigma_V}
-- >  \Rightarrow N(0,1),\qquad
-- >  \varsigma_V^2=s_V^2+\frac1n\sum_i(\E_{P_i}V_i-\oE V)^2.
-- > \]
-- > With the number of independent draws tending to infinity, $\sqrt n$ times their sample standard deviation divided by $\tau_\alpha$ satisfies the lower bound of Theorem~\ref{thm:inf-ratio} for the contrast and also at a consistent ratio.
-- > \end{theorem}
-- proved by: bootstrapProof from ReaderProofs
/-- T is the standardized refit, R the inverse multiplier average,
g the standardized multiplier and u the centered, scaled score. The lower
bound on the draw variance takes a bounded pair law as an input. -/
def bootstrap : Prop :=
  (∀ (n : ℕ) (α V : Fin n → ℝ), 0 < n → (∀ i, 0 < α i) →
    (∑ i, α i * V i) / (∑ i, α i) - avg V =
      (∑ i, (α i - 1) * (V i - avg V)) / (∑ i, α i)) ∧
  (∀ (n : ℕ) (s : ℝ) (μ : Fin n → ℝ), s ≤ pooledScale s μ) ∧
  (∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Pr : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Pr n)]
    {β : Type*} [MeasurableSpace β] (ρ : Measure β)
    [IsProbabilityMeasure ρ] (g : β → ℝ) (_hg : MemLp g 2 ρ) (_mg : Measurable g)
    (_mean : ∫ y, g y ∂ρ = 0) (_var : ∫ y, (g y)^2 ∂ρ = 1)
    (u : ∀ n, Ω n → Fin n → ℝ)
    (_regular : ∀ δ > (0 : ℝ), Tendsto (fun n => (Pr n).real
      {w | ¬ (|∑ i, (u n w i)^2 - 1| ≤ δ ∧ ∀ i, |u n w i| ≤ δ)}) atTop (𝓝 0))
    (T R : ∀ n, Ω n × (Fin n → β) → ℝ)
    (_mT : ∀ n, Measurable (T n)) (_mu : ∀ n i, Measurable (fun w => u n w i))
    (_refit : VanishesInProbability (fun n => (Pr n).prod (Measure.pi fun _ : Fin n => ρ))
      atTop (fun n p => T n p - R n p * ∑ i, u n p.1 i * g (p.2 i)))
    (_normalization : VanishesInProbability
      (fun n => (Pr n).prod (Measure.pi fun _ : Fin n => ρ)) atTop
      (fun n p => (R n p - 1) * ∑ i, u n p.1 i * g (p.2 i))),
    CondTracks Pr (fun n => Measure.pi fun _ : Fin n => ρ) T) ∧
  (∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Pr : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Pr n)]
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (Q : ∀ n, Measure (Ξ n)) [∀ n, IsProbabilityMeasure (Q n)]
    (T D : ∀ n, Ω n × Ξ n → ℝ) (e : ∀ n, Ω n → ℝ),
    CondTracks Pr Q T → (∀ n, Measurable (T n)) → (∀ n, Measurable (D n)) →
    (∀ n, Measurable (e n)) → VanishesInProbability Pr atTop e →
    ReaderProbability.BigOp (fun n => (Pr n).prod (Q n)) D (fun _ => 1) →
    CondTracks Pr Q (fun n p => T n p - e n p.1 * D n p)) ∧
  (∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Pr : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Pr n)]
    {m : ℕ → ℕ} (_hm : Tendsto m atTop atTop)
    (x : ∀ n, Ω n → Fin (m n) → ℝ) (inflate : ℕ → ℝ) (_hi : ∀ n, 1 ≤ inflate n)
    (_pairs : ∀ ε > (0 : ℝ), ∃ K : ℝ, Tendsto (fun n =>
      (Pr n).real {w | truncatedPairs K (x n w) < 1 - ε}) atTop (𝓝 0)),
    ScaleFloor Pr (fun n w => inflate n * Real.sqrt (sampleVariance (x n w))))

-- ---- \ref{cor:inf-diff} algebraic target, residual and penalty-difference identities given stationarity; transfer of inference results remains open ----
-- > \begin{corollary}[Pre-period outcome differencing]\label{cor:inf-diff}
-- > For bounded pre-decision $h$ the clock estimator
-- > \[
-- >  \hat\psi_{\rm diff}=\mathbb P_n[D+L(h)+\hat\gamma(Z-h(e))]
-- > \]
-- > has the same target and the preceding results hold with $\mu-h$ in the projection and bias. Apply the forecast conditions to $\mu-h$. The weights are unchanged. If $h\in\F$, $\hat\psi_{\rm diff}-\hat\psi=\iota\inner{\hat\phi}{h}_\Omega$.
-- > \end{corollary}
-- proved by: differencingProof from ReaderProofs
/-- Exact change of target representation, event noise, and estimator.
The last identity uses stationarity when h belongs to the fitted class. -/
def differencing : Prop :=
  ∀ {W : Type*} (P E : (W → ℝ) →ₗ[ℝ] ℝ) (D Z μ γhat : W → ℝ)
    (L : (W → ℝ) →ₗ[ℝ] (W → ℝ)) (h : W → ℝ),
  E (D + L h + L (μ - h)) = E (D + L μ) ∧
  P (D + L h + γhat * (Z - h)) - P (D + γhat * Z) = P (L h) - P (γhat * h) ∧
  (Z - h) - (μ - h) = Z - μ ∧
  (∀ penalty : ℝ, P (γhat * h) = P (L h) - penalty →
    P (D + L h + γhat * (Z - h)) - P (D + γhat * Z) = penalty)

end StaggeredHazard.Reader

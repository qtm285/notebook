import ReaderNotation

/-!
# Setting 1 and Assumptions 1 and 2

`GeneralConditions` lists the assumptions for the decoupling theorem at
a given rank. Assumption 2 also requires enough effective pre-treatment
periods and quantifies over the approximating rank and signal space.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology ReaderProbability Decoupling.ReaderNotation

namespace Decoupling

/-- Conditions 1, 2(a) and 3 of Assumption 2. `K` represents the column
space of the rank approximation. Typicality and the ridge rate restrict
only indices for which the pre-treatment predictor is nonzero. -/
def GeneralConditions (S : SCSeq) (R : ℕ → ℕ) (K : ∀ n, Submodule ℝ (V n)) : Prop :=
  S.RankApproxSeq R K ∧
  Tendsto (fun n ↦ S.sigTail R n * S.κbarR R n) atTop (𝓝 0) ∧
  S.KrylovTypicalSeqK K ∧
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, Real.sqrt (Real.log n) * S.κbarR R n ≤ C) ∧
  S.RidgeRate R

/-- Condition 2(b) after multiplying by the reciprocal of the effective
sample size. This form includes the zero target direction. -/
def EffectivePeriods (S : SCSeq) (R : ℕ → ℕ) : Prop :=
  Tendsto (fun n ↦ (Real.sqrt (S.κbarR R n) + S.sigTail R n / Real.sqrt n) *
    S.κbarR R n * (S.Dₐ n / (S.η n * S.σ₂ n)) ^ 2) atTop (𝓝 0)

-- ---- \ref{setting:sc} ----
-- > \begin{setting}[Base panel setting]
-- > Consider the panel model \eqref{eq:sc-synthdid-model} and Gaussian noise structure of Section~\ref{sec:sc-setting} with $n,n_e\ge 1$, $p\ge 2$, and $p_e\ge 1$, using the fitted weights $\htheta$ and population weights $\stheta$ of \eqref{eq:sc-weights} with regularization $\eta>1$ ($L=n(\eta^2-1)\sigmatwo^2$).
-- > Write $\lambda_{\min}(\Sigmacol)$ and $\sigmainf^2=\norm{\Sigmacol}$ for the smallest and largest eigenvalues of $\Sigmacol$.
-- > As $n\to\infty$, $\lambda_{\min}(\Sigmacol)$, $\sigmainf^2$, and $\sigma_e^2$ are bounded above and away from zero, and the pre-treatment root-mean-squared fit error of the population weights satisfies $n^{-1/2}\norm{A\stheta-b}\ll\sigma_\tau$, where $\sigma_\tau=\sigma_e\peff^{-1/2}$.
-- > \end{setting}
/-- **Setting 1** (`setting:sc`). The ridge may vary with `n` and need only exceed one.
The remaining fields are `σ_ψ² ≤ σ_e²` (the joint noise covariance is positive semidefinite, which the Gaussian
noise structure implies), `p ≥ 2`, `p_e ≥ 1`, `Σ` symmetric with `λ_min(Σ)` bounded away from
zero and `σ_∞²` bounded above (equivalent to the printed two-sided bounds), `σ_e²` bounded above
and away from zero, and `n^{-1/2}‖Aθ̃ - b‖ ≪ σ_τ`. -/
def SettingSC (S : SCSeq) : Prop :=
  let A := S.A; let b := S.b; let «Σ» := S.«Σ»; let η := S.η
  let p := S.p; let pₑ := S.pₑ
  let «σₑ²» := S.«σₑ²»; let «σ_ψ²» := S.«σ_ψ²»; let σ_τ := S.σ_τ; let «θ̃» := S.«θ̃»
  (∀ n, «σ_ψ²» n ≤ «σₑ²» n) ∧
  (∀ n, 2 ≤ p n ∧ 1 ≤ pₑ n) ∧
  (∀ n, 1 < η n) ∧
  (∀ n, («Σ» n).IsSymm) ∧
  (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n,
    (∀ x : V n, c * ‖x‖ ^ 2 ≤ ⟪x, op («Σ» n) x⟫ ∧ ⟪x, op («Σ» n) x⟫ ≤ C * ‖x‖ ^ 2) ∧
    c ≤ «σₑ²» n ∧ «σₑ²» n ≤ C) ∧
  ((fun n ↦ (Real.sqrt n)⁻¹ * ‖A n («θ̃» n) - b n‖) ≪ σ_τ)

-- ---- \ref{assu:simple-sc} ----
-- > \begin{assumption}[Simple setting: strong factors and stationary $\mathrm{AR}(d)$ noise]
-- > Fix a post-treatment horizon $n_e\ge 1$.
-- > \item \emph{Strong factors:} $\bar A\ne 0$, $\kappa_{\mathrm{sf}}$ is bounded away from zero, and
-- > $\rho$ is bounded, with $\kappa_{\mathrm{sf}},\rho$ as in \eqref{eq:strong-factor-parameters}.
-- > \item \emph{Stationary causal $\mathrm{AR}(d)$ noise:} for fixed lag order $d\ge 1$, innovation
-- > variance $\sigma_\xi^2>0$,
-- > and coefficients $\phi=(\phi_1,\dots,\phi_d)\in\R^d$ whose lag
-- > polynomial $\phi(z)=1-\sum_{k=1}^d\phi_k z^k$ has no roots in $\set{z\in\mathbb{C}:\abs{z}\le 1}$,
-- > each unit's noise series follows
-- > e_{t,j}=\sum_{k=1}^d\phi_k e_{t-k,j}+\xi_{t,j},
-- > \qquad \xi_{t,j}\stackrel{\mathrm{iid}}{\sim}N(0,\sigma_\xi^2).
-- > Let $\varrho_*=\max\set{\abs{z}^{-1}:\phi(z)=0}\in[0,1)$ (interpreted as $0$ when $\phi=0$).
-- > \item \emph{No-run-up:} for a given constant $C_\phi>0$,
-- > setting $W=\min\set*{n,\ceil*{C_\phi(1-\varrho_*)^{-1}\log n}}$, there is a constant
-- > $C_{\mathrm{nr}}<\infty$ such that, for all sufficiently large $n$, every unit vector $u\in\operatorname{col}[A,b]$ satisfies
-- > \sum_{i=n-W+1}^n u_i^2 \le C_{\mathrm{nr}}\frac{W}{n}.
-- > \item \emph{Effective-sample rate:} $\peff\log(2p)\log n\ll n$.
-- > \item \emph{Ridge:} $\sqrt{\peff\log(2p)/n}\ll\eta^2-1$.
-- > \end{assumption}
/-- **Assumption 1** (`assu:simple-sc`), including the ridge rate in item 5.
Lean states no-run-up for every
`n` where the paper says "for all sufficiently large `n`"; for `C_φ > 0` the two agree, since
enlarging `C_nr` covers the finitely many small `n`. -/
def AssumptionSimpleSC {d : ℕ} [NeZero d] (φ : Fin d → ℝ) («σ_ξ²» : ℝ) (ne : ℕ) (Cφ : ℝ)
    (S : SCSeq) : Prop :=
  let p := S.p; let pₑ := S.pₑ; let p_eff := S.p_eff
  let «ϱ_*» := recipRootMax φ
  let W (n : ℕ) := min n ⌈Cφ * (1 - «ϱ_*»)⁻¹ * Real.log n⌉₊
  1 ≤ ne ∧
  (∃ «Ā» : (n : ℕ) → Matrix (Fin (n + ne)) (Fin (p n + pₑ n)) ℝ,
    S.HasFullSignal ne «Ā» ∧
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ n,
      c ≤ factorStrengthSq («Ā» n) ∧ relPostSizeSq («Ā» n) ≤ C) ∧
  0 < «σ_ξ²» ∧ CausalAR φ ∧ S.HasARCovariances φ «σ_ξ²» ne ∧
  (∃ Cnr : ℝ, ∀ n, ∀ u ∈ S.colAb n, ‖u‖ = 1 →
    ∑ i : Fin n with n < i.val + 1 + W n, u i ^ 2 ≤ Cnr * W n / n) ∧
  ((fun n ↦ p_eff n * Real.log (2 * p n) * Real.log n) ≪ (fun n ↦ (n : ℝ))) ∧
  Tendsto (fun n ↦ Real.sqrt (p_eff n * Real.log (2 * p n) / n) / (S.η n ^ 2 - 1)) atTop (𝓝 0)

-- ---- \ref{assu:general-sc} ----
-- > \begin{assumption}[General setting: typicality and general noise]
-- > \label{assu:general-sc}
-- > There are integers $R=R_n\ge 0$ such that, with $\bar\kappa_R$ as in \eqref{eq:dof-scale} and $\neff$ as in \eqref{eq:neff}:
-- > \begin{enumerate}
-- > \item \emph{Signal.}
-- > \begin{enumerate}
-- > \item \emph{Approximately low rank:} $\sigma_{R+1}(A)\ll1/\bar\kappa_R$.
-- > \item \emph{Krylov-space typicality:} there is a constant $C<\infty$ such that, for all sufficiently
-- > large $n$, whenever $\psi_{col}\ne 0$, with $m=\ceil{\log n}+1$, every vector
-- > $v\in\operatorname{span}(\Sigmacol h,\Sigmacol^2 h,\dots,\Sigmacol^m h)$ satisfies
-- > \begin{equation}
-- > \label{eq:krylov-typicality}
-- > \norm{P_{A_R,b}v}\le C\sqrt{\frac{\log n}{n}}\,\norm{v}.
-- > \end{equation}
-- > \end{enumerate}
-- > \item \emph{Shape.}
-- > \begin{enumerate}
-- > \item \emph{Degrees of freedom:} $\bar\kappa_R\sqrt{\log n}\lesssim1$.
-- > \item \emph{Effective pre-treatment periods:} $\neff\gg n\bar\kappa_R^{3/2}+\sqrt n\,\bar\kappa_R\,\sigma_{R+1}(A)$.
-- > \end{enumerate}
-- > \item \emph{Ridge.} Along the $n$ with $\psi_{col}\ne0$, $\bar\kappa_R\ll\eta^2-1$.
-- > \end{enumerate}
-- > \end{assumption}
/-- **Assumption 2** (`assu:general-sc`). The same rank must satisfy
the signal, shape and ridge conditions. -/
def AssumptionGeneralSC (S : SCSeq) : Prop :=
  ∃ R K, GeneralConditions S R K ∧ EffectivePeriods S R

end Decoupling

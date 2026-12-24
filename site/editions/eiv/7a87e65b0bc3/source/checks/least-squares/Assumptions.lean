import Decoupling.Statements

/-!
# Assumptions: Setting 1, Assumption `simple-sc`, Assumption `general-sc`

This is the assumptions page of the decoupling reader. Quotes are from `least-squares.tex` at
`98c972e`. Each printed condition is a field, placed directly under the printed phrase it
encodes. A field that is not a literal transcription carries an `ENCODING:` note. The
theorems in `MainStatements.lean` take these bundles by name.

The sequence of problems `S : SCSeq` carries the objects these conditions talk about:
`A, b, a_e, b_e, Σ, Cov(ε_{·j}, ε_{ej}), σ_e², p, p_e, η` (`S.D n`), the Gaussian noise
law (`SCSeq.noise_law`), the oracle `θ̃` (`SCSeq.θt_oracle`) and the fitted weights `θ̂`
(`SCSeq.θh_sc`). Asymptotic statements are along `n → ∞`. For a sequence, `x ≲ y` means
`∃ C, eventually x ≤ C y`, and `x ≪ y` means `x / y → 0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

namespace Decoupling

-- ---- \ref{setting:sc} ----
-- > \begin{setting}[Base panel setting]
/-- **Setting 1** (`setting:sc`), the base panel setting. -/
structure SettingSC (S : SCSeq) : Prop where
  -- > Consider the panel model \eqref{eq:sc-synthdid-model} and Gaussian noise structure of Section~\ref{sec:sc-setting}
  -- ENCODING: the model and the Gaussian noise law are the structure of `S` itself
  -- (`SCSeq.noise_law` and `noiseLaw`). The joint unit covariance of `(ε_{·j}, ε_{ej})`
  -- must be positive semidefinite, `σ_ψ² ≤ σ_e²`, for that law to exist; `psd` states it.
  psd : ∀ n, (S.D n).σψsq ≤ (S.D n).σe2
  -- > with $n,n_e\ge 1$,
  -- ENCODING: `n` ranges over `ℕ`; the conclusions are asymptotic, and the weak limit is
  -- stated along `n ≥ 1`. `n_e` is not part of the common data; Assumption `simple-sc`
  -- fixes it (`ne_pos` there). Theorem 1′ and Theorem 2 use `n_e` only through
  -- `Cov(ε_{·j}, ε_{ej})`, `σ_e²`, `a_e` and `b_e`.
  -- > $p\ge 2$,
  p_ge : ∀ n, 2 ≤ S.p n
  -- > and $p_e\ge 1$
  pe_pos : ∀ n, 1 ≤ (S.D n).pe
  -- > using the simplex estimator $\htheta$ and oracle $\stheta$ of \eqref{eq:sc-weights}
  -- ENCODING: `SCSeq.θh_sc` and `SCSeq.θt_oracle`.
  -- > with fixed regularization $\eta>1$ ($L=n(\eta^2-1)\sigmatwo^2$).
  eta : ∃ η > (1 : ℝ), ∀ n, (S.D n).η = η
  -- > Write $\lambda_{\min}(\Sigmacol)$ and $\sigmainf^2=\norm{\Sigmacol}$ for the smallest and largest eigenvalues of $\Sigmacol$.
  -- ENCODING: `Σ` is a covariance matrix, so it is symmetric.
  sig_symm : ∀ n, ((S.D n).Sig).IsSymm
  -- > As $n\to\infty$, $\lambda_{\min}(\Sigmacol)$, $\sigmainf^2$, and $\sigma_e^2$ are bounded above and away from zero,
  -- ENCODING: `c‖x‖² ≤ x'Σx ≤ C‖x‖²` for every `x`, with one pair `0 < c ≤ C` for all `n`, says
  -- `c ≤ λ_min(Σ) ≤ σ_∞² ≤ C`.
  spec : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ n,
    (∀ x : V n, c * ‖x‖ ^ 2 ≤ ⟪x, op (S.D n).Sig x⟫ ∧ ⟪x, op (S.D n).Sig x⟫ ≤ C * ‖x‖ ^ 2) ∧
    c ≤ (S.D n).σe2 ∧ (S.D n).σe2 ≤ C
  -- > and the oracle's pre-treatment root-mean-squared fit error satisfies $n^{-1/2}\norm{A\stheta-b}\ll\sigma_\tau$, where $\sigma_\tau=\sigma_e\peff^{-1/2}$.
  fit : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * ‖(S.D n).A (S.θt n) - (S.D n).b‖ / S.στ n)
    atTop (𝓝 0)

/-- Setting 1 is the regime `SCSeq.CommonRegime` used by the proofs (field for field). -/
theorem SettingSC.commonRegime {S : SCSeq} (h : SettingSC S) : S.CommonRegime :=
  ⟨h.eta, h.p_ge, h.pe_pos, h.sig_symm, h.spec, h.psd, h.fit⟩

-- ---- \ref{assu:simple-sc} ----
-- > \begin{assumption}[Simple setting: strong factors and stationary $\mathrm{AR}(d)$ noise]
/-- **Assumption `simple-sc`** (strong factors and stationary AR(d) noise), for lag order `d`,
coefficients `φ`, innovation variance `σ_ξ²`, horizon `n_e` and window constant `C_φ`.
ENCODING: the printed "for a sufficiently large constant `C_φ > 0` depending only on
`(d, φ)`" is a quantifier. Theorem 1 states it as `∃ C_φ₀, ∀ C_φ ≥ C_φ₀` over `(d, φ)` only;
the bundle takes the chosen `C_φ` as a parameter. -/
structure AssumptionSimpleSC {d : ℕ} [NeZero d] (φ : Fin d → ℝ) (σξ2 : ℝ) (ne : ℕ) (Cφ : ℝ)
    (S : SCSeq) : Prop where
  -- > Fix a post-treatment horizon $n_e\ge 1$.
  ne_pos : 1 ≤ ne
  -- > \item \emph{Strong factors:} $\bar A\ne 0$, $\kappa_{\mathrm{sf}}$ is bounded away from zero, and
  -- > $\rho$ is bounded, with $\kappa_{\mathrm{sf}},\rho$ as in \eqref{eq:strong-factor-parameters}.
  -- ENCODING: `Ā_n` is the full `(n + n_e) × (p + p_e)` expected-outcome matrix; `FullSignal`
  -- says its blocks are `A, b, a_e, b_e` (treated columns averaged). `factorStrengthSq = κ_sf²`
  -- and `relPostSizeSq = ρ²` are the formulas of `eq:strong-factor-parameters`.
  strongFactors : ∃ Abar : (n : ℕ) → Matrix (Fin (n + ne)) (Fin (S.p n + (S.D n).pe)) ℝ,
    (∀ n, FullSignal ne (S.D n) (Abar n) ∧ Abar n ≠ 0) ∧
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ n, c ≤ factorStrengthSq (Abar n) ∧ relPostSizeSq (Abar n) ≤ C
  -- > \item \emph{Stationary causal $\mathrm{AR}(d)$ noise:} for fixed lag order $d\ge 1$, innovation
  -- ENCODING: `d ≥ 1` is the instance `[NeZero d]`.
  -- > variance $\sigma_\xi^2>0$,
  σξ_pos : 0 < σξ2
  -- > and coefficients $\phi=(\phi_1,\dots,\phi_d)\in\R^d$ whose lag
  -- > polynomial $\phi(z)=1-\sum_{k=1}^d\phi_k z^k$ has no roots in $\set{z\in\mathbb{C}:\abs{z}\le 1}$,
  causal : CausalAR φ
  -- > each unit's noise series follows
  -- > e_{t,j}=\sum_{k=1}^d\phi_k e_{t-k,j}+\xi_{t,j},
  -- > \qquad \xi_{t,j}\stackrel{\mathrm{iid}}{\sim}N(0,\sigma_\xi^2).
  -- ENCODING: the noise is Gaussian by Setting 1, so its law is fixed by its covariances.
  -- `ARCovariances` sets `Σ`, `Cov(ε_{·j}, ε_{ej})` and `σ_e²` to those of the stationary
  -- solution, with autocovariance `γ(h) = σ_ξ² ∑_k ψ_k ψ_{k+h}` (MA(∞) coefficients `ψ_k`).
  ar : ∀ n, ARCovariances φ σξ2 ne (S.D n)
  -- > Let $\varrho_*=\max\set{\abs{z}^{-1}:\phi(z)=0}\in[0,1)$ (interpreted as $0$ when $\phi=0$).
  -- ENCODING: `recipRootMax φ` (an `sSup`, which is `0` for the empty root set).
  -- > \item \emph{No-run-up:} for a given constant $C_\phi>0$,
  -- > setting $W=\min\set*{n,\ceil*{C_\phi(1-\varrho_*)^{-1}\log n}}$, there is a constant
  -- > $C_{\mathrm{nr}}<\infty$ such that, for all sufficiently large $n$, every unit vector $u\in\operatorname{col}[A,b]$ satisfies
  -- > \sum_{i=n-W+1}^n u_i^2 \le C_{\mathrm{nr}}\frac{W}{n}.
  -- ENCODING: coordinates are `Fin n` (0-based), so period `i + 1 ≥ n - W + 1` is
  -- `n < i + 1 + W`. For finite initial `n`, absorbing into `Cnr` makes `∀ n` equivalent
  -- to `∀ᶠ n` (since `∑_{i>n-W} u_i² ≤ 1` and `W/n ≥ 1/n > 0` for `n ≥ 1`).
  noRunUp : ∃ Cnr : ℝ, ∀ n, ∀ u ∈ (S.D n).colAb, ‖u‖ = 1 →
    let W := min n ⌈Cφ * (1 - recipRootMax φ)⁻¹ * Real.log n⌉₊
    ∑ i : Fin n with n < i.val + 1 + W, u i ^ 2 ≤ Cnr * W / n
  -- > \item \emph{Effective-sample rate:} $\peff\log(2p)\log n\ll n$.
  rate : S.RateCondition

-- ---- \ref{sec:sc-general} (notation for Assumption general-sc) ----
-- > Fixing a singular value decomposition of $A$, write $A_R$ for its truncation to the $R$ largest singular values (which has $\rank(A_R)\le R$ and $\norm{A-A_R}=\sigma_{R+1}(A)$) and $P_{A_R,b}$ for the orthogonal projection in $\R^n$ onto $\operatorname{col}[A_R,b]$.
-- ENCODING (MORE GENERAL): the proofs use only `dim col(A_R) ≤ R`, `P A = A_R` and
-- `‖A - A_R‖ = σ_{R+1}(A)` for the projection `P` onto `col(A_R)`. The Lean conditions take any
-- subspace `K_n` with `dim K_n ≤ R_n` and `‖(I - P_K)A‖ ≤ σ_{R+1}(A)` (`SCSeq.RankApproxSeq`),
-- with `A_R = P_K A` and `P_{A_R,b}` the projection onto `col[P_K A, b]` (`SCData.colKb`).
-- `col(A_R)` of any fixed SVD is one such `K`. `σ_{R+1}(A)` is Mathlib's
-- `LinearMap.singularValues` at index `R` (`SCSeq.sigTail`).

-- ---- \ref{eq:intro-typicality} ----
-- > D_a^2
-- > =a_e'\p*{I_p+\frac{A'A}{n\eta^2\sigmatwo^2}}^{-1}a_e
-- ENCODING: `SCData.DaSq`.

-- ---- \ref{assu:general-sc} ----
-- > \begin{assumption}[General setting: typicality and general noise]
/-- **Assumption `general-sc`** (typicality and general noise), at integers `R_n` with
rank-`R_n` subspaces `K_n` standing for `col(A_R)`.
ENCODING: "There are integers `R`" is an existential in the hypothesis; Theorem 1′ states it
as `∀ R K` outside. -/
structure AssumptionGeneralSC (S : SCSeq) (R : ℕ → ℕ) (K : (n : ℕ) → Submodule ℝ (V n)) :
    Prop where
  -- > There are integers $R=R_n\ge 0$ such that:
  -- ENCODING (MORE GENERAL): `K_n` is any rank-`R_n` subspace with tail `σ_{R+1}(A)`, as in the
  -- `sec:sc-general` notation above.
  rankApprox : S.RankApproxSeq R K
  -- > \item \emph{Signal typicality and negligible oracle bias:} $D_a\lesssim\sigmatwo$ (with $D_a$ as in \eqref{eq:intro-typicality})
  Da : ∃ C : ℝ, ∀ᶠ n in atTop, Real.sqrt (S.D n).DaSq ≤ C * Real.sqrt (S.D n).σ2sq
  -- > and $\abs{b_e-a_e'\stheta}\ll\sigma_\tau$.
  bias : Tendsto (fun n ↦ |(S.D n).be - ⟪(S.D n).ae, S.θt n⟫| / S.στ n) atTop (𝓝 0)
  -- > \item \emph{Approximately low rank:}
  -- > R\lesssim\frac{n}{\peff\sqrt{\log n}},
  lowRank : ∃ C : ℝ, ∀ᶠ n in atTop, (R n : ℝ) ≤ C * (n / (S.peff n * Real.sqrt (Real.log n)))
  -- > \sigma_{R+1}(A)\ll\sqrt{\frac{n}{\peff\log(2p)}},
  tail : Tendsto (fun n ↦ S.sigTail R n / Real.sqrt (n / (S.peff n * Real.log (2 * S.p n))))
    atTop (𝓝 0)
  -- > R\,\sigma_{R+1}(A)\ll\frac{n}{\peff}.
  rankTail : Tendsto (fun n ↦ R n * S.sigTail R n / (n / S.peff n)) atTop (𝓝 0)
  -- > \item \emph{Krylov-space typicality:} there is a constant $C<\infty$ such that, for all sufficiently
  -- > large $n$, whenever $\psi_{col}\ne 0$, with $m=\ceil{\log n}+1$, every vector
  -- > $v\in\operatorname{span}(\Sigmacol h,\Sigmacol^2 h,\dots,\Sigmacol^m h)$ satisfies
  -- > \norm{P_{A_R,b}v}\le C\sqrt{\frac{\log n}{n}}\,\norm{v}.
  -- ENCODING: `ψ_col = SCData.ψ`, `h = SCData.h` (`sec:sc-deviation`), `m = krylovDim n`, and
  -- `krylovShifted Σ h m = span(Σh, …, Σ^m h)`.
  krylov : S.KrylovTypicalSeqK K
  -- > \item \emph{Effective-sample rate:} $\peff\log(2p)\log n\ll n$.
  rate : S.RateCondition

/-- The three approximately-low-rank fields are `SCSeq.ApproxLowRank`. -/
theorem AssumptionGeneralSC.approxLowRank {S : SCSeq} {R : ℕ → ℕ}
    {K : (n : ℕ) → Submodule ℝ (V n)} (h : AssumptionGeneralSC S R K) : S.ApproxLowRank R :=
  ⟨h.lowRank, h.tail, h.rankTail⟩

end Decoupling

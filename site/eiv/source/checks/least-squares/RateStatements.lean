import Rate.GeneralRate
import Rate.Orlicz
import Rate.RawBounds
import Assumptions
import Rate.Algebra
import Rate.Premises

/-!
# Appendices H–J (`theorem:rate-general`, `theorem:rate-simplified`, Appendix J lemmas)
and the step-two error bound (`lem:step2-l2`)

Each reader statement is a proposition-valued `def` linked to its proof in `RateProofs.lean`.
The docstrings distinguish special cases of printed statements from individual proof steps.
All six textbook/journal inputs in `Rate/Premises.lean` are proved from `SomeBounds`
and `Rate/HoeffdingDischarge.lean`, so every result takes zero borrowed premises.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace Topology ReaderProbability Decoupling.ReaderNotation

namespace Rate

/-- Auxiliary tail-integration implication. The reader statement below proves the
display of `lem:step2-l2` without assuming this tail estimate. -/
def stepTwoL2OfRateTail (S : Decoupling.SCSeq) (R : ℕ → ℕ)
    (CB c1 c0 cM : ℝ) : Prop :=
  let A := S.A; let «δ̂» := S.«δ̂»; let Δr := S.Δr; let «σ₂²» := S.«σ₂²»
  let «κ̄» := S.«κ̄» R
  Decoupling.SettingSC S →
  («κ̄» ⟶ 0) → S.WeightsMeasurable →
  0 ≤ CB → 0 ≤ c1 → 0 < c0 → 0 < cM →
  (∀ᶠ n : ℕ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ cM * Real.sqrt n →
    (S.P n).real {ω | CB * S.scaleR R n * v ^ 2 <
      max (‖Δr n ω‖ ^ 2) (max ((n : ℝ) * «σ₂²» n * ‖«δ̂» n ω‖ ^ 2)
        (‖A n («δ̂» n ω)‖ ^ 2))} ≤ c1 * Real.exp (-c0 * v ^ 2)) →
  S.StepTwoL2 R

/-! ### Auxiliary reductions -/

def rateGeneralCore (P : FixedPointParams) (s : ℝ) : Prop :=
  let r₁ := r1Choice P s
  let r₂ := P.η * Real.sqrt P.n * s
  let rX := Real.sqrt 2 * max P.η 1 * Real.sqrt P.n * s
  P.SatisfiesFP s →
  -- Deterministic core
  (∀ (δ_sig δ_A δ_X : ℝ),
    (s < δ_sig → EventAt P s r₁ s (s / δ_sig * δ_A) (s / δ_sig * δ_X)) →
    (δ_sig ≤ s → EventAt P s r₂ δ_sig δ_A δ_X) →
    δ_sig ≤ s ∧ δ_A ≤ r₂ ∧ δ_X ≤ rX) ∧
  -- Probabilistic union bound over `r₁` and `r₂`
  (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (δ_sig δ_A δ_X : Ω → ℝ) (tailProb : ℝ),
    (∀ ω, s < δ_sig ω → ∃ δ_A' δ_X' : ℝ, (EventAt P s r₁ s δ_A' δ_X' → False) → False) →
    μ.real {ω | ¬ (s < δ_sig ω → ∃ δ_A' δ_X' : ℝ, EventAt P s r₁ s δ_A' δ_X')} ≤ tailProb →
    μ.real {ω | ¬ (δ_sig ω ≤ s → EventAt P s r₂ (δ_sig ω) (δ_A ω) (δ_X ω))} ≤ tailProb →
    μ.real {ω | ¬ (δ_sig ω ≤ s ∧ δ_A ω ≤ r₂ ∧ δ_X ω ≤ rX)} ≤ 2 * tailProb)

def satisfiesFPOfSimplifiedCore (P : FixedPointParams) (s : ℝ) : Prop :=
  let «η_R²» := P.ηRsq; let «R₊» := P.Rplus
  0 < s → 0 < «η_R²» →
  256 * P.c0 ^ 2 * P.K ^ 2 * P.φ ^ 2 * «R₊» ≤ «η_R²» * P.n →
  (P.tR ≤ «R₊» * (P.φ * s + P.v * P.peffInvSqrt) / (64 * P.c0 * P.K) ∨
   P.tR ≤ Real.sqrt «R₊» * P.v * P.WSig) →
  s ^ 2 ≥ 4096 * P.c0 ^ 2 * (
    P.K ^ 4 * P.v ^ 2 * P.WSig ^ 2 / («η_R²» ^ 2 * P.n) +
    (P.alpha + P.K ^ 2 * P.v ^ 2 * P.WSig ^ 2 +
      P.K ^ 2 * P.v ^ 2 * P.peffInvSqrt ^ 2 * «R₊») / («η_R²» * P.n)) →
  P.SatisfiesFP s

def lemmDecouplingQuadraticCore (cB : ℝ) : Prop :=
  0 < cB → ∃ C_dec ≥ (1 : ℝ),
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m n : ℕ} (ξ ξ' g g' : Ω → Fin m → V n) (SigHalf : V n →L[ℝ] V n) (K : ℝ)
    (𝓑 : Set (Matrix (Fin m) (Fin m) ℝ)) (p : ℝ),
  let «Σ» := SigHalf ∘L SigHalf
  let offForm ω (B : Matrix (Fin m) (Fin m) ℝ) :=
    |∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, B i j * ⟪ξ ω i, ξ ω j⟫|
  let diagForm ω (B : Matrix (Fin m) (Fin m) ℝ) :=
    |∑ i : Fin m, B i i * (‖ξ ω i‖ ^ 2 - ∫ ω', ‖ξ ω' i‖ ^ 2 ∂P)|
  let fullForm ω (B : Matrix (Fin m) (Fin m) ℝ) :=
    |∑ i : Fin m, ∑ j : Fin m, B i j * (⟪ξ ω i, ξ ω j⟫ - ∫ ω', ⟪ξ ω' i, ξ ω' j⟫ ∂P)|
  let decForm ω (B : Matrix (Fin m) (Fin m) ℝ) :=
    |∑ i : Fin m, ∑ j : Fin m, B i j * ⟪ξ ω i, ξ' ω j⟫|
  let gaussForm ω (B : Matrix (Fin m) (Fin m) ℝ) :=
    |∑ i : Fin m, ∑ j : Fin m, B i j * ⟪g ω i, g' ω j⟫|
  IndepSubGaussianRows P ξ «Σ» K → IndepSubGaussianRows P ξ' «Σ» K →
  IndepFun ξ ξ' P → IdentDistrib ξ ξ' P P → RowNormBernstein P ξ «Σ» K cB →
  IndepGaussianRows P g SigHalf → IndepGaussianRows P g' SigHalf → IndepFun g g' P →
  (∃ M : ℝ, ∀ B ∈ 𝓑, ∀ i j : Fin m, |B i j| ≤ M) →
  (∀ ω, BddAbove (offForm ω '' 𝓑) ∧ BddAbove (diagForm ω '' 𝓑)) →
  𝓑.Nonempty → 1 ≤ p →
  MemLp (fun ω ↦ sSup (offForm ω '' 𝓑)) (ENNReal.ofReal p) P →
  MemLp (fun ω ↦ sSup (diagForm ω '' 𝓑)) (ENNReal.ofReal p) P →
  Measurable (fun ω ↦ sSup (fullForm ω '' 𝓑)) →
  (∀ i j : Fin m, i ≠ j → ∫ ω', ⟪ξ ω' i, ξ ω' j⟫ ∂P = 0) →
    lpNorm P p (fun ω ↦ sSup (fullForm ω '' 𝓑)) ≤
      (4 + C_dec) * max
        (lpNorm P p (fun ω ↦ sSup (decForm ω '' 𝓑)))
        (K ^ 2 * lpNorm P p (fun ω ↦ sSup (gaussForm ω '' 𝓑)))

def corNormOfSumBoundCore
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (𝒜 : Set (V m)) (Q : Ω → V m → ℝ)
    (c K n SigNorm trSig wA rA : ℝ) : Prop :=
  (∀ ω, Q ω 0 = 0) →
  0 ≤ c → 0 ≤ K → 0 ≤ n → 0 ≤ SigNorm → 0 ≤ trSig → 0 ≤ wA → 0 ≤ rA →
  (∀ a ∈ 𝒜, ‖a‖ ≤ rA) →
  (∀ (k : ℕ) (u : ℝ), 1 ≤ u →
    let shell : Set (V m) := {a ∈ 𝒜 | ((2 : ℝ) ^ (k + 1))⁻¹ * rA < ‖a‖ ∧ ‖a‖ ≤ ((2 : ℝ) ^ k)⁻¹ * rA}
    let uk : ℝ := Real.sqrt (u ^ 2 + ((k : ℝ) + 1))
    let radk : ℝ := ((2 : ℝ) ^ k)⁻¹ * rA
    P.real {ω | ∃ a ∈ shell,
      c * K ^ 2 * (Real.sqrt SigNorm * Real.sqrt trSig * wA * radk +
        SigNorm * wA ^ 2 + SigNorm * radk ^ 2 * (Real.sqrt n * uk + uk ^ 2)) < |Q ω a|} ≤
      2 * Real.exp (-(uk ^ 2))) →
  ∀ u : ℝ, 1 ≤ u →
    P.real {ω | ∃ a ∈ 𝒜,
      6 * c * K ^ 2 * (Real.sqrt SigNorm * Real.sqrt trSig * wA * ‖a‖ +
        SigNorm * wA ^ 2 + SigNorm * ‖a‖ * rA * (Real.sqrt n * u + u ^ 2)) < |Q ω a|} ≤
      2 * Real.exp (-u ^ 2)

def lemmWeightedInnerProductBoundCore : Prop :=
  ∃ CD ≥ (1 : ℝ),
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z Ztilde Ztilde_g : Ω → ℝ)
    (C0 Cdec K SigNorm vNorm n wW rW : ℝ),
  let scale (u : ℝ) := SigNorm * vNorm * (Real.sqrt n + u) * (wW + u * rW)
  0 < C0 → 1 ≤ Cdec → 1 ≤ K → 0 < SigNorm → 0 < vNorm → 0 ≤ n → 0 ≤ wW → 0 ≤ rW →
  0 < wW + rW →
  (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |Z ω| ^ p) P) →
  (∀ p : ℝ, 1 ≤ p → lpNorm P p Z ≤ (4 + Cdec) * max (lpNorm P p Ztilde) (K ^ 2 * lpNorm P p Ztilde_g)) →
  (∀ u : ℝ, 1 ≤ u → P.real {ω | C0 * K ^ 2 * scale u < |Ztilde ω|} ≤ 4 * Real.exp (-u ^ 2)) →
  (∀ u : ℝ, 1 ≤ u → P.real {ω | C0 * scale u < |Ztilde_g ω|} ≤ 4 * Real.exp (-u ^ 2)) →
  ∀ u : ℝ, 1 ≤ u →
    P.real {ω | Real.exp 1 * ((4 + Cdec) * CD * C0 * K ^ 2 * scale u) < |Z ω|} ≤
      Real.exp (-u ^ 2)

-- ---- \ref{theorem:rate-general} ----
-- > \begin{theorem}
-- > \label{theorem:rate-general}
-- > Suppose $v,s \in \mathbb{R}$ with $v \ge 1$ and $R \in \mathbb{N}$, and set $R_+ := \max(R, 1)$. Suppose $s$ satisfies the fixed point condition:
-- > \begin{align*}
-- > s^2 \ge c\bigg[&\frac{K^4v^2\width^2_{\Sigma}(\sTheta_s)}{\eta_R^4 n}
-- >     + \frac{K^2\phi^2 \sigma_{R+1}^2(A)\width^2(\sTheta_s)}{\eta_R^4 n^2}
-- >     + \frac{K^2v^2 \width^2_{\Sigma}(\sTheta_s)}{\eta_R^2 n} \\
-- >     + &\frac{Kv \norm{A\stheta + \stheta_0 - b} \width_{\Sigma}(\sTheta_s)
-- >       + K^2v (n/p_{eff,\Sigma})^{1/2} \width_{\Sigma}(\sTheta_s)
-- >       + Kv\, p_{eff,\Sigma}^{-1/2} \sigma_{R+1}(A)\width(\sTheta_s)
-- >       + K^2v^2 R_+/p_{eff,\Sigma}}{\eta_R^2 n}\bigg], \\
-- > \eta_R^2 &= \max(0,\ \eta^2 - cK^2\phi^2 R_+/n).
-- > \end{align*}
-- > Then in the general setting of Appendix~\ref{sec:refined-results}, with either the rows of $[\varepsilon, \nu]$ independent and identically distributed
-- > or the columns of $[\varepsilon, \nu]$ independent with those of $\varepsilon$ identically distributed,
-- > $\norm{\Sigmarow^{1/2} (\htheta - \stheta)} \le  s$,
-- > $\norm{A (\htheta-\stheta) + \htheta_0 - \stheta_0} \le \eta n^{1/2}s$, and
-- > $\norm{X (\htheta-\stheta) + \htheta_0 - \stheta_0} \le c \max(\eta, 1) n^{1/2} s$
-- > with probability $1-c\exp\sqb{-c\min\set{v^2 \phi^{-4} \width_{\Sigma}^2(\sTheta_s)/\rad^2(\Sigmarow^{1/2}\sTheta_s),\ v^2 R_+,\ n}}$.
-- > \end{theorem}
-- proved by: rateGeneralProof from RateProofs
/-- Both noise models give the three error bounds and their failure
probabilities. `Raw.RowRate` centers at the autoregression vector.
`Raw.ColumnRate` uses the squared-norm Bernstein bound. Both allow
upper bounds on the scaled Gaussian width. The row case uses a
nontrivial convex constraint and an injective covariance root or,
more generally, bounded localization with positive image radius.
Use the all-ones direction `J` for a free intercept and zero for no
intercept. `Raw.Refined` uses the seven printed terms and `max R 1`.
An absolute constant absorbs the extra dimension in the proof. -/
def rateGeneral (P : FixedPointParams) (s : ℝ) : Prop :=
  Raw.RowRate P s ∧ Raw.ColumnRate P s false ∧ rateGeneralCore P s

-- ---- \ref{theorem:rate-simplified} ----
-- > \begin{theorem}
-- > \label{theorem:rate-simplified}
-- > Consider the setting described above with essentially gaussian and spherical noise and the columns of $[\varepsilon, \nu]$ independent with those of $\varepsilon$ identically distributed.
-- > \[ \sigmatwo\norm{\hat \theta -\stheta} \le s \ \text{ and  }\
-- >    \norm{A (\hat \theta - \tilde \theta)} \le \eta n^{1/2} s \]
-- > with probability $1-c\exp\set{-cu(v,s)}$ if $s$ satisfies the fixed point condition
-- > s^2 \ge c\bigg[ &\frac{v^2 \sigmainf^2\width^2(\sTheta_s)}{\min(\eta_R^2,\eta_R^4) n} + \frac{v^2 \sigmainf^2 \rank(A)/\peff}{\eta_R^2 n} \\
-- >     +           &\frac{v \sigmainf \norm{A\stheta - b} \width(\sTheta_s) + v \sigmainf^2 (n/\peff)^{1/2} \width(\sTheta_s)}{\eta_R^2 n} \bigg],  \\
-- > \eta_R^2 &= \max(0,\ \eta^2 - c \rank(A)/n).
-- > where $\sTheta_s = \set{\theta - \tilde\theta : \theta \in \Theta,\ \sigmatwo\norm{\theta - \tilde \theta} \le s}$. Here $u(v,s) = \min\set{v^2\sigmainf^2 \width^2(\sTheta_s)/s^2,\ v^2 \rank(A),\ n}$ for $v \ge 1$.
-- > The same holds if we substitute for $\rank(A)$ a bound on \emph{approximate rank}: any integer $R$ for which
-- > \[ R \ge c \min\set*{ \sigma_{R+1}(A)\width(\sTheta_s)/(s + v \sigmainf \peff^{-1/2}),\
-- > \sigma^2_{R+1}(A)/(v^2 \sigmainf^2)}. \]
-- > \end{theorem}
-- proved by: satisfiesFPOfSimplifiedProof from RateProofs
/-- The reduced fixed point and either approximate-rank branch give the
error bounds and their probability for independent columns. The constants
use `K`, the Bernstein exponent and the spectral ratio `φ` explicitly.
At rank zero the printed failure bound is vacuous. For positive rank
and `J = 0` the penalty uses `R`. A nonzero direction adds one to `R`. The earlier algebraic reduction remains a separate implication. -/
def satisfiesFPOfSimplified (P : FixedPointParams) (s : ℝ) : Prop :=
  Raw.ColumnRate P s true ∧ (Raw.Reduced P s → P.SatisfiesFP s) ∧
    satisfiesFPOfSimplifiedCore P s

-- ---- \ref{lem:step2-l2} ----
-- > \begin{lemma}[Covariance-generic $L_2$ error bounds]
-- > \label{lem:step2-l2}
-- > In Setting~\ref{setting:sc}, if integers $R=R_n\ge 0$ satisfy $\bar\kappa_R\to 0$ and $\sigma_{R+1}(A)\lesssim\sqrt{n}$, then
-- > \label{eq:step2-l2-main}
-- > \max\set*{\E\norm{\Delta r}^2,\;\E\sqb{n\eta^2\sigmatwo^2\norm{\delta}^2},\;\E\norm{A\delta}^2}\lesssim\sigmainf^2\set*{\sqrt{\frac{n\log(2p)}{\peff}}+R}=\sigmainf^2\,\frac{n\bar\kappa_R}{\peff},
-- > and consequently $\E\norm{\delta}^2\lesssim\bar\kappa_R\peff^{-1}$, $\E\norm{\htheta}^2\lesssim\peff^{-1}$, and $\E\norm{r}^2\lesssim n\sigmatwo^2\peff^{-1}$.
-- > \end{lemma}
-- proved by: stepTwoL2Proof from RateProofs
/-- **Covariance-generic error bounds** (`lem:step2-l2`, display `eq:step2-l2-main`).
Lean proves the three bounds for all `η_n > 1`. The spectral
bounds in `SettingSC` absorb `σ_∞²` into the constant. The declaration includes all three consequences. -/
def stepTwoL2 (S : Decoupling.SCSeq) (R : ℕ → ℕ) : Prop :=
  let A := S.A; let «δ̂» := S.«δ̂»; let Δr := S.Δr; let «σ₂²» := S.«σ₂²»; let η := S.η
  Decoupling.SettingSC S →
  (S.«κ̄» R ⟶ 0) → (S.σ_tail R ≲ (fun n ↦ Real.sqrt n)) →
  (∃ C : ℝ, ∀ᶠ n in atTop,
    (∫ ω, ‖Δr n ω‖ ^ 2 ∂(S.P n)) ≤ C * S.scaleR R n ∧
    (∫ ω, (n : ℝ) * η n ^ 2 * «σ₂²» n * ‖«δ̂» n ω‖ ^ 2 ∂(S.P n)) ≤ C * S.scaleR R n ∧
    (∫ ω, ‖A n («δ̂» n ω)‖ ^ 2 ∂(S.P n)) ≤ C * S.scaleR R n) ∧
  ∃ Bδ Bθ Br : ℝ, ∀ᶠ n in atTop,
    (∫ ω, ‖«δ̂» n ω‖ ^ 2 ∂(S.P n)) ≤ Bδ * S.«κ̄» R n * (S.p_eff n)⁻¹ ∧
    (∫ ω, ‖S.«θ̂» n ω‖ ^ 2 ∂(S.P n)) ≤ Bθ * (S.p_eff n)⁻¹ ∧
    (∫ ω, ‖Decoupling.resid (S.D n) (S.noise n ω) (S.«θ̂» n ω)‖ ^ 2 ∂(S.P n)) ≤
      Br * n * «σ₂²» n * (S.p_eff n)⁻¹

-- ---- \ref{lemm:decoupling-quadratic} ----
-- > \begin{lemma}
-- > \label{lemm:decoupling-quadratic}
-- > Let $\xi_1 \ldots \xi_n$ be a sequence of independent mean-zero random vectors with
-- > covariance matrices $\Sigma_1 \ldots \Sigma_n$ and norms satisfying a Bernstein-type concentration inequality
-- > \[ P\p{\abs{\norm{\xi_i}^2 - \E \norm{\xi_i}^2 } \ge u} \le c\exp\p{-c \min\p{\frac{u^2}{K^4 \norm{\Sigma_i}_F^2},\  \frac{u}{K^2\norm{\Sigma_i}}}}. \]
-- > Let $g_1 \ldots g_n$ be a sequence of independent mean-zero gaussian vectors with the covariance matrices $\Sigma_1 \ldots \Sigma_n$,
-- > and let $\tilde \xi_1 \ldots \tilde \xi_n$ and $\tilde g_1 \ldots \tilde g_n$ be independent copies.
-- > Then for any set $\mathcal{B}$ of $n \times n$ matrices
-- > and any Orlicz norm $\norm{Z}_{F} := \inf\set{ s > 0 : \E[F(\abs{Z}/s)] \le 1}$,
-- > \[ \norm*{\sup_{B \in \mathcal{B}}\abs{ \sum_{i,j} B_{ij} \inner{\xi_i, \xi_j} - \E \sum_{i,j} B_{ij} \inner{\xi_i, \xi_j}}}_{F} \le
-- >     c \max\p{\norm*{\sup_{B \in \mathcal{B}} \abs{\sum_{i,j} B_{ij} \inner{\xi_i, \tilde \xi_j}}}_{F},\
-- >              K^2 \norm*{\sup_{B \in \mathcal{B}} \abs{\sum_{i,j} B_{ij} \inner{g_i, \tilde g_j}}}_{F}}. \]
-- > \end{lemma}
-- proved by: lemmDecouplingQuadraticProof from RateProofs
/-- Quadratic decoupling with a separate covariance root for each row,
assuming finite second moments and the Bernstein bound on squared norms.
The first comparison allows an arbitrary matrix class and infinite norms.
Use a constant family for one continuous finite Young function, or an
increasing sequence for a limit. The next comparison specializes to bounded
classes and finite right-hand gauges. The earlier `L_p` comparison remains
a separate conclusion. -/
def lemmDecouplingQuadratic (cB : ℝ) : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m n : ℕ} (X Y G G' : Ω → Fin m → V n) (H : Orlicz.Roots m n)
    (K : ℝ) (T : Set (Orlicz.Mat m)) (J : ℕ → ℝ → ℝ),
    Orlicz.Independent P X H K → Orlicz.Independent P Y H K →
    IndepFun X Y P → IdentDistrib X Y P P → Orlicz.Bernstein P X H K cB →
    Orlicz.Gaussian P G H → Orlicz.Gaussian P G' H → IndepFun G G' P →
    Orlicz.Family J →
    Orlicz.allGauge P J T (Orlicz.form P X) ≤ ENNReal.ofReal (4 * Orlicz.multiplier cB) *
      max (Orlicz.allGauge P J T (Orlicz.pair X Y))
        (ENNReal.ofReal (K^2) * Orlicz.allGauge P J T (Orlicz.pair G G'))) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m n : ℕ} (X Y G G' : Ω → Fin m → V n) (H : Orlicz.Roots m n)
    (K : ℝ) (T : Set (Orlicz.Mat m)) (F : ℝ → ℝ),
    Orlicz.Independent P X H K → Orlicz.Independent P Y H K →
    IndepFun X Y P → IdentDistrib X Y P P → Orlicz.Bernstein P X H K cB →
    Orlicz.Gaussian P G H → Orlicz.Gaussian P G' H → IndepFun G G' P →
    Orlicz.Bounded T → Orlicz.Young F →
    let U := Orlicz.pairedSup T X Y
    let Z := Orlicz.pairedSup T G G'
    (Orlicz.scales P F U).Nonempty → (Orlicz.scales P F Z).Nonempty →
    (Orlicz.scales P F (Orlicz.centeredSup P T X)).Nonempty ∧
      Orlicz.gauge P F (Orlicz.centeredSup P T X) ≤ 4 * Orlicz.multiplier cB *
        max (Orlicz.gauge P F U) (K^2 * Orlicz.gauge P F Z)) ∧
  lemmDecouplingQuadraticCore cB

-- ---- \ref{cor:norm-of-sum-bound} ----
-- > \begin{corollary}
-- > \label{cor:norm-of-sum-bound}
-- > In the setting of Lemma~\ref{lemm:norm-of-sum-bound}, with probability $1-2\exp(-u^2)$ for $u \ge 1$,
-- > all $a \in \calA$ satisfy
-- > \begin{align*}
-- > &\abs*{\norm*{a'\xi}^2 - \E \norm*{a' \xi}^2 } \\
-- > &\le cK^2\sqb{ \norm{\Sigma}^{1/2} \trace^{1/2}(\Sigma) \width(\calA) \norm{a} + \norm{\Sigma} \width^2(\calA) + \norm{\Sigma}\norm{a}\rad(\calA)(n^{1/2}u + u^2) }.
-- > \end{align*}
-- > \end{corollary}
-- proved by: corNormOfSumBoundProof from RateProofs
/-- Refined squared-norm bound on every nonempty bounded set of
weights. The independent rows have a common covariance. Each shell
estimate is derived using the row assumptions. -/
def corNormOfSumBound : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n m : ℕ} (X : Ω → Fin m → V n) (H : V n →L[ℝ] V n) (K cB : ℝ) (T : Set (V m)),
    IndepSubGaussianRows P X (H ∘L H) K →
    ∀ hb : RowNormBernstein P X (H ∘L H) K cB, H.adjoint = H →
    Bornology.IsBounded T → T.Nonempty → ∀ (u : ℝ), 1 ≤ u →
    let «Σ» := H ∘L H
    P.real {ω | ∃ a ∈ T,
      6 * (4 * Raw.factor cB hb.1) * K ^ 2 *
        (Real.sqrt ‖«Σ»‖ * Real.sqrt (opTrace «Σ») * gaussWidth T * ‖a‖ + ‖«Σ»‖ * gaussWidth T ^ 2 +
          ‖«Σ»‖ * ‖a‖ * setRad T * (Real.sqrt n * u + u ^ 2)) <
        |‖rowLinComb (X ω) a‖ ^ 2 - ∫ z, ‖rowLinComb (X z) a‖ ^ 2 ∂P|} ≤
        2 * Real.exp (-u ^ 2)

-- ---- \ref{lemm:weighted-inner-product-bound} ----
-- > \begin{lemma}
-- > \label{lemm:weighted-inner-product-bound}
-- > Let $v \in \R^m$ be a fixed vector and $W$ be a subset of $\R^m$. With probability $1-2\exp(-u^2)$ for $u \ge 1$,
-- > \[ \sup_{w \in W} \abs{v'(\xi\xi' - \E \xi \xi')w} \le cK^2\norm{\Sigma} \norm{v} (\sqrt{n}+u)(\width(W) + u\rad(W)). \]
-- > \end{lemma}
-- proved by: lemmWeightedInnerProductBoundProof from RateProofs
/-- Weighted bilinear bound for every nonempty bounded set of weights.
Polarization on one enlarged set gives failure probability at most
`exp(-u²)` under the row assumptions. -/
def lemmWeightedInnerProductBound : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n m : ℕ} (X : Ω → Fin m → V n) (H : V n →L[ℝ] V n) (K cB : ℝ) (T : Set (V m)),
    IndepSubGaussianRows P X (H ∘L H) K →
    ∀ hb : RowNormBernstein P X (H ∘L H) K cB, H.adjoint = H →
    Bornology.IsBounded T → T.Nonempty → ∀ (v : V m) (u : ℝ), 1 ≤ u →
    let «Σ» := H ∘L H
    P.real {ω | ∃ w ∈ T,
      30 * Raw.factor cB hb.1 * K ^ 2 * ‖«Σ»‖ * ‖v‖ * (Real.sqrt n + u) *
        (gaussWidth T + u * setRad T) <
      |⟪rowLinComb (X ω) v, rowLinComb (X ω) w⟫ - ∫ z, ⟪rowLinComb (X z) v, rowLinComb (X z) w⟫ ∂P|} ≤ Real.exp (-u ^ 2)

end Rate

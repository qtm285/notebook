import Rate.Algebra
import Rate.TailIntegral
import Rate.Premises
import Rate.Lemmas
import Rate.ProbBounds
import Rate.EndToEnd

/-!
# Appendices H–J (`theorem:rate-general`, `theorem:rate-simplified`, Appendix J lemmas) and Appendix F tail-integration bridge (`lem:step2-l2`)

Labels and `-- >` quotes are verbatim from `least-squares.tex`:

* **Theorem `\ref{theorem:rate-general}`**:
  * Deterministic core (`rateGeneralDeterministic` in `Rate/Algebra.lean`, **0 borrowed premises**):
    proves all three bounds (`‖Σ_row^{1/2} δ‖ ≤ s`, `‖A δ + δ₀‖ ≤ η √n s`, and
    `‖X δ + δ₀‖ ≤ √2 max(η, 1) √n s`) on `EventAt` at `r₁` and `r₂ = η √n s` with `R_+ = max(R, 1)`,
    no side condition on `R`, and no spurious `1/2` power on `K² v² R_+ / p_eff`.
  * Probabilistic assembly (`theoremRateGeneral` in `Rate/ProbBounds.lean`): union bound over
    `r₁` and `r₂` invoking `rateGeneralDeterministic`.
* **Theorem `\ref{theorem:rate-simplified}`**: `satisfiesFPOfSimplified` (**0 borrowed premises**),
  absorbing both `σ_{R+1}(A) ω(Θ̃_s)` terms under either branch of the approximate-rank condition.
* **Appendix F (`lem:step2-l2`) tail-integration bridge**: `expectationLeOfSubgaussianTail` and
  `stepTwoL2OfRateTail` (`Rate/TailIntegral.lean`, **0 borrowed premises**).
* **Appendix I width & intercept geometry**: `widthAThetaSr` and `interceptCenteringDecomp`
  (`Rate/ProbBounds.lean`, **0 borrowed premises**).
* **Appendix J (`sec:lemmas`)**:
  * `markovTailOfLpBound` (Dirksen Lemma A.2, **0 borrowed premises**);
  * `twoStageDirksenBootstrap` (two-stage Gaussian-then-sub-Gaussian bootstrap, **0 borrowed premises**);
  * `lemmDecouplingQuadratic` (`\ref{lemm:decoupling-quadratic}`, **0 borrowed premises**);
  * `lemmNormOfSumBound` (`\ref{lemm:norm-of-sum-bound}`, **0 borrowed premises**);
  * `corNormOfSumBound` (`\ref{cor:norm-of-sum-bound}`, dyadic peeling, **0 borrowed premises**);
  * `lemmWeightedInnerProductBound` (`\ref{lemm:weighted-inner-product-bound}`, **0 borrowed premises**).

Trust boundary: all six cited textbook/journal premises P-R1 through P-R6 in `Rate/Premises.lean`
are proved from `spinoffsShared` (`lean-library`) and `Rate/HoeffdingDischarge.lean`.
Zero borrowed premises, zero `sorry`, zero custom `axiom`s (`RateAxiomAudit.lean`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace Topology

namespace Rate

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
-- > Then in the setting described in Section~\ref{sec:setting}, with either the rows of $[\varepsilon, \nu]$ independent and identically distributed
-- > or the columns of $[\varepsilon, \nu]$ independent with those of $\varepsilon$ identically distributed,
-- > $\norm{\Sigmarow^{1/2} (\htheta - \stheta)} \le  s$,
-- > $\norm{A (\htheta-\stheta) + \htheta_0 - \stheta_0} \le \eta n^{1/2}s$, and
-- > $\norm{X (\htheta-\stheta) + \htheta_0 - \stheta_0} \le c \max(\eta, 1) n^{1/2} s$
-- > with probability $1-c\exp\sqb{-c\min\set{v^2 \phi^{-4} \width_{\Sigma}^2(\sTheta_s)/\rad^2(\Sigmarow^{1/2}\sTheta_s),\ v^2 R_+,\ n}}$.
-- > \end{theorem}
-- Assumes (deterministic core): zero borrowed premises.
/-- **Theorem `\ref{theorem:rate-general}` (deterministic core, 0 borrowed premises)**:
from the fixed-point condition `P.SatisfiesFP s` and `EventAt` at `r₁ = r1Choice P s` and
`r₂ = η √n s`, deduces all three bounds simultaneously (`δ_sig ≤ s`, `δ_A ≤ η √n s`,
`δ_X ≤ √2 max(η, 1) √n s`). -/
theorem rateGeneralDeterministic {P : FixedPointParams} {s δ_sig δ_A δ_X : ℝ}
    (hfp : P.SatisfiesFP s)
    (hboundary : s < δ_sig → EventAt P s (r1Choice P s) s (s / δ_sig * δ_A) (s / δ_sig * δ_X))
    (hev2 : δ_sig ≤ s → EventAt P s (P.η * Real.sqrt P.n * s) δ_sig δ_A δ_X) :
    δ_sig ≤ s ∧
    δ_A ≤ P.η * Real.sqrt P.n * s ∧
    δ_X ≤ Real.sqrt 2 * max P.η 1 * Real.sqrt P.n * s :=
  rate_general_deterministic hfp hboundary hev2

/-- **Theorem `\ref{theorem:rate-general}` (probabilistic assembly)**:
combines the event bounds at `r₁ = r1Choice P s` and `r₂ = η √n s` by union bound to yield
all three conclusions simultaneously with failure probability at most `2 * tailProb`. -/
theorem theoremRateGeneral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : FixedPointParams) (s : ℝ) (hfp : P.SatisfiesFP s)
    (δ_sig δ_A δ_X : Ω → ℝ)
    (hboundary : ∀ ω, s < δ_sig ω →
      ∃ δ_A' δ_X' : ℝ,
        (EventAt P s (r1Choice P s) s δ_A' δ_X' → False) → False)
    (tailProb : ℝ)
    (hev_r1 : μ.real {ω | ¬ (s < δ_sig ω →
        ∃ δ_A' δ_X' : ℝ, EventAt P s (r1Choice P s) s δ_A' δ_X')} ≤ tailProb)
    (hev_r2 : μ.real {ω | ¬ (δ_sig ω ≤ s →
        EventAt P s (P.η * Real.sqrt P.n * s) (δ_sig ω) (δ_A ω) (δ_X ω))} ≤ tailProb) :
    μ.real {ω | ¬ (δ_sig ω ≤ s ∧
      δ_A ω ≤ P.η * Real.sqrt P.n * s ∧
      δ_X ω ≤ Real.sqrt 2 * max P.η 1 * Real.sqrt P.n * s)} ≤ 2 * tailProb :=
  theorem_rate_general μ P s hfp δ_sig δ_A δ_X hboundary tailProb hev_r1 hev_r2

-- ---- \ref{theorem:rate-simplified} ----
-- > \begin{theorem}
-- > \label{theorem:rate-simplified}
-- > \[ \norm{\Sigmarow^{1/2}(\hat \theta -\stheta)} \le s \ \text{ and  }\
-- >    \norm{(\hat \theta_0 - \tilde \theta_0) + A (\hat \theta - \tilde \theta)} \le \eta n^{1/2} s \]
-- > The same holds if we substitute for $\rank(A)$ a bound on \emph{approximate rank}: any integer $R$ for which
-- > \[ R \ge c \min\set*{ \sigma_{R+1}(A)\width(\sTheta_s)/(s + v \sigmainf \peff^{-1/2}),\
-- > 		      \sigma^2_{R+1}(A)/(v^2 \sigmainf^2)}. \]
-- > \end{theorem}
-- Assumes: zero borrowed premises.
/-- **Theorem `\ref{theorem:rate-simplified}` specialization (0 borrowed premises)**:
under either branch of the approximate-rank condition, the `t_R`-free fixed-point condition
implies `P.SatisfiesFP s`. -/
theorem satisfiesFPOfSimplified {P : FixedPointParams} {s : ℝ}
    (hs : 0 < s) (hηR : 0 < P.ηRsq)
    (hRdom : 256 * P.c0 ^ 2 * P.K ^ 2 * P.φ ^ 2 * P.Rplus ≤ P.ηRsq * P.n)
    (happrox : P.tR ≤ P.Rplus * (P.φ * s + P.v * P.peffInvSqrt) / (64 * P.c0 * P.K) ∨
               P.tR ≤ Real.sqrt P.Rplus * P.v * P.WSig)
    (hsimp : s ^ 2 ≥ 4096 * P.c0 ^ 2 * (
      P.K ^ 4 * P.v ^ 2 * P.WSig ^ 2 / (P.ηRsq ^ 2 * P.n) +
      (P.alpha + P.K ^ 2 * P.v ^ 2 * P.WSig ^ 2 +
        P.K ^ 2 * P.v ^ 2 * P.peffInvSqrt ^ 2 * P.Rplus) / (P.ηRsq * P.n))) :
    P.SatisfiesFP s :=
  satisfiesFP_of_simplified hs hηR hRdom happrox hsimp

-- ---- \ref{lem:step2-l2} ----
-- > \label{eq:step2-l2-main}
-- > \max\set*{\E\norm{\Delta r}^2,\;\E\sqb{n\sigmatwo^2\norm{\delta}^2},\;\E\norm{A\delta}^2}\lesssim\sigmainf^2\set*{\sqrt{\frac{n\log(2p)}{\peff}}+R}=\sigmainf^2\,\frac{n\bar\kappa_R}{\peff},
-- > \end{equation}
-- > \end{lemma}
-- Assumes: zero borrowed premises.
/-- **Appendix F (`lem:step2-l2`) via tail integration (0 borrowed premises)**:
integrating the high-probability tail of `theorem:rate-general` over `v ∈ [1, c_M √n]`
(with the polynomial `L²` envelope proved internally from `CommonRegime` via
`fourth_moment_envelope_of_commonRegime`) yields `S.StepTwoL2 R`. -/
theorem stepTwoL2OfRateTail (S : Decoupling.SCSeq) (hreg : S.CommonRegime)
    (R : ℕ → ℕ) (hκ : Tendsto (S.κbarR R) atTop (𝓝 0))
    (hmeas : S.WeightsMeasurable)
    (CB c1 c0 cM : ℝ) (hCB : 0 ≤ CB) (hc1 : 0 ≤ c1) (hc0 : 0 < c0) (hcM : 0 < cM)
    (htail : ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, 1 ≤ v → v ≤ cM * Real.sqrt n →
      (S.P n).real {ω | CB * S.scaleR R n * v ^ 2 <
        max (‖S.Δr n ω‖ ^ 2) (max ((n : ℝ) * (S.D n).σ2sq * ‖S.δ n ω‖ ^ 2)
          (‖(S.D n).A (S.δ n ω)‖ ^ 2))} ≤ c1 * Real.exp (-c0 * v ^ 2)) :
    S.StepTwoL2 R :=
  stepTwoL2_of_rate_tail S hreg R hκ hmeas CB c1 c0 cM hCB hc1 hc0 hcM htail

-- ---- \ref{lemm:decoupling-quadratic} ----
-- > \begin{lemma}
-- > \label{lemm:decoupling-quadratic}
-- > \[ \norm*{\sup_{B \in \mathcal{B}}\abs{ \sum_{i,j} B_{ij} \inner{\xi_i, \xi_j} - \E \sum_{i,j} B_{ij} \inner{\xi_i, \xi_j}}}_{F} \le
-- >     c \max\p{\norm*{\sup_{B \in \mathcal{B}} \abs{\sum_{i,j} B_{ij} \inner{\xi_i, \tilde \xi_j}}}_{F},\
-- >              K^2 \norm*{\sup_{B \in \mathcal{B}} \abs{\sum_{i,j} B_{ij} \inner{g_i, \tilde g_j}}}_{F}}. \]
-- > \end{lemma}
-- Assumes: zero borrowed premises.
/-- **Lemma `\ref{lemm:decoupling-quadratic}`**: quadratic chaos decoupling in `L_p` norm
(0 borrowed premises). -/
theorem lemmDecouplingQuadratic
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m n : ℕ} (ξ ξ' g g' : Ω → Fin m → V n) (SigHalf : V n →L[ℝ] V n) (K cB : ℝ)
    (𝓑 : Set (Matrix (Fin m) (Fin m) ℝ))
    (hξ : IndepSubGaussianRows P ξ (SigHalf ∘L SigHalf) K)
    (hξ' : IndepSubGaussianRows P ξ' (SigHalf ∘L SigHalf) K)
    (hind_ξ : IndepFun ξ ξ' P)
    (hid_ξ : IdentDistrib ξ ξ' P P)
    (hBern : RowNormBernstein P ξ (SigHalf ∘L SigHalf) K cB)
    (hg : IndepGaussianRows P g SigHalf)
    (hg' : IndepGaussianRows P g' SigHalf)
    (hind_g : IndepFun g g' P)
    (h𝓑_bound : ∃ M : ℝ, ∀ B ∈ 𝓑, ∀ i j : Fin m, |B i j| ≤ M)
    (h𝓑_bdd : ∀ ω, BddAbove ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, B i j * ⟪ξ ω i, ξ ω j⟫|) '' 𝓑) ∧
      BddAbove ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i : Fin m, B i i * (‖ξ ω i‖ ^ 2 - ∫ ω', ‖ξ ω' i‖ ^ 2 ∂P)|) '' 𝓑))
    (h𝓑_ne : 𝓑.Nonempty)
    {p : ℝ} (hp : 1 ≤ p)
    (hOff_mem : MemLp (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, B i j * ⟪ξ ω i, ξ ω j⟫|) '' 𝓑))
      (ENNReal.ofReal p) P)
    (hDiag_mem : MemLp (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i : Fin m, B i i * (‖ξ ω i‖ ^ 2 - ∫ ω', ‖ξ ω' i‖ ^ 2 ∂P)|) '' 𝓑))
      (ENNReal.ofReal p) P)
    (hFull_meas : Measurable (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i : Fin m, ∑ j : Fin m, B i j * (⟪ξ ω i, ξ ω j⟫ - ∫ ω', ⟪ξ ω' i, ξ ω' j⟫ ∂P)|) '' 𝓑)))
    (hCross_zero : ∀ i j : Fin m, i ≠ j → ∫ ω', ⟪ξ ω' i, ξ ω' j⟫ ∂P = 0) :
    let C_dec := Classical.choose (quadraticDecouplingDischarge.2 cB hBern.1)
    lpNorm P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
      |∑ i : Fin m, ∑ j : Fin m, B i j * (⟪ξ ω i, ξ ω j⟫ - ∫ ω', ⟪ξ ω' i, ξ ω' j⟫ ∂P)|) '' 𝓑)) ≤
    (4 + C_dec) * max
      (lpNorm P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
        |∑ i : Fin m, ∑ j : Fin m, B i j * ⟪ξ ω i, ξ' ω j⟫|) '' 𝓑)))
      (K ^ 2 * lpNorm P p (fun ω ↦ sSup ((fun B : Matrix (Fin m) (Fin m) ℝ ↦
        |∑ i : Fin m, ∑ j : Fin m, B i j * ⟪g ω i, g' ω j⟫|) '' 𝓑))) :=
  lemm_decoupling_quadratic P ξ ξ' g g' SigHalf K cB 𝓑 hξ hξ' hind_ξ hid_ξ hBern hg hg' hind_g
    h𝓑_bound h𝓑_bdd h𝓑_ne hp hOff_mem hDiag_mem hFull_meas hCross_zero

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
-- Assumes: zero extra premises beyond `lemm:norm-of-sum-bound` on dyadic shells.
/-- **Corollary `\ref{cor:norm-of-sum-bound}`**: dyadic peeling refinement from `rad(𝒜)` to
`‖a‖` (0 extra premises). -/
theorem corNormOfSumBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (𝒜 : Set (V m)) (Q : Ω → V m → ℝ) (hQ0 : ∀ ω, Q ω 0 = 0)
    (c K n SigNorm trSig wA rA : ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hn : 0 ≤ n) (hSig : 0 ≤ SigNorm) (htr : 0 ≤ trSig)
    (hwA : 0 ≤ wA) (hrA : 0 ≤ rA)
    (hRad : ∀ a ∈ 𝒜, ‖a‖ ≤ rA)
    (hshell : ∀ (k : ℕ) (u : ℝ), 1 ≤ u →
      let shell : Set (V m) := {a ∈ 𝒜 | ((2 : ℝ) ^ (k + 1))⁻¹ * rA < ‖a‖ ∧ ‖a‖ ≤ ((2 : ℝ) ^ k)⁻¹ * rA}
      let uk : ℝ := Real.sqrt (u ^ 2 + ((k : ℝ) + 1))
      let radk : ℝ := ((2 : ℝ) ^ k)⁻¹ * rA
      P.real {ω | ∃ a ∈ shell,
        c * K ^ 2 * (Real.sqrt SigNorm * Real.sqrt trSig * wA * radk +
          SigNorm * wA ^ 2 + SigNorm * radk ^ 2 * (Real.sqrt n * uk + uk ^ 2)) < |Q ω a|} ≤
        2 * Real.exp (-(uk ^ 2))) :
    ∀ u : ℝ, 1 ≤ u →
      P.real {ω | ∃ a ∈ 𝒜,
        6 * c * K ^ 2 * (Real.sqrt SigNorm * Real.sqrt trSig * wA * ‖a‖ +
          SigNorm * wA ^ 2 + SigNorm * ‖a‖ * rA * (Real.sqrt n * u + u ^ 2)) < |Q ω a|} ≤
        2 * Real.exp (-u ^ 2) :=
  cor_norm_of_sum_bound P 𝒜 Q hQ0 c K n SigNorm trSig wA rA hc hK hn hSig htr hwA hrA hRad hshell

-- ---- \ref{lemm:weighted-inner-product-bound} ----
-- > \begin{lemma}
-- > \label{lemm:weighted-inner-product-bound}
-- > Let $v \in \R^m$ be a fixed vector and $W$ be a subset of $\R^m$. With probability $1-2\exp(-u^2)$ for $u \ge 1$,
-- > \[ \sup_{w \in W} \abs{v'(\xi\xi' - \E \xi \xi')w} \le cK^2\norm{\Sigma} \norm{v} (\sqrt{n}+u)(\width(W) + u\rad(W)). \]
-- > \end{lemma}
-- Assumes: zero borrowed premises.
/-- **Lemma `\ref{lemm:weighted-inner-product-bound}`**: bilinear quadratic chaos tail bound
(0 borrowed premises). -/
theorem lemmWeightedInnerProductBound
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z Ztilde Ztilde_g : Ω → ℝ)
    (C0 Cdec K SigNorm vNorm n wW rW : ℝ)
    (hC0 : 0 < C0) (hCdec : 1 ≤ Cdec) (hK : 1 ≤ K)
    (hSig : 0 < SigNorm) (hv : 0 < vNorm) (hn : 0 ≤ n) (hwW : 0 ≤ wW) (hrW : 0 ≤ rW)
    (hw_or_r : 0 < wW + rW)
    (hZ_int : ∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |Z ω| ^ p) P)
    (hdec : ∀ p : ℝ, 1 ≤ p → lpNorm P p Z ≤ (4 + Cdec) * max (lpNorm P p Ztilde) (K ^ 2 * lpNorm P p Ztilde_g))
    (hZtilde_tail : ∀ u : ℝ, 1 ≤ u →
      P.real {ω | C0 * K ^ 2 * SigNorm * vNorm * (Real.sqrt n + u) * (wW + u * rW) < |Ztilde ω|} ≤
        4 * Real.exp (-u ^ 2))
    (hZtildeg_tail : ∀ u : ℝ, 1 ≤ u →
      P.real {ω | C0 * SigNorm * vNorm * (Real.sqrt n + u) * (wW + u * rW) < |Ztilde_g ω|} ≤
        4 * Real.exp (-u ^ 2)) :
    let CD := Classical.choose dirksenChainingMomentDischarge
    ∀ u : ℝ, 1 ≤ u →
      P.real {ω |
        Real.exp 1 * ((4 + Cdec) * CD * C0 * K ^ 2 * SigNorm * vNorm * (Real.sqrt n + u) * (wW + u * rW)) <
          |Z ω|} ≤ Real.exp (-u ^ 2) :=
  lemm_weighted_inner_product_bound P Z Ztilde Ztilde_g C0 Cdec K SigNorm vNorm n wW rW
    hC0 hCdec hK hSig hv hn hwW hrW hw_or_r hZ_int hdec hZtilde_tail hZtildeg_tail

end Rate

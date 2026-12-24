import BAIPWPropositions
import BACLTTreatment
import BAATTPropositions
import BAOptimalIntegerMatching
import BAObservedMeasurableRounding
import BAObservedUnboundedMeasurable
import BAObservedMultiplierMeasurable
import BAZeroFeeProposition
import BAZeroFeeRule
import BARoundingExamplesObservedLattice
import BAGeneralVarianceKnowledge
import BAFeasibleDonsker
import BAWeightedAuxiliaryDisplay
import BAWeightedAuxiliaryImbalance
import BASpecialCasesPrint
import BASparseNormalityCLT
import BAPublishedDischarged
import BARelativeWeak
import BARelativeLower
import BARelativeMatching
import BAFixedBudget
import BASelectiveLower
import BABlindFollowup
import BAMatchingBudget
import BARandomSubsample
import BARandomVariance
import BACLTActive

/-! The Balancing Act in Causal Inference. The matching theorems use the direct integer
oracle in this paper. The complete numbered-result index accompanies this file. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped Topology ENNReal NNReal BigOperators ProbabilityTheory
namespace BalancingAct.MainStatements
variable {Ω X A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Measure Ω} [IsProbabilityMeasure P]
namespace Published
open CLT Minimax Discrepancy
/-- Mendelson (2011), Theorem 3.5 (arXiv:1104.1508), with Euclidean distances on the
selected coordinates: the partial coloring bounded by the entropy integral of u(ε)
up to the diameter. The print cites Corollary 3.4 and Lemma 3.2 of the same paper;
Corollary 3.4 and Theorem 3.5 are both derived there from Lemma 3.2. -/
def partialColor (ι A : Type*) [DecidableEq ι] (C : ℝ) : Prop :=
  ∀ (I : Finset ι) (v : A → ι → ℝ), 2 ≤ I.card → (∃ a, ∀ i ∈ I, v a i = 0) →
    ∀ diam : ℝ, IsLUB (range fun ab : A × A => Real.sqrt (distSq I v ab.1 ab.2)) diam →
    ∃ R ⊆ I, I.card ≤ 4*R.card ∧ 4*R.card ≤ 3*I.card ∧ ∃ e : ι → Bool,
      ∀ a, ENNReal.ofReal |∑ i ∈ I \ R, (if e i then (1:ℝ) else -1)*v a i| ≤
        ENNReal.ofReal C * ∫⁻ t in Ioc 0 diam,
          ENNReal.ofReal (mendelsonDensity I.card (packing I v t))

/-- Vershynin (2018), Remark 8.1.5 at t₀ = 0; Hoeffding increments (Prop. 2.6.1), covering ≤ packing (Lemma 4.2.8).
The print cites Mendelson (2011), Remark 3.6, which recalls the same Dudley bound. -/
def chaining (ι A : Type*) [DecidableEq ι] [Fintype ι] (C : ℝ) : Prop :=
  ∀ (I : Finset ι) (v : A → ι → ℝ), (∃ a, ∀ i ∈ I, v a i = 0) →
    ∀ diam : ℝ, IsLUB (range fun ab : A × A => Real.sqrt (distSq I v ab.1 ab.2)) diam →
    ENNReal.ofReal ((∑ e : ι → Bool, (⨆ a, |∑ i ∈ I, (if e i then (1:ℝ) else -1)*v a i|)) /
      Fintype.card (ι → Bool)) ≤ ENNReal.ofReal C * ∫⁻ t in Ioc 0 diam,
        ENNReal.ofReal (Real.sqrt (Real.log (packing I v t)))

/-- Lovász, Spencer and Vesztergombi, in Bansal (2019), Theorem 2.1. -/
def integerRounding (ι : Type*) : Prop :=
  ∀ (s : Finset ι) (F : Set (ι → ℝ)), F.Finite → ∀ H : ℝ,
    HereditaryDiscrepancyLE s F H → ∀ q : ι → ℝ, ∃ z : ι → ℤ,
      (∀ i ∈ s, |(z i:ℝ)-q i| < 1) ∧ ∀ f ∈ F, |∑ i ∈ s, ((z i:ℝ)-q i)*f i| ≤ H

end Published
open MatchingProgram Minimax Discrepancy
variable {M : ATT.Population X} (S : ATT.Sample Ω X P M) (R : ATT.Responses S)
variable (f : A → X → ℝ) (T C : Measure X)

/-- T and C are the two arm measures. Their sum is the covariate law.
The regression belongs to a scalar multiple of the bounded balancing class. -/
structure MatchingModel where
  iid : IIDSample P (observedLaw T C) (tagged S)
  odds : T = oddsLaw C M.odds
  treated_mass : 0 < T.real univ
  pm : PointwiseMeasurableClass f
  dense : denseInflates (T+C) f
  B : ℝ≥0
  bounded : ∀ a x, |f a x| ≤ B
  multiplier : ℝ
  direction : A
  regression : ∀ x, M.m₀ x = multiplier*f direction x
  F : X → ℝ
  N : ℝ → ℕ
  mF : Measurable F
  envelope : ∀ a x, |f a x| ≤ F x
  cover : ∀ (Q : Measure X) [IsProbabilityMeasure Q], Integrable (fun x => (F x)^2) Q →
    ∀ u : ℝ, 0 < u → u ≤ 1 → HasNet (fun a b => ∫ x, (f a x-f b x)^2 ∂Q) (u^2*(∫ x, (F x)^2 ∂Q)) (N u)
  entropy : IntegrableOn (fun u => Real.sqrt (Real.log (N u))) (Ioc (0:ℝ) 1)

/-- One set of universal published inequalities for both programs. -/
def ProcessBounds : Prop :=
  let Q := observedLaw T C
  let Z := tagged S
  ∃ K D : ℝ≥0, DonskerInputs P Q Z (Option A) ∧
    (∀ n, Published.partialColor (Fin n) (Option (Option A)) K) ∧
    (∀ n, Published.chaining (Fin n) (Option (Option A)) D) ∧
    (∀ n, Published.integerRounding (Fin n))

private def program (d : MatchingModel S f T C) : ProgramModel S f :=
  ⟨observedLaw T C,T+C,d.iid,covariate_law T C,d.pm,d.dense,d.B,d.B.property,
   d.bounded,d.multiplier,d.direction,d.regression⟩

private def entropyData (d : MatchingModel S f T C) : EntropyInputs S f (program S f T C d) T C :=
  ⟨rfl,rfl,d.odds,d.treated_mass,d.F,d.N,d.mF,d.envelope,d.cover,d.entropy⟩

private theorem processInputs :
    Nonempty (PublishedInputs (A:=A) S T C) :=
  ⟨⟨PublishedDischarged.partialColorConst, PublishedDischarged.uniformDudleyConst,
    PublishedDischarged.partialColorConst.property, PublishedDischarged.uniformDudleyConst.property,
    PublishedDischarged.donskerInputs P (observedLaw T C) (tagged S) (Option A),
    fun n => PublishedDischarged.mendelson35 (Fin n) (Option (Option A)),
    fun n => PublishedDischarged.dudleyUniform (Fin n) (Option (Option A)),
    fun n => PublishedDischarged.lsvIntegerMatrix (Fin n)⟩⟩

/-- sqrt(N₁) times the matching estimator minus its sample target has the
weighted-residual expansion and the Gaussian limit at the integer variance floor.
On infeasible samples the reported estimate is zero. The fitted variance uses
the same selected weights as the estimate and that rule’s regression fit. -/
def AtFloor (G : ℕ → Set Ω) : Prop :=
  MatchingExpansion S R G ∧
  CLT.NormalLimit P (fun n ω => programError S R G (n+1) ω / Real.sqrt (ATT.benchmark S)) ∧
  TendstoInDistribution (fun n ω => programError S R G (n+1) ω) atTop id (fun _ => P)
    (gaussianReal 0 (ATT.benchmark S).toNNReal) ∧
  ∀ μhat : CLT.Values Ω, (∀ n i, Measurable (μhat n i)) →
    Tendsto (fitFraction S μhat) (CLT.inProbability P) (𝓝 0) →
    Tendsto (fun v : ℕ × Ω => ATT.count (ATT.row S (v.1+1) v.2)*programVhat S R G μhat v.1 v.2)
      (CLT.inProbability P) (𝓝 (ATT.benchmark S)) ∧
    CLT.NormalLimit P (fun n ω => (programEstimate S R G (n+1) ω -
      ATT.sampleTarget (M:=M) (ATT.row S (n+1) ω)) / Real.sqrt (programVhat S R G μhat n ω))

private theorem atFloor_of (G : ℕ → Set Ω) (ex : MatchingExpansion S R G)
    (h : MatchingNormality S R G) : AtFloor S R G :=
  ⟨ex,h.1,h.2.1,MatchingNormality.fitted_inference S R G h⟩

section Objectives
variable {n : ℕ} (y : Fin n → X ⊕ X)

/-- Left tags are treated units, right tags are controls. Both programs put
integer mass equal to the treated count on the controls. -/
def normalizedWeights : Set (Fin n → ℕ) :=
  {z | ∑ i ∈ rowControls y, z i = (rowControls y)ᶜ.card}

def squaredCost (z : Fin n → ℕ) : ℝ :=
  (∑ i ∈ rowControls y, (z i:ℝ)^2) / ((rowControls y)ᶜ.card:ℝ)

def imbalanceAt (z : Fin n → ℕ) (a : A) : ℝ :=
  let c := rowControls y
  let h := fun i => f a (covariate (y i))
  |(∑ i ∈ cᶜ, h i)/(cᶜ.card:ℝ) - (∑ i ∈ c, (z i:ℝ)*h i)/(cᶜ.card:ℝ)|

def withinBudget (b : ℝ) : Set (Fin n → ℕ) :=
  {z | z ∈ normalizedWeights y ∧ ∀ a, imbalanceAt f y z a ≤ b}

def feasible (b : ℕ → ℝ) (n : ℕ) : Set Ω :=
  {ω | (withinBudget f (fun i : Fin n => tagged S i ω) (b n)).Nonempty}

def fitsBudget (b : ℕ → ℝ) : Prop := ∀ n ω,
  let y := fun i : Fin n => tagged S i ω
  let V := withinBudget f y (b n)
  V.Nonempty → selected S n ω ∈ V ∧ IsMinOn (squaredCost y) V (selected S n ω)

def fitsPenalty : Prop := ∀ n ω,
  let y := fun i : Fin n => tagged S i ω
  (rowControls y).Nonempty → selected S n ω ∈ normalizedWeights y ∧
    IsMinOn (fun z => (n:ℝ)*(⨆ a, imbalanceAt f y z a)^2 + squaredCost y z)
      (normalizedWeights y) (selected S n ω)
end Objectives

/-- Every design-measurable optimizer has the stated inference, and one such
rule exists. For a hard budget its weights are set to zero outside feasibility. -/
def OptimalRules (G : ℕ → Set Ω) (fits : ATT.Sample Ω X P M → Prop) : Prop :=
  (fits S → AtFloor S R G) ∧
  ∃ (s : ATT.Sample Ω X P M) (r : ATT.Responses s),
    s.Z = S.Z ∧ s.e = S.e ∧ r.ε = R.ε ∧ fits s ∧
    (∀ n ω, ω ∉ G n → selected s n ω = 0) ∧ AtFloor s r G

/-- AIPW adds the fitted target to the weighted residual mean. IPW uses the
weighted outcome mean. Both use the same fitted-residual variance. -/
def LinearInference (s : CLT.Sample Ω X P) (F : CLT.Fit Ω) (estimate bias : ℕ → Ω → ℝ) : Prop :=
  CLT.negligible s bias → CLT.expansion s F estimate ∧
  ∀ c : ℝ, 0 < c → CLT.validNoise s c → Tendsto (CLT.fitShare s F) (CLT.inProbability P) (𝓝 0) →
    CLT.NormalLimit P (fun n ω => (estimate n ω - CLT.target F n ω)/Real.sqrt (CLT.Vhat s F n ω))

variable (d : MatchingModel S f T C)


/-- Common noise hypotheses for inference on each selected matching rule. -/
structure MatchingNoise : Prop where
  positive : ∃ c : ℝ, 0 < c ∧ ∀ i, ∀ᵐ ω ∂P, c ≤ ATT.obsVar M (S.Z i ω)
  tails : DesignTails S R

/-! Retained Part I and legacy declarations (unlabeled in Part II).
`prop:efficiency-bound` and `proposition:clt` are defined in the active Part I
project at `~/work/balancing-act/main.tex`; `linearFunctional` is the earlier
Part I general CLT (`BACLTManuscript.general_proposition`), superseded in
Part II by `cltGeneralActive` below. Kept in the build with no Part II `\ref`
links. -/

/-- Part I (`prop:efficiency-bound` in `~/work/balancing-act/main.tex`; unlabeled in Part II).
The lower bound is E[v₁(X)/e(X)]. Attainment also requires the model rates,
uniform integrability of the squared weight scale and mean-square regression balance. -/
theorem ipwEfficiency {pop : IPW.Population X} (s : IPW.Sample Ω X P pop) (r : IPW.Responses s)
    (square : ∀ n, MemLp (IPW.error s r n) 2 P) (weak : IPW.WeaklyRegular s) :
    let v := fun (n : ℕ) => (n:ℝ)*variance (IPW.error s r n) P
    ENNReal.ofReal (IPW.targetVariance s) ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop ∧
    (∀ model : Set (X → ℝ), IPW.ModelRates s model →
      UniformIntegrable (fun n ω => (IPW.rows s (n,ω)).gamma^2) 1 P →
      Tendsto (fun (n : ℕ) => (n:ℝ)*(∫ ω, IPW.singletonScore s n ω^2 ∂P)) atTop (𝓝 0) →
      Tendsto v atTop (𝓝 (IPW.targetVariance s))) :=
  ⟨IPW.ipw_efficiency_lower s r square weak,IPW.ipw_efficiency_attained s r square weak⟩

/-- Part I (`proposition:clt` in `~/work/balancing-act/main.tex`; unlabeled in Part II).
The weights γ act on the treated units. Negligible imbalance in the regression
error (AIPW) or in μ₁ (IPW) gives the expansion. A treated noise floor and weighted
consistency of the fitted regression add the limit studentized by V̂.
Convention: `hp`, positive total squared weight with probability tending to
one, is assumed for the whole statement, including the two expansion clauses.
The print assumes it only for the variance-normalized statements. -/
theorem treatmentCLT (s : CLT.ArmStudy Ω X P)
    (hp : ∀ᶠ p in CLT.inProbability P, 0 < CLT.total s.sample p.1 p.2)
    (hm : Tendsto (CLT.largestShare s.sample) (CLT.inProbability P) (𝓝 0))
    (ui : CLT.UniformTails s.sample) :
    let S := s.sample
    let F := s.fit
    ((CLT.negligible S (CLT.augBias S F) → CLT.expansion S F (CLT.aug S F)) ∧
     (CLT.negligible S (CLT.ipwBias S F) → CLT.expansion S F (CLT.ipw S F))) ∧
    ∀ c : ℝ, 0 < c → CLT.validNoise S c → Tendsto (CLT.fitShare S F) (CLT.inProbability P) (𝓝 0) →
      (CLT.negligible S (CLT.augBias S F) → CLT.NormalLimit P (fun n ω =>
        (CLT.aug S F n ω - CLT.target F n ω)/Real.sqrt (s.studyVariance n ω))) ∧
      (CLT.negligible S (CLT.ipwBias S F) → CLT.NormalLimit P (fun n ω =>
        (CLT.ipw S F n ω - CLT.target F n ω)/Real.sqrt (s.studyVariance n ω))) :=
  CLT.treatment_proposition s hp hm ui

/-- Legacy Part I general CLT (`BACLTManuscript.general_proposition`; unlabeled
in Part II, where `proposition:clt-general` points at `cltGeneralActive`).
Balance at the weight scale yields the weighted-noise expansion. A positive
noise floor and weighted regression consistency yield the fitted-residual CLT.
Convention: `hp`, positive total squared weight with probability tending to
one, is assumed for the whole statement, including the two expansion clauses. -/
theorem linearFunctional (s : CLT.Sample Ω X P) (F : CLT.Fit Ω)
    (hp : ∀ᶠ p in CLT.inProbability P, 0 < CLT.total s p.1 p.2)
    (hm : Tendsto (CLT.largestShare s) (CLT.inProbability P) (𝓝 0)) (ui : CLT.UniformTails s) :
    LinearInference s F (CLT.aug s F) (CLT.augBias s F) ∧
    LinearInference s F (CLT.ipw s F) (CLT.ipwBias s F) := by
  have h := CLT.general_proposition s F hp hm ui
  exact ⟨fun hb => ⟨h.1.1 hb,fun c hc hv hf => (h.2 c hc hv hf).1 hb⟩,
         fun hb => ⟨h.1.2 hb,fun c hc hv hf => (h.2 c hc hv hf).2 hb⟩⟩

-- ---- \ref{proposition:clt-general} ----
--> \begin{proposition}[Asymptotic normality for design-based weighting estimators]
--> \label{proposition:clt-general}
--> \label{proposition:appendix-clt-general}
--> Let $\hat\Gamma = \{n^{-1}\sum_{i=1}^n \hgamma(W_i, X_i)^2\}^{1/2}$ be the root-mean-squared weight and write $\mathcal D_n = \{(W_i, X_i) : i \le n\}$. Suppose that the noise $\varepsilon_i = Y_i - m(W_i, X_i)$ is well behaved on active observations in the sense that its conditional variance $\nu(W_i, X_i) := \E[\varepsilon_i^2 \mid W_i, X_i]$ is bounded below by a positive constant $c > 0$ whenever $\hgamma(W_i, X_i) \ne 0$, and that it satisfies the uniform conditional Lindeberg tail condition
--> \[
--> \lim_{M\to\infty}\limsup_{n\to\infty}\Pr\!\left\{\max_{i \le n : \hgamma(W_i, X_i) \ne 0} \E\!\left[\varepsilon_i^2 \mathbf{1}(\varepsilon_i^2 \ge M) \mid \mathcal D_n\right] > \delta\right\} = 0
--> \qquad (\delta > 0).
--> \]
--> Suppose that the generalized imbalance of~\eqref{eq:generalizations} in $\dm = m - \hat \mu$ is negligible, i.e.\ $o_p(n^{-1/2}\hat\Gamma)$, that the weights are infinitesimal in the sense that $\max_{i \le n} \hgamma(W_i, X_i)^2 = o_p(n\hat\Gamma^2)$, and that $\hat \mu$ is consistent in the weighted $L_2$ sense
--> \begin{equation}
--> \label{eq:weighted-l2-consistency}
--> \sum_{i=1}^n \hgamma(W_i, X_i)^2 \{\hat \mu(W_i, X_i) - m(W_i, X_i)\}^2 = o_p(n\hat\Gamma^2).
--> \end{equation}
--> Then, for \(V_n = n^{-2}\sum_{i=1}^n \hgamma(W_i,X_i)^2\nu(W_i,X_i)\),
--> \[
--> \begin{aligned}
--> \frac{\hat\psi^{\aug} - \bar{\psi}}{V_n^{1/2}} &\to N(0,1)
--> \qand
--> \frac{\hat V}{V_n} \to_p 1, \\
--> \text{where}\quad
--> \bar{\psi} &= \frac{1}{n}\sum_{i=1}^n h(W_i, X_i, m),
--> \qquad
--> \hat V = \frac{1}{n^2}\sum_{i=1}^n \hgamma(W_i, X_i)^2 \{Y_i - \hat \mu(W_i, X_i)\}^2.
--> \end{aligned}
--> \]
--> If instead the imbalance in $m$ itself is $o_p(n^{-1/2}\hat\Gamma)$, the same conclusions hold with $\hat\psi^{\ipw}$ in place of $\hat\psi^{\aug}$ (using $\hat\mu$ only inside $\hat V$).
--> \end{proposition}
/-- Under the active-observation noise floor `c > 0` and uniform conditional
Lindeberg condition, infinitesimal weights and weighted-`L₂` consistency of `μ̂`,
negligible imbalance in `m - μ̂` (resp. `m`) yields the `N(0,1)` limit of
`ψ̂^aug` (resp. `ψ̂^ipw`) normalized by `V_n^{1/2}` and `V̂ / V_n →_p 1`.
Convention: `hp` (pr(Σω̂² > 0) → 1) makes explicit the positive scale that the
printed ratios presuppose (avoiding Lean's 0/0 = 0 convention when all weights
vanish); see README for the printed ATT-form applications (a remark about the
print that Lean does not check; the Lean matching and sparse normality results
use their own CLT routes). The exports `active_aug_normal`, `active_ipw_normal`,
and `active_ratio` separate the imbalance and weighted-`L₂` hypotheses. -/
theorem cltGeneralActive (s : CLT.Sample Ω X P) (F : CLT.Fit Ω) {c : ℝ} (hc : 0 < c)
    (hv : CLT.activeNoise s c) (hp : ∀ᶠ p in CLT.inProbability P, 0 < CLT.total s p.1 p.2)
    (hm : Tendsto (CLT.largestShare s) (CLT.inProbability P) (𝓝 0)) (ui : CLT.ActiveLindeberg s)
    (hf : Tendsto (CLT.fitShare s F) (CLT.inProbability P) (𝓝 0)) :
    (CLT.negligible s (CLT.augBias s F) →
      CLT.NormalLimit P (fun n ω => (CLT.aug s F n ω - CLT.target F n ω) / Real.sqrt (CLT.V s n ω)) ∧
      TendstoInMeasure P (fun n ω => CLT.Vhat s F n ω / CLT.V s n ω) atTop (fun _ => 1)) ∧
    (CLT.negligible s (CLT.ipwBias s F) →
      CLT.NormalLimit P (fun n ω => (CLT.ipw s F n ω - CLT.target F n ω) / Real.sqrt (CLT.V s n ω)) ∧
      TendstoInMeasure P (fun n ω => CLT.Vhat s F n ω / CLT.V s n ω) atTop (fun _ => 1)) :=
  CLT.clt_general_active s F hc hv hp hm ui hf

export CLT (active_aug_normal active_ipw_normal active_ratio)

/-! Relative weak regularity (`def:weak-regularity` in `part2.tex`) is formalized
in `BARelativeWeak` in three matching interfaces—`ATT.RelativeWeakBalance`,
`GeneralRounding.RelativeCovariateWeakRegular`, and `GeneralRounding.OddsStudy.relWeak`—all
defined via `GeneralRounding.LittleOP` and `GeneralRounding.rmsWeight`, with
`GeneralRounding.littleOP_of_tendstoInMeasure` showing that absolute weak balance
implies the relative form. -/

-- ---- \ref{prop:matching-cost} ----
--> \begin{proposition}[The variance cost of integer weights]
--> \label{prop:matching-cost}
--> Suppose $0<e(X)<1$ almost surely, $\E\{Wv_1(X)\}<\infty$, $v_0$ is bounded and bounded away from zero, and $\gamma\in L^2(P)$. Every weakly regular matching estimator with nonnegative, normalized integer control weights satisfies
--> \begin{equation}
--> \label{eq:matching-cost}
--> \liminf_n\Var\{N_1^{1/2}(\hat\psi^z-\bar{\psi}_n)\}
--> \ge V_{\mathrm{match}}^{\mathrm s},
--> \end{equation}
--> where
--> \[
--> \begin{aligned}
--> V_{\mathrm{match}}^{\mathrm s}
--> &=
--> V_{\mathrm{eff}}^{\mathrm s}
--> +
--> \frac1p
--> \E[(1-W)\ripw(X)\{1-\ripw(X)\}v_0(X)],\\
--> V_{\mathrm{eff}}^{\mathrm s}
--> &=
--> \frac1p
--> \E[Wv_1(X)+(1-W)\gamma(X)^2v_0(X)],
--> \end{aligned}
--> \]
--> where
--> \[
--> \ripw(x)
--> =
--> \gamma(x)-\floor{\gamma(x)}.
--> \]
--> \end{proposition}
/-- For integer weights with weak balance relative to Γ̂ and v₀ bounded away from
zero, the sample ATT variance includes the nonnegative rounding cost. The
extended liminf allows infinite variances. -/
theorem integerVariance (weak : ATT.RelativeWeakBalance S) {vmin : ℝ} (hv : 0 < vmin)
    (low : ∀ x, vmin ≤ M.v₀ x) :
    ENNReal.ofReal (ATT.benchmark S) ≤ liminf (fun n => evariance (ATT.error S R n) P) atTop :=
  ATT.sample_att_variance_lower_relative S R weak hv low

-- ---- \ref{cor:integer-sbw} proved under uniform covers and weighted envelope moment rather than Donsker assumptions alone ----
-- Lean uses MatchingModel.cover, MatchingModel.entropy and the weighted envelope moment.
--> \begin{theorem}[Integer balancing at the optimal matching variance]
--> \label{cor:integer-sbw}
--> \label{prop:integer-balancing-achievable}
--> Suppose the moment and overlap conditions of Proposition~\ref{prop:matching-cost} hold. Let $\model$ be pointwise measurable, absolutely convex, uniformly bounded and nonparametric (Definition~\ref{def:nonparametric}), with $\norm{m(0,\cdot)}_\model<\infty$. Suppose $\model$ and $\model^{\ipw}$ are Donsker. Suppose the conditional outcome variances are bounded away from zero and, for $\varepsilon_i=Y_i-m(W_i,X_i)$,
--> \begin{equation}
--> \label{eq:noise-ui}
--> \max_{i\le n}\E\{\varepsilon_i^2 1\{\varepsilon_i^2\ge M\}\mid\mathcal D\}\to_p0
--> \qquad(M\to\infty).
--> \end{equation}
--> There is a deterministic sequence $B_n=o(n^{-1/2})$ for which the constraint set in~\eqref{eq:integer-sbw} is nonempty with probability tending to one, and its minimizer satisfies
--> \begin{equation}
--> \label{eq:asymptotic-linearity-rounded}
--> \begin{aligned}
--> \hat\psi^{\hat z^{\mathrm c}}-\bar{\psi}_n
--> &=\frac1{N_1}\sum_i\{W_i-\overset{\neg}{W}_i\hat z_i^{\mathrm c}\}
--> \{Y_i-m(W_i,X_i)\}+o_p(N_1^{-1/2}),\\
--> N_1^{1/2}(\hat\psi^{\hat z^{\mathrm c}}-\bar{\psi}_n)
--> &\rightsquigarrow N(0,V_{\mathrm{match}}^{\mathrm s}).
--> \end{aligned}
--> \end{equation}
--> Define the estimator to be zero if the constraint set is empty. If, additionally, an outcome regression estimator $\hat\mu(W_i,X_i)$ of $m(W_i,X_i)$ satisfies
--> \begin{equation}
--> \label{eq:weighted-l2-body}
--> \sum_i\{W_i+\overset{\neg}{W}_i(\hat z_i^{\mathrm c})^2\}
--> \{\hat\mu(W_i,X_i)-m(W_i,X_i)\}^2
--> =o_p\left(\sum_i\{W_i+\overset{\neg}{W}_i(\hat z_i^{\mathrm c})^2\}\right),
--> \end{equation}
--> then $N_1\hat V\to_p V_{\mathrm{match}}^{\mathrm s}$ and
--> \begin{equation}
--> \label{eq:asymptotic-normality-rounded}
--> \frac{\hat\psi^{\hat z^{\mathrm c}}-\bar{\psi}_n}{\hat V^{1/2}}
--> \rightsquigarrow N(0,1)
--> \qwhere
--> \hat V=\frac1{N_1^2}\sum_i\{W_i+\overset{\neg}{W}_i(\hat z_i^{\mathrm c})^2\}
--> \{Y_i-\hat\mu(W_i,X_i)\}^2.
--> \end{equation}
--> \end{theorem}
/-- Minimize quadratic cost subject to the imbalance budget. The law determines a
tolerance o(1/√n) that is feasible with probability tending to one. -/
theorem constrained [IsFiniteMeasure T] [IsFiniteMeasure C] (noise : MatchingNoise S R) (weighted : Integrable (fun x => (1+M.odds x)*(d.F x)^2) (T+C)) :
    ∃ b : ℕ → ℝ, Tendsto (fun n : ℕ => Real.sqrt n*b n) atTop (𝓝 0) ∧
      (∀ᶠ v : ℕ × Ω in CLT.inProbability P, v.2 ∈ feasible S f b v.1) ∧
      OptimalRules S R (feasible S f b) (fun s => fitsBudget s f b) := by
  obtain ⟨pub⟩ := processInputs (A:=A) S T C
  obtain ⟨b,rate,feas,all,z,based,fit,off,ex,normal⟩ := integer_balancing_main S R f
    (program S f T C d) (entropyData S f T C d) pub weighted ⟨noise.positive,noise.tails⟩
  refine ⟨b,rate,feas,fun h => atFloor_of S R _ (all h).1 (all h).2,
    withWeights S z based,responsesWithWeights S R z based,rfl,rfl,rfl,fit,?_,
    atFloor_of _ _ _ ex normal⟩
  intro n ω outside
  change ω ∉ feasibleEvent S f b n at outside
  rw [selected_withWeights]
  exact off n ω outside

-- ---- \ref{cor:integer-penalized} proved under uniform covers and weighted envelope moment rather than Donsker assumptions alone ----
-- Lean retains the same uniform covers and weighted envelope moment as constrained.
--> \begin{corollary}[Penalized integer balancing]
--> \label{cor:integer-penalized}
--> Under the conditions of Theorem~\ref{cor:integer-sbw}, let
--> \begin{equation}
--> \label{eq:integer-penalized}
--> \hat z^{\mathrm p}\in\argmin_{\substack{z\in\mathbb Z_+^n\\
--> \sum_i\overset{\neg}{W}_iz_i=N_1}}
--> \left\{n\imbalance_{\model}(z)^2
--> +\frac1{N_1}\sum_i\overset{\neg}{W}_iz_i^2\right\}.
--> \end{equation}
--> The expansion, normal limit, and variance-estimation conclusions of Theorem~\ref{cor:integer-sbw} hold with $\hat z^{\mathrm p}$ in place of $\hat z^{\mathrm c}$, with its weighted-$L_2$ condition evaluated at $\hat z^{\mathrm p}$.
--> \end{corollary}
/-- Minimize n times squared maximal imbalance plus cost. The same weighted envelope
moment is required. -/
theorem penalized [IsFiniteMeasure T] [IsFiniteMeasure C] (noise : MatchingNoise S R) (weighted : Integrable (fun x => (1+M.odds x)*(d.F x)^2) (T+C)) :
    OptimalRules S R (fun _ => univ) (fun s => fitsPenalty s f) := by
  obtain ⟨pub⟩ := processInputs (A:=A) S T C
  obtain ⟨all,z,based,fit,ex,normal⟩ := penalized_balancing_main S R f
    (program S f T C d) (entropyData S f T C d) pub weighted ⟨noise.positive,noise.tails⟩
  exact ⟨fun h => atFloor_of S R _ (all h).1 (all h).2,
    withWeights S z based,responsesWithWeights S R z based,rfl,rfl,rfl,fit,
    fun _ ω off => (off (Set.mem_univ ω)).elim,atFloor_of _ _ _ ex normal⟩

end BalancingAct.MainStatements


namespace BalancingAct.MainStatements
open GeneralRounding Discrepancy Minimax

-- ---- \ref{prop:rounding} conditional on GaussianMultiplierRule (Donsker Gaussian multiplier bound) ----
--> \begin{proposition}[Feasible integer rounding]
--> \label{prop:rounding}
--> \label{prop:matching-achievable}
--> Suppose $\model$ is a Donsker class with a measurable envelope $F$ with $\E\{F(X)^2\}<\infty$.
--> There exist nonnegative integer weights $\hat z^{\mathrm r}$ with
--> \[
--> \sum_i\overset{\neg}{W}_i\hat z_i^{\mathrm r}=N_1
--> \]
--> such that
--> \[
--> \roundingerror_{\model,\hgamma}(\hat z^{\mathrm r})
--> =
--> o_p(n^{1/2}/N_1).
--> \]
--> In particular, the error is $o_p(n^{-1/2})$ when $N_1$
--> is proportional to $n$.
--> \end{proposition}
/-- The fractional weights on the controls have integer total N. One choice
of nonnegative integer weights preserves N and achieves both rates in outer
probability. The multiplier input is the same as for weighted discrepancy. -/
theorem feasibleRounding {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Q : Measure X} {Z : ℕ → Ω → X} {f : A → X → ℝ} {F : X → ℝ}
    (iid : DonskerEmpiricalProcess.IID P Q Z)
    (d : DonskerEmpiricalProcess.Donsker P Q Z f)
    (env : SomeBounds.Discrepancy.DonskerColoring.Envelope Q f F)
    (mult : SomeBounds.Discrepancy.DonskerColoring.GaussianMultiplierRule P Q Z f F)
    (s : ∀ n, Ω → Finset (Fin n)) (N : ℕ → Ω → ℕ) (u : ∀ n, Ω → Fin n → ℝ)
    (hu : ∀ n ω i, i ∈ s n ω → 0 ≤ u n ω i)
    (mass : ∀ n ω, ∑ i ∈ s n ω, u n ω i = N n ω) :
    let error := fun (z : ∀ n, Ω → Fin n → ℕ) n ω a =>
      |(∑ i ∈ s n ω, ((z n ω i:ℝ) - u n ω i) * f a (Z i ω))/(N n ω:ℝ)|
    ∃ z : ∀ n, Ω → Fin n → ℕ, (∀ n ω, ∑ i ∈ s n ω, z n ω i = N n ω) ∧
      (∀ ε > (0:ℝ), Tendsto (fun n : ℕ => P.real
        {ω | ∃ a, ε * (Real.sqrt n/N n ω) < error z n ω a}) atTop (𝓝 0)) ∧
      ∀ p : ℝ, 0 < p → Tendsto (fun n : ℕ => P.real {ω | (N n ω:ℝ) < p*n}) atTop (𝓝 0) →
        ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => P.real
          {ω | ∃ a, ε / Real.sqrt n < error z n ω a}) atTop (𝓝 0) :=
  WeightedDonsker.feasible iid d env mult s N u hu mass

-- ---- \ref{prop:sparse-followup-floor} ----
--> \begin{proposition}[The cost floor of selective follow-up]
--> \label{prop:sparse-followup-floor}
--> For each covariate value $x$, let $g_x(w)=\lambda(x)\,1\{w>0\}+v_0(x)w^2$ on $\R_+$, where $\lambda(x)$ is measurable, nonnegative, and bounded, and $0<v_{\min}\le v_0(x)\le v_{\max}<\infty$. Define $w_*(x)=\{\lambda(x)/v_0(x)\}^{1/2}$ and the Berhu (reverse Huber) function
--> \begin{equation}
--> \label{eq:berhu-envelope}
--> g_x^{**}(w)=
--> \begin{cases}
--> 2\{\lambda(x)v_0(x)\}^{1/2}\,w, & 0\le w\le w_*(x),\\
--> \lambda(x)+v_0(x)w^2, & w>w_*(x).
--> \end{cases}
--> \end{equation}
--> Suppose $\gamma\in L^2(P)$ and $p=\operatorname{pr}(W=1)>0$. Any weakly regular sequence of nonnegative control weights $\tilde w$ satisfies
--> \begin{equation}
--> \label{eq:sparse-cost-floor}
--> \liminf_{n\to\infty}\E\left\{\frac1{N_1}\sum_{i=1}^n\overset{\neg}{W}_i g_{X_i}(\tilde w_i)\right\}
--> \ge\frac{1-p}{p}\,\E\bigl\{g_X^{**}(\gamma(X))\mid W=0\bigr\}.
--> \end{equation}
--> \end{proposition}
/-- Weak balance relative to Γ̂ gives the Berhu cost floor of Proposition 2. -/
theorem sparseFollowupFloor {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} (S : SparseFollowup X)
    (iid : IIDSample P (observedLaw T C) Z) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x)
    (law : T = oddsLaw C θ) (sq : MemLp θ 2 (T+C)) (hp : 0 < T.real univ)
    (z : StudyWeights Ω) (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω) :
    RelativeCovariateWeakRegular P (T+C) Z z → ENNReal.ofReal (S.benchmark T C θ) ≤ liminf (fun n =>
      ∫⁻ ω, sampleCost S.observedCost treated (fun i => Z i ω) (fun i => z n i ω) n ∂P) atTop :=
  sparse_followup_lower_relative S iid mθ nn law sq hp z mz pz

-- ---- \ref{prop:sparse-followup} proved under uniform covers and weighted envelope moment rather than Donsker assumptions alone ----
-- Lean uses uniform covers and the weighted envelope moment through ObservedProgram.model.
--> \begin{proposition}[Penalized sparse follow-up balancing]
--> \label{prop:sparse-followup}
--> Under Assumption~\ref{a:overlap} and the cost and moment conditions of Proposition~\ref{prop:sparse-followup-floor}, suppose $\model$ is pointwise measurable, uniformly bounded and nonparametric (Definition~\ref{def:nonparametric}). Suppose $\model$ and $\model^{\ipw}$ are Donsker. Let $\model_1=\{a m+c\cdot1:m\in\model\cup\{0\}, \abs{a}\le1, \abs{c}\le1\}$, let $\hat v_0$ be either $v_0$ or any random variance estimator satisfying $\hat v_0(x)\ge v_{\min}$ and $\sup_x\abs{\hat v_0(x)-v_0(x)}\to_p0$, and let
--> \begin{equation}
--> \label{eq:sparse-penalized}
--> \hat w\in\argmin_{\substack{w\in\R_+^n\\ W_i w_i=0\ \forall i}}
--> \left\{\imbalance_{\model_1}(w)^2
--> +\frac1{N_1^2}\sum_{i=1}^n\overset{\neg}{W}_i
--> \bigl\{\lambda(X_i)\,1\{w_i>0\}+\hat v_0(X_i)w_i^2\bigr\}\right\}.
--> \end{equation}
--> \begin{enumerate}
--> \item[(i)] Any minimizer of~\eqref{eq:sparse-penalized} satisfies $\imbalance_{\model_1}(\hat w)=o_p(n^{-1/2})$ and attains the cost floor of Proposition~\ref{prop:sparse-followup-floor},
/-- Part (i): the sparse penalized estimator attains the Berhu cost floor with
o_p(n^(-1/2)) imbalance, for known variance and for a uniformly consistent
variance estimate. Conventions the print leaves implicit: the minimizer is
a.e.-measurable (`mz`), and `penalizedMinimizer` requires it to be zero when N₁ = 0. -/
theorem sparseFollowup {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} (S : SparseFollowup X)
    (z : StudyWeights Ω) (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω) :
    ∀ (f : A → X → ℝ) (D : ObservedProgram T C P Z θ f), MatchingProgram.denseInflates (T+C) f →
      (D.study.penalizedMinimizer (ObservedProgram.tests f) (fun _ => S.observedCost) z → S.Limits D z) ∧
      ∀ vhat : (ℕ × Ω) → X → ℝ, (∀ p x, S.vmin ≤ vhat p x) →
        Tendsto (uniformVarianceError S.variance vhat) (CLT.inProbability P) (𝓝 0) →
        D.study.penalizedMinimizer (ObservedProgram.tests f)
          (fun p e => followupCost (S.fee (covariate e)) (vhat p (covariate e))) z → S.Limits D z :=
  fun _ D dense => ⟨S.known_variance D dense z mz pz,
    fun vhat low consistent => S.estimated_variance D dense vhat low consistent z mz pz⟩

--> \item[(ii)] Suppose in addition that $\model$ is absolutely convex with $\norm{m(0,\cdot)}_\model<\infty$, $\hat v_0$ is either $v_0$ or estimated from an independent sample, $\E\{Wv_1(X)\}<\infty$, $v_1$ is bounded away from zero, and~\eqref{eq:noise-ui} holds. Then
--> \[
--> \begin{aligned}
--> &N_1^{1/2}(\hat\psi^{\hat w}-\bar{\psi}_n)\rightsquigarrow N(0,V_{\mathrm{sparse}}^{\mathrm s})\\
--> &\qwhere V_{\mathrm{sparse}}^{\mathrm s}=\frac1p\E\bigl[Wv_1(X)+(1-W)v_0(X)\gamma(X)\max\{\gamma(X),w_*(X)\}\bigr].
--> \end{aligned}
--> \]
--> If, moreover, $\hat\mu$ satisfies~\eqref{eq:weighted-l2-body} with $\hat w$ in place of $\hat z^{\mathrm c}$, then the variance estimator $\hat V$ of~\eqref{eq:asymptotic-normality-rounded} evaluated at $\hat w$ satisfies $N_1\hat V\to_p V_{\mathrm{sparse}}^{\mathrm s}$ and $(\hat\psi^{\hat w}-\bar{\psi}_n)/\hat V^{1/2}\rightsquigarrow N(0,1)$.
--> \end{enumerate}
--> \end{proposition}
/-- Part (ii): asymptotic normality at V_sparse and feasible studentization for
any measurable sparse penalized minimizer with known or independent-pilot
uniformly consistent variance estimate. -/
theorem sparseFollowupNormality {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} {f : A → X → ℝ} (S : SparseFollowup X)
    (D : ObservedProgram T C P Z θ f) (dense : MatchingProgram.denseInflates (T+C) f)
    (ζ : (n : ℕ) → Fin n → (Fin n → X ⊕ X) → ℝ) (mζ : ∀ n i, Measurable (ζ n i))
    (optimal : D.study.penalizedMinimizer (ObservedProgram.tests f) (fun _ => S.observedCost)
        (SparseFollowup.ruleWeights Z ζ) ∨
      ∃ vhat : (ℕ × Ω) → X → ℝ, (∀ p x, S.vmin ≤ vhat p x) ∧
        Tendsto (uniformVarianceError S.variance vhat) (CLT.inProbability P) (𝓝 0) ∧
        D.study.penalizedMinimizer (ObservedProgram.tests f)
          (fun p e => followupCost (S.fee (covariate e)) (vhat p (covariate e))) (SparseFollowup.ruleWeights Z ζ))
    (m₁ m₀ v₁ : X → ℝ) (mm₁ : Measurable m₁) (mm₀ : Measurable m₀) (mv₁ : Measurable v₁)
    (iv₁ : Integrable v₁ T) (a : ℝ) (j : A) (regression : ∀ x, m₀ x = a*f j x)
    (R : SparseFollowup.Responses P Z v₁ S.variance) (noise : SparseFollowup.Noise R) :
    let w := SparseFollowup.ruleWeights Z ζ
    let V := S.sparseVariance T C θ v₁
    (∀ ε : ℝ, 0 < ε → ∀ᶠ p in CLT.inProbability P, ∀ i ∈ Finset.range p.1,
      SparseFollowup.squaredAt Z w p i ≤ ε*∑ k ∈ Finset.range p.1, SparseFollowup.squaredAt Z w p k) ∧
    Tendsto (fun p => Real.sqrt p.1*D.study.imbalance (ObservedProgram.tests f) w p) (CLT.inProbability P) (𝓝 0) ∧
    Tendsto (SparseFollowup.conditionalVariance Z S.variance v₁ w) (CLT.inProbability P) (𝓝 V) ∧
    TendstoInDistribution (fun n ω => SparseFollowup.scaledError m₁ m₀ R w (n+1,ω)) atTop id (fun _ => P)
      (gaussianReal 0 V.toNNReal) ∧
    ∀ μhat : StudyWeights Ω, (∀ n i, Measurable (μhat n i)) →
      Tendsto (SparseFollowup.fitRatio Z m₁ m₀ w μhat) (CLT.inProbability P) (𝓝 0) →
      Tendsto (fun p : ℕ × Ω => SparseFollowup.count Z (p.1+1,p.2)*
        SparseFollowup.varianceEstimate m₁ m₀ R w μhat (p.1+1,p.2)) (CLT.inProbability P) (𝓝 V) ∧
      CLT.NormalLimit P (fun n ω => (SparseFollowup.estimate m₁ m₀ R w (n+1,ω)-SparseFollowup.target Z m₁ m₀ (n+1,ω))/
        Real.sqrt (SparseFollowup.varianceEstimate m₁ m₀ R w μhat (n+1,ω))) := by
  have mz : ∀ n i, AEMeasurable (SparseFollowup.ruleWeights Z ζ n i) P := fun n i =>
    (SparseFollowup.measurable_ruleWeights (fun i => (D.iid.law i).measurable) ζ mζ n i).aemeasurable
  have limits : S.Limits D (SparseFollowup.ruleWeights Z ζ) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, 0 ≤ SparseFollowup.ruleWeights Z ζ n i ω := by
    rcases optimal with opt | ⟨vhat,low,consistent,opt⟩
    · have nn := SparseFollowup.minimizer_nonneg D ζ opt
      exact ⟨S.known_variance D dense _ mz (SparseFollowup.rule_nonneg ζ nn) opt, nn⟩
    · have nn := SparseFollowup.minimizer_nonneg D ζ opt
      exact ⟨S.estimated_variance D dense vhat low consistent _ mz (SparseFollowup.rule_nonneg ζ nn) opt, nn⟩
  exact SparseFollowup.normality S D dense ζ mζ limits.1 limits.2 m₁ m₀ v₁ mm₁ mm₀ mv₁ iv₁ a j regression R noise

-- ---- \ref{prop:selective-vs-random} thresholds and lower bounds direct; attainment/normality use uniform covers and (d) takes the error expansion as premise ----
--> \begin{proposition}[Equal-budget follow-up variances]
--> \label{prop:selective-vs-random}
--> Suppose $0<e(X)<1$ almost surely, $p=\operatorname{pr}(W=1)\in(0,1)$ is fixed, $0<v_{\min}\le v_0(x)\le v_{\max}<\infty$, $\E\{Wv_1(X)\}<\infty$, and $\gamma\in L^2(P)$. Write $c=(1-p)/p$, $\E_w(\cdot)=\E(\cdot\mid W=w)$ and $\Var_w(\cdot)=\Var(\cdot\mid W=w)$ for $w\in\{0,1\}$. Fix a contact budget $0<\kappa<c$ per treated unit, and let $f=\kappa/c\in(0,1)$. All four designs below share the treated-arm noise variance $V_1=\E_1\{v_1(X)\}$ on the $N_1$ scale; their control-arm noise variances are as follows.
--> \begin{enumerate}
--> \item[(a)] \emph{Selective follow-up.} There is a unique $t>0$ solving $\E_1[\min\{1/\gamma(X),\,v_0(X)^{1/2}/t\}]=\kappa$.
/-- Part (a), first sentence: for 0 < κ < c = C(𝒳)/T(𝒳), there is a unique t > 0
solving E₁[min{1/γ(X), v₀(X)^{1/2}/t}] = κ. Here E₁(h) = ∫ h dT / T(𝒳), and
positivity of γ under C encodes 0 < e(X) a.s. -/
theorem selectiveThreshold {X : Type*} [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure C] {θ : X → ℝ}
    (law : T = oddsLaw C θ) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x)
    (pos : ∀ᵐ x ∂C, 0 < θ x) (hT : 0 < T.real univ) (v : X → ℝ) (mv : Measurable v)
    (vpos : ∀ x, 0 < v x) {κ : ℝ} (hκ : 0 < κ) (hc : κ < Selective.controlRatio T C) :
    ∃! t : ℝ, 0 < t ∧ (∫ x, min (1/θ x) (Real.sqrt (v x)/t) ∂T)/T.real univ = κ :=
  Selective.selective_threshold law mθ nn pos hT v mv vpos hκ hc

--> Any weakly regular sequence of nonnegative control weights $\tilde w$ with $\limsup_{n\to\infty}\E\{N_1^{-1}\sum_{i=1}^n\overset{\neg}{W}_i 1(\tilde w_i>0)\}\le\kappa$ satisfies
/-- Part (a), lower bound: at the budget threshold t > 0, every weakly regular
(relative to Γ̂) nonnegative weight sequence with limsup expected contact count
at most κ has liminf expected control variance at least V_sel. -/
theorem selectiveLower {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ}
    (v : X → ℝ) {vmin vmax : ℝ} (mv : Measurable v) (pos : 0 < vmin)
    (low : ∀ x, vmin ≤ v x) (high : ∀ x, v x ≤ vmax)
    (iid : IIDSample P (observedLaw T C) Z) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x)
    (law : T = oddsLaw C θ) (sq : MemLp θ 2 (T+C)) (hp : 0 < T.real univ)
    (z : StudyWeights Ω) (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω)
    (weak : RelativeCovariateWeakRegular P (T+C) Z z) {t κ : ℝ} (ht : 0 < t)
    (budget : (∫ x, min (1/θ x) (Real.sqrt (v x)/t) ∂T)/T.real univ = κ)
    (contacts : limsup (fun n => ∫⁻ ω, sampleCost (fun _ u => if 0 < u then 1 else 0) treated
      (fun i => Z i ω) (fun i => z n i ω) n ∂P) atTop ≤ ENNReal.ofReal κ) :
    ENNReal.ofReal ((∫ x, max (θ x*v x) (t*Real.sqrt (v x)) ∂T)/T.real univ) ≤
      liminf (fun n => ∫⁻ ω, sampleCost (fun e u => ENNReal.ofReal (v (covariate e)*u^2)) treated
        (fun i => Z i ω) (fun i => z n i ω) n ∂P) atTop :=
  selective_lower v mv pos low high iid mθ nn law sq hp z mz pz weak ht budget contacts

export GeneralRounding (berhu_minus_budget)

--> Under the conditions of Proposition~\ref{prop:sparse-followup}(i) with constant contact fee $\lambda=t^2$, any minimizer $\hat w$ of~\eqref{eq:sparse-penalized} satisfies $N_1^{-1}\sum_{i=1}^n\overset{\neg}{W}_i 1(\hat w_i>0)\to_p\kappa$ (and in expectation) and $N_1^{-1}\sum_{i=1}^n\overset{\neg}{W}_i v_0(X_i)\hat w_i^2\to_p V_{\mathrm{sel}}$;
/-- Part (a), attainment: under the conditions of `sparseFollowup` with constant
contact fee t², any measurable minimizer ŵ (with known v₀ or a uniformly
consistent estimate v̂₀ ≥ v_min) has contact count tending to κ in probability
and in expectation, and control-arm variance tending to V_sel in probability. -/
theorem selectiveAttainment {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} {f : A → X → ℝ}
    (v : X → ℝ) {vmin vmax : ℝ} (mv : Measurable v) (pos : 0 < vmin)
    (low : ∀ x, vmin ≤ v x) (high : ∀ x, v x ≤ vmax) {t κ : ℝ} (ht : 0 < t)
    (budget : (∫ x, min (1/θ x) (Real.sqrt (v x)/t) ∂T)/T.real univ = κ)
    (D : ObservedProgram T C P Z θ f) (dense : MatchingProgram.denseInflates (T+C) f)
    (z : StudyWeights Ω) (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω)
    (optimal : D.study.penalizedMinimizer (ObservedProgram.tests f)
        (fun _ e => followupCost (t^2) (v (covariate e))) z ∨
      ∃ vhat : (ℕ × Ω) → X → ℝ, (∀ p x, vmin ≤ vhat p x) ∧
        Tendsto (uniformVarianceError v vhat) (CLT.inProbability P) (𝓝 0) ∧
        D.study.penalizedMinimizer (ObservedProgram.tests f)
          (fun p e => followupCost (t^2) (vhat p (covariate e))) z) :
    Tendsto (SparseFollowup.contactCount Z z) (CLT.inProbability P) (𝓝 κ) ∧
    Tendsto (fun n => ∫ ω, SparseFollowup.contactCount Z z (n,ω) ∂P) atTop (𝓝 κ) ∧
    Tendsto (SparseFollowup.controlQuadratic Z v z) (CLT.inProbability P)
      (𝓝 ((∫ x, max (θ x*v x) (t*Real.sqrt (v x)) ∂T)/T.real univ)) :=
  SparseFollowup.selective_attainment v mv pos low high ht budget D dense z mz pz optimal

--> under Proposition~\ref{prop:sparse-followup}(ii), $N_1^{1/2}(\hat\psi^{\hat w}-\bar{\psi}_n)\rightsquigarrow N(0,V_1+V_{\mathrm{sel}})$.
/-- Part (a), asymptotic normality: under the conditions of `sparseFollowupNormality`
at constant contact fee t², N₁^{1/2}(ψ̂^ŵ - ψ̄_n) ⇝ N(0, V₁ + V_sel). -/
theorem selectiveNormality {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} {f : A → X → ℝ}
    (v : X → ℝ) {vmin vmax : ℝ} (mv : Measurable v) (pos : 0 < vmin)
    (low : ∀ x, vmin ≤ v x) (high : ∀ x, v x ≤ vmax) {t : ℝ} (ht : 0 < t)
    (D : ObservedProgram T C P Z θ f) (dense : MatchingProgram.denseInflates (T+C) f)
    (ζ : (n : ℕ) → Fin n → (Fin n → X ⊕ X) → ℝ) (mζ : ∀ n i, Measurable (ζ n i))
    (optimal : D.study.penalizedMinimizer (ObservedProgram.tests f)
        (fun _ e => followupCost (t^2) (v (covariate e))) (SparseFollowup.ruleWeights Z ζ) ∨
      ∃ vhat : (ℕ × Ω) → X → ℝ, (∀ p x, vmin ≤ vhat p x) ∧
        Tendsto (uniformVarianceError v vhat) (CLT.inProbability P) (𝓝 0) ∧
        D.study.penalizedMinimizer (ObservedProgram.tests f)
          (fun p e => followupCost (t^2) (vhat p (covariate e))) (SparseFollowup.ruleWeights Z ζ))
    (m₁ m₀ v₁ : X → ℝ) (mm₁ : Measurable m₁) (mm₀ : Measurable m₀) (mv₁ : Measurable v₁)
    (iv₁ : Integrable v₁ T) (a : ℝ) (j : A) (regression : ∀ x, m₀ x = a*f j x)
    (R : SparseFollowup.Responses P Z v₁ v) (noise : SparseFollowup.Noise R) :
    TendstoInDistribution (fun n ω => SparseFollowup.scaledError m₁ m₀ R (SparseFollowup.ruleWeights Z ζ) (n+1,ω))
      atTop id (fun _ => P)
      (gaussianReal 0 ((∫ x, v₁ x ∂T)/T.real univ +
        (∫ x, max (θ x*v x) (t*Real.sqrt (v x)) ∂T)/T.real univ).toNNReal) :=
  SparseFollowup.selective_normality v mv pos low high ht D dense ζ mζ optimal m₁ m₀ v₁ mm₁ mm₀ mv₁
    iv₁ a j regression R noise

--> \item[(b)] \emph{Variance-blind selective follow-up.} There is a unique $w>0$ solving $\E_1[1/\max\{\gamma(X),w\}]=\kappa$.
/-- Part (b), first sentence: for 0 < κ < c = C(𝒳)/T(𝒳), there is a unique w > 0
solving E₁[1/max{γ(X), w}] = κ. -/
theorem blindThreshold {X : Type*} [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure C] {θ : X → ℝ}
    (law : T = oddsLaw C θ) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x)
    (pos : ∀ᵐ x ∂C, 0 < θ x) (hT : 0 < T.real univ) {κ : ℝ} (hκ : 0 < κ)
    (hc : κ < Selective.controlRatio T C) :
    ∃! w : ℝ, 0 < w ∧ (∫ x, 1/max (θ x) w ∂T)/T.real univ = κ :=
  Selective.blind_threshold law mθ nn pos hT hκ hc

--> Under the model and overlap conditions of Proposition~\ref{prop:sparse-followup}(i), applied to~\eqref{eq:sparse-penalized} with constant surrogate variance $\hat v_0\equiv1$ and contact fee $w^2$, any minimizer $\hat w^{\mathrm{blind}}$ satisfies $N_1^{-1}\sum_{i=1}^n\overset{\neg}{W}_i 1(\hat w_i^{\mathrm{blind}}>0)\to_p\kappa$ (and in expectation) and has control-arm conditional noise variance converging in probability to
/-- Part (b), attainment: any measurable minimizer ŵ^blind of the sparse program
with surrogate variance 1 and contact fee w² has contact count tending to κ in
probability and in expectation, and control-arm conditional noise variance
tending in probability to V_blind. Slightly more general than printed: holds for
any bounded measurable v₀ ≥ 0 without a positive lower bound on v₀. -/
theorem blindAttainment {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} {f : A → X → ℝ}
    (v : X → ℝ) {vmax : ℝ} (mv : Measurable v) (v0 : ∀ x, 0 ≤ v x)
    (high : ∀ x, v x ≤ vmax) {w κ : ℝ} (hw : 0 < w)
    (budget : (∫ x, 1/max (θ x) w ∂T)/T.real univ = κ)
    (D : ObservedProgram T C P Z θ f) (dense : MatchingProgram.denseInflates (T+C) f)
    (z : StudyWeights Ω) (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω)
    (optimal : D.study.penalizedMinimizer (ObservedProgram.tests f) (fun _ _ => followupCost (w^2) 1) z) :
    Tendsto (SparseFollowup.contactCount Z z) (CLT.inProbability P) (𝓝 κ) ∧
    Tendsto (fun n => ∫ ω, SparseFollowup.contactCount Z z (n,ω) ∂P) atTop (𝓝 κ) ∧
    Tendsto (SparseFollowup.controlQuadratic Z v z) (CLT.inProbability P)
      (𝓝 ((∫ x, v x*max (θ x) w ∂T)/T.real univ)) :=
  SparseFollowup.blind_attainment v mv v0 high hw budget D dense z mz pz optimal

--> \item[(c)] \emph{Integer matching.} The control-arm variance floor of Proposition~\ref{prop:matching-cost} rewrites as
/-- Part (c), first clause: the matching benchmark splits as V₁ + control floor,
and the control-arm floor of `prop:matching-cost` rewrites as V_match. -/
theorem matchingFloorRewrite {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ATT.Population X} (S : ATT.Sample Ω X P M) :
    ATT.benchmark S = EqualBudget.treatedVariance S + EqualBudget.matchingFloor S ∧
    EqualBudget.matchingFloor S = EqualBudget.matchVariance S :=
  ⟨EqualBudget.benchmark_split S, EqualBudget.matching_floor_rewrite S⟩

--> and under the conditions of Theorem~\ref{cor:integer-sbw}, the constrained integer minimizer $\hat z^{\mathrm c}$ has contact count $N_1^{-1}\sum_{i=1}^n\overset{\neg}{W}_i 1(\hat z_i^{\mathrm c}>0)\to_p\kappa_{\mathrm{match}}:=\E_1[1/\max\{\gamma(X),1\}]$ (and in expectation).
/-- Part (c), second clause: under the conditions of `constrained` (`cor:integer-sbw`),
there is a tolerance b = o(n^{-1/2}) giving feasibility, inference at the matching
floor, and contact count converging to κ_match = E₁[1/max{γ(X),1}] in probability
and in expectation for every fitting rule and for a design-measurable fitting rule. -/
theorem matchingBudget {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ATT.Population X}
    (S : ATT.Sample Ω X P M) (R : ATT.Responses S) (f : A → X → ℝ) (T C : Measure X)
    [IsFiniteMeasure T] [IsFiniteMeasure C] (d : MatchingModel S f T C)
    (noise : MatchingNoise S R)
    (weighted : Integrable (fun x => (1+M.odds x)*(d.F x)^2) (T+C)) :
    ∃ b : ℕ → ℝ, Tendsto (fun n : ℕ => Real.sqrt n*b n) atTop (𝓝 0) ∧
      EqualBudget.BudgetResult S R f b :=
  (processInputs (A:=A) S T C).elim fun pub =>
    EqualBudget.integer_balancing_budget S R f (program S f T C d)
      (entropyData S f T C d) pub weighted ⟨noise.positive,noise.tails⟩

--> \item[(d)] \emph{Covariate-blind subsampling.} Let $K=\lceil\kappa N_1\rceil$ and let $S$ be the first $K$ controls in sample order (well defined with probability tending to one, with $K/N_0\to_p f$). For an efficient weighting estimator of $\bar{\psi}_n$ using outcomes from the treated units and from $S$, with error expansion
--> \[
--> \frac1{N_1}\sum_{i=1}^n W_i\varepsilon_i
--> -\frac1{N_1}\sum_{j\in S}\frac{\gamma(X_j)}{f}\,\varepsilon_j
--> +o_p(N_1^{-1/2})
--> \]
--> (set to zero when $K>N_0$ or $N_1=0$), the control-arm component of the conditional variance of its leading term on the $N_1$ scale converges in probability and in expectation to
--> \[
--> V_{\mathrm{rand}}=\frac1f\,\E_1\bigl\{\gamma(X)v_0(X)\bigr\}.
--> \]
--> \end{enumerate}
--> \end{proposition}
/-- Part (d): for 0 < κ < c = (1-p)/p, the event Eₙ = {N₁ ≥ 1, K ≤ N₀} holds
with probability tending to one, K/N₀ → f = κ/c in probability, and the
control-arm component `EqualBudget.randComponent` (zero off Eₙ) converges to
V_rand in probability and in expectation. `randomSubsampleVariance` below shows
that on Eₙ, N₁ times the conditional variance of the printed leading term given
the design equals the treated term plus `EqualBudget.randComponent`. -/
theorem randomSubsample {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ATT.Population X} (S : ATT.Sample Ω X P M)
    (κ : ℝ) (hκ : 0 < κ) (hκc : κ < EqualBudget.armRatio S) :
    (∀ᶠ v : ℕ × Ω in CLT.inProbability P, EqualBudget.Defined S κ v.1 v.2) ∧
    Tendsto (fun v : ℕ × Ω => (EqualBudget.Prefix.budget κ (EqualBudget.labels S v.2) v.1 : ℝ) /
      (EqualBudget.Prefix.controls (EqualBudget.labels S v.2) v.1 : ℝ))
      (CLT.inProbability P) (𝓝 (EqualBudget.fraction S κ)) ∧
    Tendsto (fun v : ℕ × Ω => EqualBudget.randComponent S κ v.1 v.2)
      (CLT.inProbability P) (𝓝 (EqualBudget.randVariance S κ)) ∧
    Tendsto (fun n => ∫ ω, EqualBudget.randComponent S κ n ω ∂P)
      atTop (𝓝 (EqualBudget.randVariance S κ)) :=
  EqualBudget.random_subsample S κ hκ hκc

--> For an efficient weighting estimator of $\bar{\psi}_n$ using outcomes from the treated units and from $S$, with error expansion
--> \[
--> \frac1{N_1}\sum_{i=1}^n W_i\varepsilon_i
--> -\frac1{N_1}\sum_{j\in S}\frac{\gamma(X_j)}{f}\,\varepsilon_j
--> +o_p(N_1^{-1/2})
--> \]
--> (set to zero when $K>N_0$ or $N_1=0$), the control-arm component of the conditional variance of its leading term on the $N_1$ scale
/-- Part (d), conditional-variance identity: on Eₙ, N₁ times the conditional
variance of the printed leading term `EqualBudget.leading S R κ n` = Σᵢ bᵢ εᵢ
(with bᵢ = {Wᵢ − 1(i ∈ S) γ(Xᵢ)/f}/N₁ on Eₙ and 0 off Eₙ) given the design
equals N₁⁻¹ Σᵢ Wᵢ v₁(Xᵢ) plus `EqualBudget.randComponent`. The export
`leading_conditional_variance` gives L² integrability and the unscaled identity
Var(Σᵢ bᵢ εᵢ | design) = Σᵢ bᵢ² v_{Wᵢ}(Xᵢ) almost surely. -/
theorem randomSubsampleVariance {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ATT.Population X}
    (S : ATT.Sample Ω X P M) (R : ATT.Responses S) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∀ᵐ ω ∂P, EqualBudget.Defined S κ n ω →
      (EqualBudget.Prefix.treated (EqualBudget.labels S ω) n : ℝ) *
        Var[EqualBudget.leading S R κ n; P | MeasurableSpace.comap (ATT.row S n) inferInstance] ω =
      (∑ i ∈ Finset.range n, ATT.w (S.Z i ω) * M.v₁ (S.Z i ω).2) /
        (EqualBudget.Prefix.treated (EqualBudget.labels S ω) n : ℝ) +
        EqualBudget.randComponent S κ n ω :=
  EqualBudget.leading_variance_scaled S R hκ n

export EqualBudget (leading_variance_split leading_conditional_variance)

-- ---- \ref{lem:bounded-weight-reduction} ----
--> \begin{lemma}[Reduction to bounded weights]
--> \label{lem:bounded-weight-reduction}
--> Let \((a_n)\) be real numbers, \(V\) a constant, and \(w\) design-based control
--> weights. Suppose (i) \(\liminf a_n\ge V\) along every subsequence along which
--> \(C(w)=O_p(1)\), and (ii) \(a_n\ge c_0\,\E C(w)\) for a constant \(c_0>0\).
--> Then \(\liminf_n a_n\ge V\).
--> \end{lemma}
/-- Reduction to subsequences with tight C(w). Both liminf inequalities are written
as "for every l < V, eventually l ≤ a_n", covering divergence to +∞; the mean
bound a_n ≥ c₀ E C(w) is stated in [0,∞]. -/
theorem boundedWeightReduction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (a : ℕ → ℝ) (V : ℝ) (Cw : ℕ → Ω → ℝ) (mC : ∀ n, AEMeasurable (Cw n) P)
    {c₀ : ℝ} (hc : 0 < c₀)
    (sub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ k in atTop, P {ω | K < Cw (φ k) ω} ≤ ENNReal.ofReal ε) →
      ∀ l < V, ∀ᶠ k in atTop, l ≤ a (φ k))
    (mean : ∀ n, ENNReal.ofReal c₀ * ∫⁻ ω, ENNReal.ofReal (Cw n ω) ∂P ≤ ENNReal.ofReal (a n)) :
    ∀ l < V, ∀ᶠ n in atTop, l ≤ a n :=
  bounded_weight_reduction a V Cw mC hc sub mean

-- ---- \ref{prop:general-lower-bound} ----
--> \begin{proposition}[Convex-envelope lower bound]
--> \label{prop:general-lower-bound}
--> Suppose \(\gamma\in L^2(P)\), \(p=\Pr(W=1)>0\), and \(g_x:\R_+\to[0,\infty]\)
--> satisfies the setup above with \(g_x(w)\ge c_0w^2\) for a constant \(c_0>0\)
--> and all \(x,w\), \(\E_0[g_X^{**}(\gamma(X))]<\infty\), and linear
--> slope growth: there exist a measurable function \(L_1\in L^2(P)\) and a
--> constant \(L_2<\infty\) such that \(\partial g_x^{**}(\gamma(x))\) admits a
--> measurable selection \(s_x(\gamma(x))\) satisfying
--> \[
--> \abs{s_x(\gamma(x))}\le L_1(x)+L_2\gamma(x)
--> \qquad\text{for }P\text{-a.e.\ }x
--> \]
--> (noting that \(\gamma\in L^2(P)\) implies \(e(X)<1\) \(P\)-a.s., so \(P\ll P_0\)).
--> Then any weakly regular sequence of nonnegative \(\mathcal D\)-measurable
--> control weights \(\tilde w=(\tilde w_1,\dots,\tilde w_n)\) satisfying
--> \eqref{eq:weak-regularity-matching} obeys
--> \[
--> \liminf_{n\to\infty}
--> \E\left\{\frac1{N_1}\sum_{i=1}^n\overset{\neg}{W}_i g_{X_i}(\tilde w_i)\right\}
--> \ge\frac{1-p}{p}\,\E_0\bigl\{g_X^{**}(\gamma(X))\bigr\}.
--> \]
--> \end{proposition}
/-- Weak balance relative to Γ̂ against each fixed L² covariate test, with
quadratic coercivity g_x(w) ≥ c₀w², gives the envelope lower bound. The treated
denominator is zero by convention on an empty treated arm. -/
theorem convexEnvelopeLowerBound {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : OddsStudy P E) (g : E → ℝ → ℝ≥0∞)
    (s : SupportingTest S g) {c₀ : ℝ} (hc : 0 < c₀)
    (quad : ∀ e u, 0 ≤ u → ENNReal.ofReal (c₀ * u ^ 2) ≤ g e u)
    (w : ℕ → ℕ → Ω → ℝ) (meas : ∀ n i, AEMeasurable (w n i) P)
    (nonneg : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ w n i ω) (weak : S.relWeak w) :
    ENNReal.ofReal (S.benchmark g) ≤ liminf (fun n =>
      ∫⁻ ω, sampleCost g S.W (fun i => S.Z i ω) (fun i => w n i ω) n ∂P) atTop :=
  lower_at_biconjugate_relative S g s hc quad w meas nonneg weak

-- ---- \ref{eq:chord-identities} ----
--> w&=\{1-q(x,w)\}w_-(x,w)+q(x,w)w_+(x,w), \\
--> g_x^{**}(w)&=\{1-q(x,w)\}g_x(w_-(x,w))+q(x,w)g_x(w_+(x,w)).
/-- Nearest finite contacts give both barycentric identities with the same q. -/
theorem supportingChords (g : ℝ → ℝ≥0∞) {w : ℝ} (lsc : LowerSemicontinuousOn g (Ici 0))
    (growth : Tendsto (fun u => g u/ENNReal.ofReal u) atTop (𝓝 ⊤))
    (dom : w ∈ convexHull ℝ {u | FiniteCost g u}) :
    ∃ d : NearestChord g (costBiconjugate g) w,
      w = (1-d.q)*d.lo+d.q*d.hi ∧ costBiconjugate g w =
        (1-d.q)*(g d.lo).toReal+d.q*(g d.hi).toReal := by
  obtain ⟨d⟩ := biconjugate_nearestChord lsc growth dom
  exact ⟨d,d.chord_identities⟩

-- ---- \ref{lem:weighted-hdisc} deterministic bound proved; Donsker rates conditional on GaussianMultiplierRule ----
--> \begin{lemma}[Weighted hereditary discrepancy with auxiliary linear constraints]
--> \label{lem:weighted-hdisc}
--> Let \(\calF\) be a class of functions that contains zero, let \(C_0\) and \(c_3\) be the
--> universal constants of Lemma~\ref{lemm:bdd_ent_class}, and write
--> \(H_n(\rho,s,t)\) for the right-hand side of that lemma. On every sample,
--> these bounds hold simultaneously for every subset \(\calU\subseteq\{1,\dots,n\}\), every vector
--> \(\Delta\in[0,\bar\Delta]^n\) with \(\bar\Delta>0\), every pair of auxiliary
--> vectors \(u^{(1)},u^{(2)}\in[-1,1]^n\) (all possibly data-dependent), and
--> every \(\rho\in(0,1)\) and \(s,t\ge1\) with \(2^{2^{s+2}}\le c_3\rho n\):
--> \begin{enumerate}
--> \item[(i)] For every \(I\subseteq\calU\), there is a coloring
--> \(\epsilon\in\{-1,1\}^n\) such that
--> \[
--> \frac1{\sqrt n}\sup_{f\in\calF}\abs*{\sum_{i\in I}\epsilon_i\Delta_i f(X_i)}
--> \le\bar\Delta\cdot H_n(\rho,s,t)
--> \qand
--> \max_{k\in\{1,2\}}\abs*{\sum_{i\in I}\epsilon_i u_i^{(k)}}\le C_0.
--> \]
--> In particular, if \(\calF\) is Donsker with a square-integrable envelope, then
--> \(\sup_{\calU\subseteq\{1,\dots,n\},\,\Delta\in[0,\bar\Delta]^n}
--> \hdisc\bigl(\{(\Delta_i f(X_i))_{i\in\calU}:f\in\calF\}\bigr)
--> =o_p(\bar\Delta n^{1/2})\), even when we restrict the colorings to
--> those satisfying both auxiliary bounds above, uniformly in \(u^{(1)},u^{(2)}\).
--> \item[(ii)] For every \(q\in[0,1]^{\calU}\), there exist binary selectors
--> \(B\in\{0,1\}^{\calU}\) such that, simultaneously,
--> \[
--> \frac1{\sqrt n}\sup_{f\in\calF}
--> \abs*{\sum_{i\in\calU}(B_i-q_i)\Delta_i f(X_i)}
--> \le\bar\Delta\cdot H_n(\rho,s,t)
--> \qand
--> \max_{k\in\{1,2\}}\abs*{\sum_{i\in\calU}(B_i-q_i)u_i^{(k)}}\le C_0.
--> \]
--> In particular, if \(\calF\) is Donsker with a square-integrable envelope, we can choose
--> \(B\) so that, uniformly in \(\calU,\Delta,u^{(1)},u^{(2)},q\),
--> \[
-->  \sup_{f\in\calF}\abs*{\sum_{i\in\calU}(B_i-q_i)\Delta_i f(X_i)}
-->  =o_p(\bar\Delta n^{1/2})
-->  \qand
-->  \max_{k=1,2}\abs*{\sum_{i\in\calU}(B_i-q_i)u_i^{(k)}}\le C_0.
--> \]
--> \end{enumerate}
--> \end{lemma}
/-- On each sample the same bound holds for every admissible choice of weights,
subset, auxiliary rows and target. Here D is the upper bound on the weights.
The two outer probability conclusions hold together, using the cited Gaussian
multiplier theorem as the explicit input 'GaussianMultiplierRule'. -/
theorem jointColoring {A X : Type*} (f : A → X → ℝ) (F : X → ℝ) :
    (∀ {n : ℕ} (x : Fin n → X), (∀ a z, |f a z| ≤ F z) →
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ s t : ℕ,
      (MendelsonPartialColoring.Links.cap (s+2):ℝ) ≤ (1/1048576) * ρ * n →
      WeightedDonsker.Simultaneous x f (WeightedDonsker.H x f F ρ s t)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
      (P : Measure Ω) (Q : Measure X) (Z : ℕ → Ω → X),
      DonskerEmpiricalProcess.IID P Q Z → DonskerEmpiricalProcess.Donsker P Q Z f →
      SomeBounds.Discrepancy.DonskerColoring.Envelope Q f F →
      SomeBounds.Discrepancy.DonskerColoring.GaussianMultiplierRule P Q Z f F →
      ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => P.real
        {ω | ¬ WeightedDonsker.Simultaneous (fun i : Fin n => Z i ω) f ε}) atTop (𝓝 0)) := by
  constructor
  · intro n x dom ρ hρ hρ' s t hn
    exact WeightedDonsker.every_sample x dom hρ hρ' hn t
  · intro Ω mΩ mX P Q Z iid d env mult
    exact WeightedDonsker.rate iid d env mult

export GeneralRounding (isClosed_finite_contact_in_hull iid_selector_rate design_measurable_optimal_selector)

-- ---- \ref{thm:general-achievability} proved under uniform covers and weighted envelope moment (EntropyModel) rather than Donsker assumptions alone ----
-- Lean uses EntropyModel, including uniform covers and the weighted envelope moment.
--> \begin{lemma}[Contact/chord discrepancy-rounded oracle]
--> \label{thm:general-achievability}
--> Suppose the hypotheses of Lemma~\ref{lem:minimax-donsker} hold. Let
--> \(g_x:\R_+\to[0,\infty]\) satisfy the setup above with
--> \(\R_+\subseteq\operatorname{dom} g_x^{**}\),
--> \(\E_0[g_X^{**}(\gamma(X))]<\infty\), and:
--> \begin{enumerate}
--> \item[(a)] \emph{Linear slope growth:} there exist \(L_1\in L^2(P)\) and
--> \(L_2<\infty\) such that for \(P_0\)-a.e.\ \(x\) and every \(w\ge0\), there is
--> a supporting slope \(s_x(w)\in\partial g_x^{**}(w)\) satisfying
--> \(\abs{s_x(w)}\le L_1(x)+L_2 w\);
--> \item[(b)] \emph{Bounded chord jumps:}
--> \(\sup_{x\in\calX,\,w\ge0}\Delta(x,w)\le\bar\Delta<\infty\).
--> \end{enumerate}
--> Let \(\hat\gamma\) be the nonnegative, exactly normalized balancing weights of
--> Lemma~\ref{lem:minimax-donsker}, partition the controls into the contact set
--> \(\calC=\{i:W_i=0,\ \hat\gamma_i\in K_{X_i}\}\) and chord set
--> \(\calU=\{i:W_i=0,\ \hat\gamma_i\notin K_{X_i}\}\), and set
--> \(w_{i,\pm}=w_\pm(X_i,\hat\gamma_i)\), \(\Delta_i=\Delta(X_i,\hat\gamma_i)\),
--> \(q_i=q(X_i,\hat\gamma_i)\), and \(\delta_i=\delta(X_i,\hat\gamma_i)\) for
--> \(i\in\calU\). Applying Lemma~\ref{lem:weighted-hdisc}(ii) on \(\calU\) to
--> \(\calF=\model_1\), \(\Delta\), and the auxiliary vectors
--> \(u^{(1)}=\b1_{\calU}\) and
--> \(u_i^{(2)}=(\delta_i/M_n)1\{\abs{\delta_i}\le M_n\}\) (with
--> \(M_n=\sqrt n\)) yields binary selectors \(B\in\{0,1\}^{\calU}\) such that the
--> contact/chord rounded weights
--> \[
--> w_i=
--> \begin{cases}
--> \hat\gamma_i, & i\in\calC,\\
--> w_{i,-}+B_i\Delta_i, & i\in\calU,
--> \end{cases}
--> \]
--> satisfy \(w_i\in K_{X_i}\) for every control \(i\),
--> \begin{equation}
--> \label{eq:general-achievability}
--> \imbalance_{\model_1}(w)=o_p(n^{-1/2}),
--> \qquad
--> \frac1{N_1}\sum_{i=1}^n\overset{\neg}{W}_i g_{X_i}(w_i)
--> =\frac{1-p}{p}\,\E_0\bigl\{g_X^{**}(\gamma(X))\bigr\}+o_p(1),
--> \end{equation}
--> and \(\abs{\sum_{i\in\calU}(B_i-q_i)}\le C_0\).
--> \end{lemma}
/-- The pilot, one binary rounding of its weights, the treated-normalized cost
limit and the uniform root-n imbalance limit all refer to the observed iid rows. -/
theorem roundedOracle {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (T C : Measure X) [IsFiniteMeasure T] [IsFiniteMeasure C] (P : Measure Ω)
    (Z : ℕ → Ω → X ⊕ X) (iid : Minimax.IIDSample P (Minimax.observedLaw T C) Z)
    (θ : X → ℝ) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x) (sq : MemLp θ 2 (T+C))
    (odds : T = Minimax.oddsLaw C θ) (positive : 0 < T.real univ)
    (f : A → X → ℝ) (model : EntropyModel (T+C) θ f) (cost : PopulationCost C θ)
    (joint : Measurable fun p : X × ℝ => cost.g p.1 p.2) :
    ∃ pilot B W, DesignAttains (T := T) (P := P) (Z := Z) nn f cost pilot B W
      (combinedConstant PublishedDischarged.partialColorConst 2) :=
  measurable_rounded_oracle T C P Z iid θ mθ nn sq odds positive f model cost
    (PublishedDischarged.publishedRounding P (Minimax.observedLaw T C) Z A) joint
    (fun n => PublishedDischarged.completedProbabilityProjection (Fin n → X ⊕ X))

export GeneralRounding (rounded_oracle)

-- ---- \ref{rem:unbounded-delta} ----
-- Lean uses EntropyModel, which also requires the odds-weighted envelope moment.
--> \begin{remark}[Unbounded chord jumps]
--> For this extension suppose in addition that \(\model\) has bounded uniform
--> entropy integral for a square-integrable envelope \(F\).
--> The uniform bound \(\sup_{x,w}\Delta(x,w)\le\bar\Delta\) in
--> Lemma~\ref{thm:general-achievability}(b) can be relaxed whenever, for the
--> envelope \(F_1=F+1\) of \(\model_1\), the weighted chord variances
--> \(q_i(1-q_i)\Delta_i^2 F_1(X_i)^2\) are asymptotically uniformly integrable in the sense that \(\lim_{M\to\infty}\limsup_{n\to\infty}
--> \Pr\bigl(n^{-1}\sum_{i\in\calU}q_i(1-q_i)\Delta_i^2 F_1(X_i)^2 1\{\Delta_i>M\}>\varepsilon\bigr)=0\)
--> for every \(\varepsilon>0\) (which reduces to asymptotic uniform integrability
--> of \(q_i(1-q_i)\Delta_i^2\) whenever \(F\) is bounded). Indeed, splitting
--> \(\calU\) into \(\calU_{\le M}=\{i\in\calU:\Delta_i\le M\}\) and
--> \(\calU_{>M}=\{i\in\calU:\Delta_i>M\}\), one applies
--> Lemma~\ref{lem:weighted-hdisc}(ii) on \(\calU_{\le M}\) (contributing
--> \(o_p(M n^{1/2}/N_1)\) to imbalance) and samples
--> \(B_i\sim\operatorname{Bernoulli}(q_i)\) independently given the data on
--> \(\calU_{>M}\). Conditional symmetrization and Dudley's entropy integral with
--> envelope \(F_1=1+F\) bound the conditional expected imbalance from \(\calU_{>M}\) by
--> \(c\,J(1,\model_1,F_1)N_1^{-1}\{\sum_{i\in\calU_{>M}}q_i(1-q_i)\Delta_i^2(1+F(X_i))^2\}^{1/2}\),
--> so letting \(M\to\infty\) slowly preserves \(\imbalance_{\model_1}(w)=o_p(n^{-1/2})\).
--> Cost convergence in~\eqref{eq:general-achievability} is likewise preserved whenever the tail cost jumps vanish,
--> \(\lim_{M\to\infty}\limsup_{n\to\infty}\Pr(N_1^{-1}\sum_{i\in\calU_{>M}}\abs{\delta_i}>\varepsilon)=0\) for every \(\varepsilon>0\).
/-- For every real pilot with the limits of the paper's real-weight oracle, and
such pilots exist, the variance-tail condition on that pilot's own chord
quantities gives one measurable rounding of it with contact at every control,
root-n padded imbalance tending to zero in probability and, when the absolute
tail cost jumps vanish, cost convergence for the same weights. The chord-count
bound of the bounded-jump lemma is not claimed; the remark does not say
whether it survives. -/
theorem unboundedOracle {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (T C : Measure X) [IsFiniteMeasure T] [IsFiniteMeasure C]
    (P : Measure Ω) (Z : ℕ → Ω → X ⊕ X) (iid : IIDSample P (observedLaw T C) Z)
    (θ : X → ℝ) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x) (sq : MemLp θ 2 (T+C))
    (law : T = oddsLaw C θ) (hp : 0 < T.real Set.univ) (f : A → X → ℝ)
    (S : EntropyModel (T+C) θ f) (c : TailPopulationCost C θ)
    (joint : Measurable fun p : X × ℝ => c.g p.1 p.2) :
    Nonempty (RealPilot P Z θ (padded f)) ∧
    ∀ pilot : RealPilot P Z θ (padded f),
      let r := c.row pilot nn
      let env := fun (p : ℕ × Ω) (i : Fin p.1) => 1+S.F (rowX Z p i)
      EnergyUI (fun _ => P) (fun n ω => tailEnergy (r (n,ω)).I (r (n,ω)).q (r (n,ω)).jump (env (n,ω))) →
      ∃ B W, UnboundedDesignAttains (T:=T) nn f c pilot B W :=
  ⟨(padded_pilot_coloring T C P Z iid θ mθ nn sq law hp f S
      (PublishedDischarged.publishedRounding P (observedLaw T C) Z A)).elim fun pilot _ => ⟨pilot⟩,
    measurable_observed_unbounded_oracle_of_pilot T C P Z iid θ mθ nn sq law hp f S c
      (PublishedDischarged.publishedRounding P (observedLaw T C) Z A) (by positivity)
      (fun n => PublishedDischarged.pollard710 (Fin n) (Option A) (fun t => S.N t + 1)) joint
      (fun n => PublishedDischarged.completedProbabilityProjection (Fin n → X ⊕ X))⟩

export Discrepancy (unbounded_chord_imbalance_iid)

section NonconvexProgram
variable {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} {f : A → X → ℝ}
    (D : ObservedProgram T C P Z θ f) (c : PopulationCost C θ)
open ObservedProgram

-- ---- \ref{thm:penalized-minimax} proved under uniform covers and weighted envelope moment rather than Donsker assumptions alone ----
--> \begin{theorem}[Penalized minimax balancing under non-convex costs]
--> Suppose the hypotheses of Lemma~\ref{thm:general-achievability} hold, that
--> \(\model\) is nonparametric (Definition~\ref{def:nonparametric}), and that
--> \(g_x\) is quadratically coercive: \(g_x(w)\ge c_0 w^2\) for all \(w\ge0\) and
--> \(P_0\)-a.e.\ \(x\), for some constant \(c_0>0\). Write
--> \(L^*=\{(1-p)/p\}\E_0\{g_X^{**}(\gamma(X))\}\). \begin{enumerate}
--> \item[(i)] \emph{Known cost \(g_x\).} Any minimizer
--> \hat w\in\argmin_{\substack{w\in\R_+^n\\ W_i w_i=0\ \forall i}} \left\{N_1\,\imbalance_{\model_1}(w)^2
--> +\frac1{N_1}\sum_{i=1}^n\overset{\neg}{W}_i g_{X_i}(w_i)\right\}
--> (equivalently minimizing \(\imbalance_{\model_1}(w)^2+N_1^{-2}\sum_{i=1}^n\overset{\neg}{W}_i g_{X_i}(w_i)\)) satisfies \[
--> N_1\,\imbalance_{\model_1}(\hat w)^2\to_p 0 \qand
--> \frac1{N_1}\sum_{i=1}^n\overset{\neg}{W}_i g_{X_i}(\hat w_i)\to_p L^*. \]
--> \item[(ii)] \emph{Estimated conditional variance.} Suppose
--> \(g_x(w)=h_x(w)+v_0(x)w^2\) with \(h_x:\R_+\to[0,\infty]\) known and lower
--> semicontinuous and \(v_0(x)\ge v_{\min}>0\). Let \(\hat v_0\) be a random
--> variance estimator (for instance, from pilot or external data) satisfying \(\hat v_0(x)\ge v_{\min}\) and
--> \(\sup_{x\in\calX}\abs{\hat v_0(x)-v_0(x)}\to_p 0\), and set
--> \(\hat g_x(w)=h_x(w)+\hat v_0(x)w^2\). Then any plug-in minimizer
--> \(\hat w^{\mathrm{plug}}\) of~\eqref{eq:penalized-minimax-general} with
--> \(\hat g_{X_i}\) in place of \(g_{X_i}\) satisfies \[
--> N_1\,\imbalance_{\model_1}(\hat w^{\mathrm{plug}})^2\to_p 0 \qand
--> \frac1{N_1}\sum_{i=1}^n\overset{\neg}{W}_i g_{X_i}(\hat w_i^{\mathrm{plug}}) \to_p L^*. \] \end{enumerate}
/-- Minimizing the sample criterion attains the population envelope. With a
plug-in variance, the cost conclusion still evaluates weights at the true variance.
Conventions the print leaves implicit: the minimizer is a.e.-measurable (`meas`),
and `penalizedMinimizer` requires it to be zero when N₁ = 0. -/
theorem optimalWeighting (L : MemLp c.L 2 (T+C)) (joint : Measurable fun p : X × ℝ => c.g p.1 p.2)
    (dense : MatchingProgram.denseInflates (T+C) f)
    (z : StudyWeights Ω) (meas : ∀ n i, AEMeasurable (z n i) P) (nn : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω) :
    (∀ c₀ : ℝ, 0 < c₀ → (∀ᵐ x ∂C, ∀ w : ℝ, 0 ≤ w → ENNReal.ofReal (c₀*w^2) ≤ c.g x w) →
      D.study.penalizedMinimizer (tests f) (fun _ => cost c) z → D.Limits c z) ∧
    (∀ (h : X → ℝ → ℝ≥0∞) (v : X → ℝ) (vhat : (ℕ × Ω) → X → ℝ), c.g = costWithVariance h v →
      ∀ c₀ : ℝ, 0 < c₀ → (∀ x, c₀ ≤ v x) → (∀ p x, c₀ ≤ vhat p x) →
      Tendsto (uniformVarianceError v vhat) (CLT.inProbability P) (𝓝 0) →
      D.study.penalizedMinimizer (tests f) (fun p e => costWithVariance h (vhat p) (covariate e)) z →
      D.Limits c z) :=
  ⟨fun _ hp hc => D.general_known_cost c L joint
      (PublishedDischarged.completedProbabilityProjection X) dense hp hc z meas nn,
    fun h v vhat part _ hp lv lh lim =>
      D.estimated_variance_uniform c h v vhat part
        (D.supportingSlope c L joint (PublishedDischarged.completedProbabilityProjection X))
        dense hp lv lh lim z meas nn⟩
end NonconvexProgram

-- ---- \ref{rem:variance-knowledge} ----
--> \begin{remark}[Necessity of variance information under follow-up costs]
--> Unlike integer matching (Theorem~\ref{cor:integer-sbw}), where unweighted
--> squared weights attain the optimal variance without knowing \(v_0\), optimal
--> sparse follow-up weighting cannot be \(v_0\)-agnostic. Consider two worlds with
--> the same \((X,W)\) distribution having \(p=1/2\), \(\gamma(x)\equiv1\), and
--> follow-up cost \(\lambda=1\), so \(g(w)=1\{w>0\}+v_0 w^2\). In World~A
--> (\(v_0=1/4\)), the threshold is \(w_*=\sqrt{\lambda/v_0}=2>\gamma\) and the
--> optimal cost is \(g_A^{**}(1)=1\), attained by contacting half the controls
--> with weight \(w=2\) and setting \(w=0\) on the rest. In World~B (\(v_0=4\)),
--> the threshold is \(w_*=1/2<\gamma\) and the optimal cost is \(g_B^{**}(1)=5\),
--> attained by contacting every control with weight \(w\equiv1\). World~A's
--> optimal rule costs \(\tfrac12(1+4\cdot4)=8.5\) in World~B, whereas World~B's
--> optimal rule costs \(1+\tfrac14=1.25\) in World~A. Indeed, because
--> \(g_B(w)-5-8(w-1)=4(w-1)^2-1\{w=0\}\) is strictly positive for every \(w\ne1\),
--> any covariate-only weighting with mean~\(1\) that attains World~B's optimum~\(5\)
--> must satisfy \(w=1\) almost surely and hence incur cost~\(1.25>1\) in World~A;
--> no single covariate-only rule can attain both bounds simultaneously.
theorem varianceKnowledge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (w : Ω → ℝ) (hw : ∀ᵐ ω ∂P, 0 ≤ w ω)
    (iw : Integrable w P) (mean : (∫ ω, w ω ∂P) = 1)
    (ig : Integrable (fun ω => (followupCost 1 4 (w ω)).toReal) P)
    (opt : (∫ ω, (followupCost 1 4 (w ω)).toReal ∂P) = 5) :
    (∀ᵐ ω ∂P, w ω = 1) ∧ (∫ ω, (followupCost 1 (1/4) (w ω)).toReal ∂P) = 5/4 :=
  variance_agnostic_impossible P w hw iw mean ig opt

export GeneralRounding (variance_worlds)

-- ---- \ref{cor:special-cases} envelopes, chords and lower bounds direct; attainment and normality use uniform covers and weighted envelope moment ----
--> \begin{corollary}[Sparse follow-up, integer, and hybrid weighting]
--> Suppose the hypotheses of Lemma~\ref{lem:minimax-donsker} hold, that \(\model\)
--> is nonparametric (Definition~\ref{def:nonparametric}), and that \(v_0(x)\) is
--> bounded above and bounded away from zero. \begin{enumerate}
--> \item[(a)] \emph{Sparse follow-up weighting.} Let
--> \(g_x(w)=\lambda(x)\,1\{w>0\}+v_0(x)w^2\) on \(\R_+\), where \(\lambda(x)\ge0\)
--> is measurable and bounded above. Then its convex envelope is the Berhu (reverse Huber) cost \[ g_x^{**}(w)= \begin{cases}
--> 2\sqrt{\lambda(x)v_0(x)}\,w, & 0\le w\le w_*(x),\\ \lambda(x)+v_0(x)w^2, & w>w_*(x), \end{cases} \qwhere
--> w_*(x)=\sqrt{\frac{\lambda(x)}{v_0(x)}}. \]
/-- The three convex envelopes: Berhu for sparse follow-up, the interpolated
square for integer cost, and for the hybrid cost the secant to the first
positive contact followed by the integer envelope. The population hypotheses
of the corollary are not needed for these pointwise formulas. The integer and
hybrid geometry, and the attainment claims, are the readings that follow. -/
theorem roundingCosts {l c v w : ℝ} (price : 0 ≤ l) (fee : 0 ≤ c) (variance : 0 < v) (weight : 0 ≤ w) :
    costBiconjugate (followupCost l v) w =
      (if w ≤ Real.sqrt (l/v) then 2*Real.sqrt (l*v)*w else l+v*w^2) ∧
    costBiconjugate (integerCost v) w = v*(w^2+Int.fract w*(1-Int.fract w)) ∧
    costBiconjugate (hybridCost c v) w = hybridEnvelope c v w :=
  ⟨sparse_biconjugate_formula price variance weight,integer_biconjugate variance.le weight,
    hybrid_biconjugate fee variance weight⟩

export GeneralRounding (sparse_followup_rule observed_sparse_plugin measurable_observed_sparse_plugin hybridIndex_floor_ceil)
export ObservedProgram (integer_known_cost hybrid_known_cost)

--> The contact set is \(K_x=\{0\}\cup[w_*(x),\infty)\) (so when \(\lambda(x)=0\),
--> \(g_x=g_x^{**}=v_0(x)w^2\), \(K_x=\R_+\), and \(\Delta(x,\cdot)\equiv0\)). For
--> \(\lambda(x)>0\) and \(w\in(0,w_*(x))\), the supporting chord is \([0,w_*(x)]\)
--> with bounded jump \(\Delta(x,w)=w_*(x)\le\sup_x\sqrt{\lambda(x)/v_0(x)}<\infty\),
--> and the resulting selection probability at \(\gamma(x)\) is capped Neyman
--> sampling
--> \[
--> q^\star(x)=\min\!\left\{1,\ \gamma(x)\sqrt{\frac{v_0(x)}{\lambda(x)}}\right\}
--> \]
--> (taking \(q^\star(x)=1\) when \(\lambda(x)=0\)), assigning rescaled weight
--> \(\gamma(x)/q^\star(x)=w_*(x)\) to selected units on the chord (so no
--> \(1/q^\star\) blow-up occurs as \(\gamma(x)\to0\)).
/-- Sparse follow-up geometry at one covariate value, with fee l ≥ 0, variance
v > 0 and w_* = followupThreshold l v = √(l/v). Contacts are 0 and [w_*, ∞).
At zero fee the envelope is v w² and every nearest chord has zero length. With
a positive fee, every nearest chord at w ∈ (0, w_*) is [0, w_*], so its jump
is w_*, and its fractional coordinate is the capped Neyman probability; every
nearest chord has jump at most w_*. Rescaling by that probability sends the
weight to max(w, w_*), which is w_* on the chord. The finite supremum of w_*
over covariates and the zero-fee contact set are `sparseUniform`. The
attainment sentence that ends (a) is `sparseFollowup`. -/
theorem sparseChords {l v : ℝ} (fee : 0 ≤ l) (variance : 0 < v) :
    (∀ w : ℝ, 0 ≤ w → (Contact (followupCost l v) (costBiconjugate (followupCost l v)) w ↔
      w = 0 ∨ followupThreshold l v ≤ w)) ∧
    (l = 0 → (∀ w : ℝ, 0 ≤ w → costBiconjugate (followupCost l v) w = v*w^2) ∧
      ∀ (w : ℝ) (d : NearestChord (followupCost l v) (costBiconjugate (followupCost l v)) w), d.jump = 0) ∧
    (0 < l → ∀ w : ℝ, 0 < w → w < followupThreshold l v →
      ∀ d : NearestChord (followupCost l v) (costBiconjugate (followupCost l v)) w,
        d.lo = 0 ∧ d.hi = followupThreshold l v ∧ d.q = sparseFollowupProbability l v w) ∧
    (∀ (w : ℝ) (d : NearestChord (followupCost l v) (costBiconjugate (followupCost l v)) w),
      d.jump ≤ followupThreshold l v) ∧
    (∀ w : ℝ, sparseFollowupProbability l v w = if l = 0 then 1 else min 1 (w*Real.sqrt (v/l))) ∧
    ∀ w : ℝ, 0 ≤ w →
      let q := sparseFollowupProbability l v w
      q ∈ Icc (0:ℝ) 1 ∧ q*max w (followupThreshold l v) = w ∧
        q*(followupCost l v (max w (followupThreshold l v))).toReal = costBiconjugate (followupCost l v) w := by
  refine ⟨fun w hw => sparse_contact_iff fee variance hw, fun zero => ⟨fun w hw => ?_, fun w d => ?_⟩,
    fun pos w hw inside d => sparse_nearest_on_interior pos variance hw inside d,
    fun w d => sparse_nearest_jump_le fee variance d,
    fun w => sparseFollowupProbability_formula fee variance w, fun w hw => ?_⟩
  · subst zero
    rw [sparse_biconjugate_of_nonnegative_fee le_rfl variance hw, berhu_zero_fee hw]
  · subst zero
    obtain ⟨lo,hi,_⟩ := zero_fee_nearest variance d
    show d.hi - d.lo = 0
    rw [lo,hi,sub_self]
  · have rule := sparse_followup_rule fee variance hw
    rw [← sparse_biconjugate_of_nonnegative_fee fee variance hw] at rule
    exact rule

--> \(g_x=g_x^{**}=v_0(x)w^2\), \(K_x=\R_+\), and \(\Delta(x,\cdot)\equiv0\)).
--> with bounded jump \(\Delta(x,w)=w_*(x)\le\sup_x\sqrt{\lambda(x)/v_0(x)}<\infty\),
/-- Sparse follow-up at one covariate value with fee 0 ≤ l ≤ lmax and variance
v ≥ vmin > 0. Every nearest chord has jump at most w_* = √(l/v), and w_* is at
most √(lmax/vmin), a bound that does not depend on the covariate. At zero fee
the cost is v w² on the half-line and every nonnegative weight is a contact,
so K_x = ℝ₊; the envelope v w² and the zero jump are in `sparseChords`. -/
theorem sparseUniform {l v lmax vmin : ℝ} (fee : 0 ≤ l) (cap : l ≤ lmax) (pos : 0 < vmin)
    (low : vmin ≤ v) :
    (∀ (w : ℝ) (d : NearestChord (followupCost l v) (costBiconjugate (followupCost l v)) w),
      d.jump ≤ followupThreshold l v) ∧
    followupThreshold l v ≤ Real.sqrt (lmax/vmin) ∧
    (l = 0 → ∀ w : ℝ, 0 ≤ w → followupCost l v w = ENNReal.ofReal (v*w^2) ∧
      Contact (followupCost l v) (costBiconjugate (followupCost l v)) w) := by
  have variance := pos.trans_le low
  refine ⟨fun w d => sparse_nearest_jump_le fee variance d,
    followupThreshold_le_uniform fee cap pos low, ?_⟩
  rintro rfl w hw
  exact sparse_zero_fee_contact variance hw

--> Proposition~\ref{prop:sparse-followup}. Furthermore, when \(\hat v_0\) is known
--> or estimated on external or held-out pilot data independent of the evaluation
--> sample, the resulting sparse weights \(\hat w\) are infinitesimal with
--> negligible imbalance and conditional variance converging in probability to
--> \(V_{\mathrm{sparse}}^{\mathrm s}:=p^{-1}\E[Wv_1(X)+(1-W)v_0(X)\gamma(X)\max\{\gamma(X),w_*(X)\}]\),
--> so under the outcome-regression and noise conditions of
--> Theorem~\ref{cor:integer-sbw},
--> Proposition~\ref{proposition:clt-general} implies
--> \(N_1^{1/2}(\hat\psi^{\hat w}-\bar{\psi}_n)\rightsquigarrow N(0,V_{\mathrm{sparse}}^{\mathrm s})\),
--> and studentization by \(\hat V\) holds under the same weighted-\(L^2\) condition on \(\hat\mu\).
/-- The sparse minimizer ŵ of `sparseFollowup`(ii), with known variance or a
uniformly consistent estimate, under the regression and noise conditions of
`constrained`: m₀ = a·f_j lies in the model, E{Wv₁(X)} < ∞, the outcome noise
has conditional mean zero, variance v_W(X) and a positive variance floor, and
max_i E{ε_i²1{ε_i²≥M} | D} → 0 in probability (`SparseFollowup.Noise`). The
units ((W_i,X_i),ε_i) are independent; their noise laws may differ. The design
is iid, as in `sparseFollowup`. Write W_i - (1-W_i)ŵ_i for the signed weight
and W_i + (1-W_i)ŵ_i² for its square. The conclusions: each squared weight is
negligible against their sum; the root-n imbalance over 𝓜₁ vanishes; N₁ times
the conditional variance, (1/N₁)Σ{W_i+(1-W_i)ŵ_i²}v_{W_i}(X_i), tends to
V_sparse = (∫v₁ dT + ∫v₀θmax{θ,w_*} dC)/T(𝒳); N₁^{1/2}(ψ̂^ŵ - ψ̄_n) tends to
N(0, V_sparse); and when μ̂ is weighted-L² consistent, N₁V̂ tends to V_sparse and
(ψ̂^ŵ - ψ̄_n)/√V̂ to N(0,1). Here ψ̂^ŵ = (1/N₁)Σ(W_i - (1-W_i)ŵ_i)Y_i,
ψ̄_n = (1/N₁)ΣW_i{m₁(X_i)-m₀(X_i)} and V̂ = (1/N₁²)Σ{W_i+(1-W_i)ŵ_i²}(Y_i-μ̂_i)².
The distributional limits are indexed by sample size n+1, as in `AtFloor`.
Convention the print presupposes: ŵ is a measurable rule ζ applied to the
design, as in "conditioning on the design and pilot data keeps γ̂_i
measurable"; an estimate v̂₀ from independent pilot data enters with the pilot
held fixed. -/
theorem sparseNormality {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} {f : A → X → ℝ} (S : SparseFollowup X)
    (D : ObservedProgram T C P Z θ f) (dense : MatchingProgram.denseInflates (T+C) f)
    (ζ : (n : ℕ) → Fin n → (Fin n → X ⊕ X) → ℝ) (mζ : ∀ n i, Measurable (ζ n i))
    (optimal : D.study.penalizedMinimizer (ObservedProgram.tests f) (fun _ => S.observedCost)
        (SparseFollowup.ruleWeights Z ζ) ∨
      ∃ vhat : (ℕ × Ω) → X → ℝ, (∀ p x, S.vmin ≤ vhat p x) ∧
        Tendsto (uniformVarianceError S.variance vhat) (CLT.inProbability P) (𝓝 0) ∧
        D.study.penalizedMinimizer (ObservedProgram.tests f)
          (fun p e => followupCost (S.fee (covariate e)) (vhat p (covariate e))) (SparseFollowup.ruleWeights Z ζ))
    (m₁ m₀ v₁ : X → ℝ) (mm₁ : Measurable m₁) (mm₀ : Measurable m₀) (mv₁ : Measurable v₁)
    (iv₁ : Integrable v₁ T) (a : ℝ) (j : A) (regression : ∀ x, m₀ x = a*f j x)
    (R : SparseFollowup.Responses P Z v₁ S.variance) (noise : SparseFollowup.Noise R) :
    let w := SparseFollowup.ruleWeights Z ζ
    let V := S.sparseVariance T C θ v₁
    (∀ ε : ℝ, 0 < ε → ∀ᶠ p in CLT.inProbability P, ∀ i ∈ Finset.range p.1,
      SparseFollowup.squaredAt Z w p i ≤ ε*∑ k ∈ Finset.range p.1, SparseFollowup.squaredAt Z w p k) ∧
    Tendsto (fun p => Real.sqrt p.1*D.study.imbalance (ObservedProgram.tests f) w p) (CLT.inProbability P) (𝓝 0) ∧
    Tendsto (SparseFollowup.conditionalVariance Z S.variance v₁ w) (CLT.inProbability P) (𝓝 V) ∧
    TendstoInDistribution (fun n ω => SparseFollowup.scaledError m₁ m₀ R w (n+1,ω)) atTop id (fun _ => P)
      (gaussianReal 0 V.toNNReal) ∧
    ∀ μhat : StudyWeights Ω, (∀ n i, Measurable (μhat n i)) →
      Tendsto (SparseFollowup.fitRatio Z m₁ m₀ w μhat) (CLT.inProbability P) (𝓝 0) →
      Tendsto (fun p : ℕ × Ω => SparseFollowup.count Z (p.1+1,p.2)*
        SparseFollowup.varianceEstimate m₁ m₀ R w μhat (p.1+1,p.2)) (CLT.inProbability P) (𝓝 V) ∧
      CLT.NormalLimit P (fun n ω => (SparseFollowup.estimate m₁ m₀ R w (n+1,ω)-SparseFollowup.target Z m₁ m₀ (n+1,ω))/
        Real.sqrt (SparseFollowup.varianceEstimate m₁ m₀ R w μhat (n+1,ω))) := by
  have mz : ∀ n i, AEMeasurable (SparseFollowup.ruleWeights Z ζ n i) P := fun n i =>
    (SparseFollowup.measurable_ruleWeights (fun i => (D.iid.law i).measurable) ζ mζ n i).aemeasurable
  have limits : S.Limits D (SparseFollowup.ruleWeights Z ζ) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, 0 ≤ SparseFollowup.ruleWeights Z ζ n i ω := by
    rcases optimal with opt | ⟨vhat,low,consistent,opt⟩
    · have nn := SparseFollowup.minimizer_nonneg D ζ opt
      exact ⟨S.known_variance D dense _ mz (SparseFollowup.rule_nonneg ζ nn) opt, nn⟩
    · have nn := SparseFollowup.minimizer_nonneg D ζ opt
      exact ⟨S.estimated_variance D dense vhat low consistent _ mz (SparseFollowup.rule_nonneg ζ nn) opt, nn⟩
  exact SparseFollowup.normality S D dense ζ mζ limits.1 limits.2 m₁ m₀ v₁ mm₁ mm₀ mv₁ iv₁ a j regression R noise

--> Moreover, for a constant multiplier \(\lambda>0\), writing
--> \(g_{\lambda,x}(w)=\lambda\,1\{w>0\}+v_0(x)w^2\), the convex envelope satisfies \[
--> \frac{\partial}{\partial\lambda}g_{\lambda,x}^{**}(w)
--> =\min\!\left\{1,\ w\sqrt{\frac{v_0(x)}{\lambda}}\right\}\in[0,1]
--> \qquad\text{for all }x\in\calX,\ w\ge0,\ \lambda>0, \]
--> so \(\lambda\mapsto g_{\lambda,x}^{**}(w)\) is uniformly \(1\)-Lipschitz.
/-- For a positive constant multiplier l, the envelope's derivative in l is the
capped Neyman probability, which lies in [0, 1], and the envelope is 1-Lipschitz
in positive multipliers. -/
theorem sparseMultiplier {l v w : ℝ} (price : 0 < l) (variance : 0 < v) (weight : 0 ≤ w) :
    HasDerivAt (fun a => costBiconjugate (followupCost a v) w) (min 1 (w*Real.sqrt (v/l))) l ∧
    min 1 (w*Real.sqrt (v/l)) ∈ Icc (0:ℝ) 1 ∧
    ∀ a b : ℝ, 0 < a → 0 < b →
      |costBiconjugate (followupCost b v) w - costBiconjugate (followupCost a v) w| ≤ |b-a| := by
  refine ⟨?_, ?_, fun a b ha hb => ?_⟩
  · rw [← followupProbability_formula price variance w]
    exact (berhu_multiplier_deriv price variance weight).congr_of_eventuallyEq
      ((eventually_gt_nhds price).mono fun a ha => sparse_biconjugate_of_nonnegative_fee ha.le variance weight)
  · rw [← followupProbability_formula price variance w]
    exact followupProbability_mem price variance weight
  · rw [sparse_biconjugate_of_nonnegative_fee ha.le variance weight,
      sparse_biconjugate_of_nonnegative_fee hb.le variance weight]
    exact berhu_multiplier_lipschitz variance weight ha hb

--> Consequently, for any consistent plug-in multiplier \(\hat\lambda_n\to_p\lambda>0\)
--> (e.g., chosen to match a target follow-up budget), the contact/chord oracle
--> \(w\) of Lemma~\ref{thm:general-achievability} constructed with \(\hat\lambda_n\)
--> satisfies \(\imbalance_{\model_1}(w)=o_p(n^{-1/2})\), attains the optimal cost
--> \(\{(1-p)/p\}\E_0[g_{\lambda,X}^{**}(\gamma(X))]+o_p(1)\) under both
--> \(g_{\lambda}\) and \(g_{\hat\lambda_n}\), and contacts
--> \(\sum_{i:W_i=0}\min\{1,\,\hat\gamma_i\sqrt{v_0(X_i)/\hat\lambda_n}\}+O(1)\) controls.
/-- A consistent random price `price` for a constant multiplier l > 0 and a
variance v between positive bounds. There is a real pilot with the limits of the
paper's real-weight oracle and one binary rounding of its contact/chord
weights such that, with probability tending to one, the number of positive
weights differs from the sum of the fitted capped Neyman probabilities at the
estimated price by at most the published constant, root-n padded imbalance
tends to zero in probability, and normalized realized cost tends to the Berhu
benchmark at l under both the limiting and the estimated price. The chords are
built with the estimated price clipped to [l/2, 2l]; the clipped and unclipped
prices agree with probability tending to one. -/
theorem sparsePlugin {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (T C : Measure X) [IsFiniteMeasure T] [IsFiniteMeasure C]
    (P : Measure Ω) (Z : ℕ → Ω → X ⊕ X) (iid : IIDSample P (observedLaw T C) Z)
    (θ : X → ℝ) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x) (sq : MemLp θ 2 (T+C))
    (law : T = oddsLaw C θ) (hp : 0 < T.real Set.univ)
    (f : A → X → ℝ) (S : EntropyModel (T+C) θ f)
    (v : X → ℝ) (mv : Measurable v) (l vmin vmax : ℝ) (hl : 0 < l) (hmin : 0 < vmin)
    (lo : ∀ x, vmin ≤ v x) (hi : ∀ x, v x ≤ vmax)
    (price : ℕ × Ω → ℝ) (est : Tendsto price (CLT.inProbability P) (𝓝 l)) :
    ∃ (pilot : RealPilot P Z θ (padded f)) (B : (p : ℕ × Ω) → Fin p.1 → Bool),
      PluginAttains pilot price l vmin vmax v hl hmin lo nn B
        (combinedConstant PublishedDischarged.partialColorConst 2)
        ((∫ x, berhu l (v x) (θ x) ∂C)/T.real Set.univ) :=
  observed_sparse_plugin T C P Z iid θ mθ nn sq law hp f S
    (PublishedDischarged.publishedRounding P (observedLaw T C) Z A) v mv l vmin vmax hl hmin lo hi price est

--> \item[(b)] \emph{Integer weighting.} Let \(g_x(w)=v_0(x)w^2\) for
--> \(w\in\Z_+\) and \(+\infty\) otherwise. Then \(K_x=\Z_+\),
--> \(g_x^{**}(w)=v_0(x)[w^2+r(w)\{1-r(w)\}]\) with \(r(w)=w-\floor{w}\), and
--> \(\Delta(x,w)\equiv1\) on \(\R_+\setminus\Z_+\).
/-- Integer cost at one covariate value with variance v ≥ 0. The contacts are
the nonnegative integers, the envelope interpolates adjacent squares, and every
nearest chord at a non-integer weight has jump one. -/
theorem integerChords {v : ℝ} (variance : 0 ≤ v) :
    (∀ w : ℝ, 0 ≤ w → (Contact (integerCost v) (costBiconjugate (integerCost v)) w ↔ ∃ k : ℕ, w = k)) ∧
    (∀ w : ℝ, 0 ≤ w → costBiconjugate (integerCost v) w = v*(w^2+Int.fract w*(1-Int.fract w))) ∧
    ∀ w : ℝ, 0 ≤ w → (¬ ∃ k : ℕ, w = k) →
      ∀ d : NearestChord (integerCost v) (costBiconjugate (integerCost v)) w, d.jump = 1 := by
  have K (u : ℝ) (hu : 0 ≤ u) :
      Contact (integerCost v) (costBiconjugate (integerCost v)) u ↔ ∃ k : ℕ, u = k := by
    have h := integer_contact_iff (w:=u) variance
    simp only [Contact, integerEnvelope] at h ⊢
    rw [integer_biconjugate variance hu]
    exact h
  refine ⟨K, fun w hw => integer_biconjugate variance hw, fun w hw off d => ?_⟩
  have strict := d.off_contact (fun h => off ((K w hw).1 h))
  obtain ⟨k,hk⟩ := (K d.lo d.left_contact.1).1 d.left_contact
  obtain ⟨j,hj⟩ := (K d.hi d.right_contact.1).1 d.right_contact
  have up : d.jump ≤ 1 := (integerCase variance le_rfl).canonical_jump d
  have lt : (k:ℝ) < j := by rw [← hk, ← hj]; exact strict.1.trans strict.2.1
  have kj : k + 1 ≤ j := Nat.add_one_le_iff.mpr (by exact_mod_cast lt)
  have step : (k:ℝ) + 1 ≤ j := by exact_mod_cast kj
  have width : d.jump = d.hi - d.lo := rfl
  apply le_antisymm up
  rw [width, hk, hj]
  linarith

--> Proposition~\ref{prop:general-lower-bound} recovers the control-variance component of \(V_{\mathrm{match}}^{\mathrm s}\) in~\eqref{eq:integer-variance},
/-- The convex-envelope lower bound for the integer cost g_x(w) = v₀(x)w², read on
the matching sample of `integerVariance` with v₀ bounded away from zero. `S.oddsStudy`
views that sample as an odds study (treatment W, odds γ(X), covariate σ-algebra of X),
and `S.integerTest` is the supporting slope v₀(X)(2⌊γ(X)⌋+1). The matching floor
`ATT.benchmark S` = V_match^s is the treated term E[W v₁(X)]/p plus the envelope
benchmark, which equals the control term E[(1-W){γ² + r(1-r)}v₀(X)]/p, and
`convexEnvelopeLowerBound` gives that control term as a lower bound for every
weakly regular (relative to Γ̂) nonnegative weight sequence on the sample. -/
theorem integerVarianceComponent {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ATT.Population X} (S : ATT.Sample Ω X P M)
    {vmin : ℝ} (hv : 0 < vmin) (low : ∀ x, vmin ≤ M.v₀ x) :
    ATT.benchmark S = (∫ ω, ATT.w (S.Z 0 ω)*M.v₁ (S.Z 0 ω).2 ∂P)/(∫ ω, ATT.w (S.Z 0 ω) ∂P) +
      S.oddsStudy.benchmark (fun a => integerCost (M.v₀ a.2)) ∧
    S.oddsStudy.benchmark (fun a => integerCost (M.v₀ a.2)) =
      (∫ ω, (1-ATT.w (S.Z 0 ω))*((M.odds (S.Z 0 ω).2^2+Int.fract (M.odds (S.Z 0 ω).2)*
        (1-Int.fract (M.odds (S.Z 0 ω).2)))*M.v₀ (S.Z 0 ω).2) ∂P)/(∫ ω, ATT.w (S.Z 0 ω) ∂P) ∧
    ∀ z : ℕ → ℕ → Ω → ℝ, (∀ n i, AEMeasurable (z n i) P) → (∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω) →
      S.oddsStudy.relWeak z →
      ENNReal.ofReal (S.oddsStudy.benchmark (fun a => integerCost (M.v₀ a.2))) ≤ liminf (fun n =>
        ∫⁻ ω, sampleCost (fun a => integerCost (M.v₀ a.2)) ATT.w (fun i => S.Z i ω)
          (fun i => z n i ω) n ∂P) atTop :=
  ⟨S.benchmark_split, S.integer_benchmark_formula, S.integer_lower_relative hv low⟩

export GeneralRounding (integer_lower)

section SpecialCases
variable {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} {f : A → X → ℝ}
    (D : ObservedProgram T C P Z θ f)
open ObservedProgram

--> Theorem~\ref{thm:penalized-minimax} shows that \(v_0\)-weighted penalized integer balancing attains \(\imbalance_{\model_1}(\hat w)=o_p(n^{-1/2})\) and control variance converging in probability to that bound.
/-- Every a.e.-measurable, a.e.-nonnegative minimizer of the v-weighted
penalized integer program (zero when N₁ = 0, as in `thm:penalized-minimax`)
has root-n imbalance tending to zero and normalized control variance tending
to the integer-envelope benchmark. The export `integer_lower` gives the same
benchmark as the envelope lower bound in this observed-data setup.
`integerVarianceComponent` shows, on a matching sample, that the same envelope
benchmark is the control component of the matching variance floor. -/
theorem integerAttainment (v : X → ℝ) {vmin vmax : ℝ} (mv : Measurable v) (pos : 0 < vmin)
    (low : ∀ x, vmin ≤ v x) (high : ∀ x, v x ≤ vmax)
    (dense : MatchingProgram.denseInflates (T+C) f) (z : StudyWeights Ω)
    (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω)
    (optimal : D.study.penalizedMinimizer (tests f) (fun _ e => integerCost (v (covariate e))) z) :
    D.ExplicitLimits (fun x => integerCost (v x))
      (fun x => v x*((θ x)^2+Int.fract (θ x)*(1-Int.fract (θ x)))) z :=
  D.integer_known_cost v mv pos low high dense z mz pz optimal
end SpecialCases

--> \item[(c)] \emph{Hybrid integer and follow-up cost.} Let
--> \(g_x(w)=c(x)\,1\{w>0\}+v_0(x)w^2\) for \(w\in\Z_+\) and \(+\infty\) otherwise, with \(c(x)\ge0\) bounded above. Let
--> \(k_*(x)=\min\argmin_{k\in\Z_{\ge1}}\{c(x)/k+v_0(x)k\}\), which satisfies
--> \(k_*(x)\in\{\max(1,\floor{\sqrt{c(x)/v_0(x)}}),\,\max(1,\ceil{\sqrt{c(x)/v_0(x)}})\}\).
--> Then \(K_x=\{0\}\cup\{k\in\Z:k\ge k_*(x)\}\)
--> with bounded chord jump \(\Delta(x,w)\le\sup_x k_*(x)<\infty\).
/-- Hybrid cost at one covariate value with fee c ≥ 0 and variance v > 0.
`hybridIndex c v` is the least positive integer minimizing c/k + vk, and it is
the floor or the ceiling of max 1 √(c/v), which is max(1,⌊√(c/v)⌋) or
max(1,⌈√(c/v)⌉). Contacts are 0 and the integers from k_* on. Every nearest
chord has jump at most k_*, and k_* is bounded uniformly when c is bounded
above and v away from zero. That the chords are [0,k_*] and then unit
intervals is `hybridNearestChords`. -/
theorem hybridChords {c v : ℝ} (fee : 0 ≤ c) (variance : 0 < v) :
    (1 ≤ hybridIndex c v ∧
      (∀ j : ℕ, 1 ≤ j → hybridSecant c v (hybridIndex c v) ≤ hybridSecant c v j) ∧
      ∀ j : ℕ, 1 ≤ j → j < hybridIndex c v → hybridSecant c v (hybridIndex c v) < hybridSecant c v j) ∧
    (hybridIndex c v = ⌊max 1 (Real.sqrt (c/v))⌋₊ ∨ hybridIndex c v = ⌈max 1 (Real.sqrt (c/v))⌉₊) ∧
    (∀ w : ℝ, 0 ≤ w → (Contact (hybridCost c v) (costBiconjugate (hybridCost c v)) w ↔
      w = 0 ∨ ∃ j : ℕ, hybridIndex c v ≤ j ∧ w = j)) ∧
    (∀ (w : ℝ) (d : NearestChord (hybridCost c v) (costBiconjugate (hybridCost c v)) w),
      d.jump ≤ hybridIndex c v) ∧
    ∀ cmax vmin : ℝ, c ≤ cmax → 0 < vmin → vmin ≤ v →
      hybridIndex c v ≤ ⌈max 1 (Real.sqrt (cmax/vmin))⌉₊ := by
  have contact (u : ℝ) (h : Contact (hybridCost c v) (hybridEnvelope c v) u) :
      Contact (hybridCost c v) (costBiconjugate (hybridCost c v)) u := by
    simpa only [Contact, hybrid_biconjugate fee variance h.1] using h
  refine ⟨⟨(hybridIndex_cross c variance).1, hybridIndex_argmin (c:=c) variance⟩,
    hybridIndex_floor_ceil fee variance, fun u hu => ?_, fun w d => ?_,
    fun cmax vmin hc hv low => hybridIndex_uniform fee variance hc hv low⟩
  · have h := hybrid_contact_iff (w:=u) fee variance
    simp only [Contact] at h ⊢
    rw [hybrid_biconjugate fee variance hu]
    exact h
  · let z := hybridChord fee variance (d.left_contact.1.trans d.lo_le)
    have edgeL : z.lo ≤ w := by
      linarith only [z.mean_weight, mul_nonneg z.probability.1 (sub_nonneg.mpr z.ordered)]
    have edgeR : w ≤ z.hi := by
      linarith only [z.mean_weight, mul_nonneg (sub_nonneg.mpr z.probability.2) (sub_nonneg.mpr z.ordered)]
    exact (sub_le_sub (d.nearest_right _ (contact _ z.right_contact) edgeR)
      (d.nearest_left _ (contact _ z.left_contact) edgeL)).trans (hybridChord_jump fee variance _)

--> the first supporting chord is \([0,k_*(x)]\) and all subsequent chords are unit intervals \([k,k+1]\) for \(k\ge k_*(x)\),
/-- Hybrid nearest chords at one covariate value with fee c ≥ 0 and variance
v > 0, with k_* = `hybridIndex c v`. Every nearest chord at w ∈ (0, k_*) is
[0, k_*]. At a non-integer w > k_*, every nearest chord is the unit interval
[⌊w⌋, ⌊w⌋+1], and ⌊w⌋ ≥ k_*. At contacts the chord has zero length. -/
theorem hybridNearestChords {c v : ℝ} (fee : 0 ≤ c) (variance : 0 < v) :
    (∀ w : ℝ, 0 < w → w < hybridIndex c v →
      ∀ d : NearestChord (hybridCost c v) (costBiconjugate (hybridCost c v)) w,
        d.lo = 0 ∧ d.hi = hybridIndex c v) ∧
    (∀ w : ℝ, (hybridIndex c v : ℝ) ≤ w → (¬ ∃ j : ℕ, w = j) →
      ∀ d : NearestChord (hybridCost c v) (costBiconjugate (hybridCost c v)) w,
        hybridIndex c v ≤ ⌊w⌋₊ ∧ d.lo = ⌊w⌋₊ ∧ d.hi = ⌊w⌋₊ + 1) :=
  hybrid_nearest fee variance

--> Proposition~\ref{prop:general-lower-bound} and Theorem~\ref{thm:penalized-minimax} again apply directly.
/-- The lower-bound half for the hybrid cost: every weakly regular (relative to Γ̂)
nonnegative control-weight sequence under the observed iid law has liminf expected
hybrid cost at least the hybrid-envelope benchmark, the same benchmark that
`hybridAttainment` attains. -/
theorem hybridLower {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} (S : SparseFollowup X)
    (iid : IIDSample P (observedLaw T C) Z) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x)
    (law : T = oddsLaw C θ) (sq : MemLp θ 2 (T+C)) (hp : 0 < T.real univ)
    (z : ℕ → ℕ → Ω → ℝ) (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω)
    (weak : RelativeCovariateWeakRegular P (T+C) Z z) :
    ENNReal.ofReal ((∫ x, hybridEnvelope (S.fee x) (S.variance x) (θ x) ∂C)/T.real univ) ≤
      liminf (fun n => ∫⁻ ω, sampleCost (fun e => hybridCost (S.fee (covariate e)) (S.variance (covariate e)))
        treated (fun i => Z i ω) (fun i => z n i ω) n ∂P) atTop :=
  hybrid_lower_relative S iid mθ nn law sq hp z mz pz weak

section SpecialCases
variable {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ} {f : A → X → ℝ}
    (D : ObservedProgram T C P Z θ f)
open ObservedProgram

--> Theorem~\ref{thm:penalized-minimax} again apply directly.
/-- Every a.e.-measurable, a.e.-nonnegative minimizer of the penalized hybrid
program (zero when N₁ = 0) has root-n imbalance tending to zero and normalized
true cost tending to the hybrid-envelope benchmark. The lower-bound half of
the sentence is `hybridLower`. -/
theorem hybridAttainment (S : SparseFollowup X) (dense : MatchingProgram.denseInflates (T+C) f)
    (z : StudyWeights Ω) (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω)
    (optimal : D.study.penalizedMinimizer (tests f)
      (fun _ e => hybridCost (S.fee (covariate e)) (S.variance (covariate e))) z) :
    D.ExplicitLimits (fun x => hybridCost (S.fee x) (S.variance x))
      (fun x => hybridEnvelope (S.fee x) (S.variance x) (θ x)) z :=
  D.hybrid_known_cost S dense z mz pz optimal
end SpecialCases

-- ---- \ref{cor:fixed-budget-lower-bound} ----
--> \begin{corollary}[Fixed-budget control-variance lower bound]
--> \label{cor:fixed-budget-lower-bound}
--> Assume the conditions of Proposition~\ref{prop:sparse-followup-floor} on \(v_0\)
--> (namely \(0<v_{\min}\le v_0(x)\le v_{\max}<\infty\)), \(\gamma\in L^2(P)\),
--> and \(p>0\). Let \(\tilde w\) be a weakly regular sequence of nonnegative
--> \(\mathcal D\)-measurable control weights satisfying
--> \(\limsup_{n\to\infty}\E\{N_1^{-1}\sum_{i=1}^n\overset{\neg}{W}_i 1(\tilde w_i>0)\}\le\kappa\)
--> for a finite constant \(\kappa\ge0\). Then for every constant \(\lambda\ge0\),
--> \[
--> \liminf_{n\to\infty}\E\left\{\frac1{N_1}\sum_{i=1}^n\overset{\neg}{W}_i v_0(X_i)\tilde w_i^2\right\}
--> \ge\frac{1-p}{p}\,\E_0\bigl\{g_X^{**}(\gamma(X))\bigr\}-\lambda\kappa,
--> \]
--> where \(g_x^{**}\) is the Berhu convex envelope~\eqref{eq:berhu-envelope} of
--> \(g_x(w)=\lambda\,1\{w>0\}+v_0(x)w^2\).
--> \end{corollary}
/-- Fixed-budget control-variance lower bound under weak regularity relative to Γ̂.
For every constant contact fee λ ≥ 0, liminf E{N₁⁻¹ΣW̄_i v₀(X_i)w_i²} ≥ B_λ − λκ,
where B_λ is the Berhu benchmark of `prop:sparse-followup-floor` with fee λ. -/
theorem fixedBudgetLowerBound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {T C : Measure X} [IsFiniteMeasure T] [IsFiniteMeasure C] {P : Measure Ω}
    {Z : ℕ → Ω → X ⊕ X} {θ : X → ℝ}
    (v : X → ℝ) {vmin vmax : ℝ} (mv : Measurable v) (pos : 0 < vmin)
    (low : ∀ x, vmin ≤ v x) (high : ∀ x, v x ≤ vmax)
    (iid : IIDSample P (observedLaw T C) Z) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x)
    (law : T = oddsLaw C θ) (sq : MemLp θ 2 (T+C)) (hp : 0 < T.real univ)
    (z : StudyWeights Ω) (mz : ∀ n i, AEMeasurable (z n i) P) (pz : ∀ n i, ∀ᵐ ω ∂P, 0 ≤ z n i ω)
    (weak : RelativeCovariateWeakRegular P (T+C) Z z)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (contacts : limsup (fun n => ∫⁻ ω, sampleCost (fun _ u => if 0 < u then 1 else 0) treated
      (fun i => Z i ω) (fun i => z n i ω) n ∂P) atTop ≤ ENNReal.ofReal κ) :
    ∀ fee : ℝ, 0 ≤ fee →
      ENNReal.ofReal ((∫ x, berhu fee (v x) (θ x) ∂C)/T.real univ - fee*κ) ≤
        liminf (fun n => ∫⁻ ω, sampleCost (fun e u => ENNReal.ofReal (v (covariate e)*u^2)) treated
          (fun i => Z i ω) (fun i => z n i ω) n ∂P) atTop :=
  fixed_budget_lower v mv pos low high iid mθ nn law sq hp z mz pz weak hκ contacts

-- ---- \ref{lem:minimax-donsker} for pointwise measurable classes with uniform covers under all probability laws and measurable minimizers ----
-- Lean retains cover, iN and iF as explicit hypotheses.
--> Suppose overlap holds and \(\gamma\in L^2(P)\). Let \(\model\) be pointwise
--> measurable and uniformly bounded. Suppose \(\model\) and \(A\model\) are
--> Donsker, where \(A=W-(1-W)\gamma(X)\). There are nonnegative real weights,
--> \(\hat\gamma_i\), exactly normalized on samples with both arms present, with
--> \[
--> \E\bigl\{n\,\imbalance_{\model}(\hgamma)^2\bigr\}\to0
--> \qand
--> \E\biggl\{\frac1{N_1}\sum_i\overset{\neg}{W}_i(\hgamma_i-\gamma_i)^2\biggr\}\to0.
--> \]
--> If \(\gamma\) belongs to the closed linear span of \(\model\cup\{1\}\) in
--> \(L^2(P_{X\mid W=0})\), the normalized quadratic minimax weights satisfy both
--> limits. These minimize \(n\imbalance_{\model}(z)^2+
--> N_1^{-1}\sum_i\overset{\neg}{W}_iz_i^2\) over nonnegative, exactly normalized weights.
theorem minimax_donsker {X A Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (T C : Measure X) [IsFiniteMeasure T] [IsFiniteMeasure C]
    (θ : X → ℝ) (mθ : Measurable θ) (nn : ∀ x, 0 ≤ θ x) (law : T = oddsLaw C θ)
    (hp : 0 < T.real univ) (sq : MemLp θ 2 (T+C))
    (P : Measure Ω) (Z : ℕ → Ω → X ⊕ X) (iid : IIDSample P (observedLaw T C) Z)
    {B : ℝ} (hB : 0 ≤ B)
    (f : A → X → ℝ) (F : X → ℝ) (N : ℝ → ℕ) (pm : PointwiseMeasurableClass f)
    (mF : Measurable F) (bf : ∀ a x, |f a x| ≤ B) (env : ∀ a x, |f a x| ≤ F x)
    (cover : ∀ (Q : Measure X) [IsProbabilityMeasure Q], Integrable (fun x => (F x)^2) Q →
      ∀ u : ℝ, 0 < u → u ≤ 1 → HasNet (fun a b => ∫ x, (f a x-f b x)^2 ∂Q)
        (u^2*(∫ x, (F x)^2 ∂Q)) (N u))
    (iN : IntegrableOn (fun u => Real.sqrt (Real.log (N u))) (Ioc (0:ℝ) 1))
    (iF : Integrable (fun x => (1+θ x)*(F x)^2) (T+C)) :
    (∃ w : (n : ℕ) → Ω → Fin n → ℝ, BasedOnDesign Z w ∧ (∀ n, Measurable (w n)) ∧
      (∀ n ω, _root_.BalancingAct.Minimax.feasible (fun i : Fin n => Z i ω) (w n ω)) ∧ ExpectedOracleLimits P Z θ f w) ∧
    (modelClosedSpan T C θ f (control_mass_positive T C θ law hp) sq pm.1 bf →
      ∀ z, IsQuadraticMinimizer θ f Z z → ExpectedOracleLimits P Z θ f z) :=
  _root_.BalancingAct.Minimax.minimax_donsker T C θ mθ nn law hp sq P Z iid hB
    (PublishedDischarged.donskerInputs P (observedLaw T C) Z A) f F N pm mF bf
    env cover iN iF

-- ---- \ref{lem:donsker-quadratic-offset} ----
--> Let \(\calH\) be a uniformly bounded pointwise measurable class of functions of \(X\)
--> containing zero. If \(A\calH\) and \(D\calH\) are \(\P\)-Donsker, then
--> \[
--> \begin{aligned}
--> &\E(n\widehat\Xi_n^2)\to0\\
--> &\qwhere \widehat\Xi_n=\sup_{h\in\calH}\Pn\{Ah-(Dh)^2/2\}.
--> \end{aligned}
--> \]
--> \end{lemma}
theorem quadratic_offset_expected {E X I Ω : Type*} [MeasurableSpace E] [MeasurableSpace X]
    [MeasurableSpace Ω] [Nonempty I] (P : Measure Ω) (Q : Measure E) (Z : ℕ → Ω → E)
    (iid : IIDSample P Q Z)
    (x : E → X) (mx : Measurable x) (A D : E → ℝ) (mA : Measurable A) (mD : Measurable D)
    (iA : MemLp A 3 Q) (iD : MemLp D 2 Q)
    (ac : Empirical.varianceLaw Q x A ≪ Empirical.varianceLaw Q x D)
    (H : I → X → ℝ) (pm : PointwiseMeasurableClass H) (zero : I) (hz : ∀ x, H zero x=0)
    (M : ℝ) (bound : ∀ i x, |H i x| ≤ M)
    (mean : ∀ i, (∫ z, A z*H i (x z) ∂Q) = 0)
    (dA : Empirical.Donsker P Q Z (fun i z => A z*H i (x z)))
    (dD : Empirical.Donsker P Q Z (fun i z => D z*H i (x z))) :
    Tendsto (fun n : ℕ => ∫ ω, (n:ℝ)*
      ((⨆ i, Empirical.sampleOffset x A D H (fun j : Fin n => Z j ω) i)/(n:ℝ))^2 ∂P) atTop (𝓝 0) :=
  _root_.BalancingAct.Empirical.quadratic_offset_expected P Q Z iid
    (PublishedDischarged.squaresGC P Q Z) (PublishedDischarged.thirdMoment P Q Z) x mx A D mA mD iA iD ac
    H pm zero hz M bound mean dA dD

-- ---- \ref{lem:real-control-normalization} for measurable preliminary weights based on the design ----
--> When both arms are present, rescale \(v\) to total \(N_1\), using equal
--> weights \(N_1/N_0\) if the control total is zero. On samples with an empty arm
--> use zero weights. The resulting control weights \(w\) are exactly normalized
--> when both arms are present and satisfy
--> \[
--> \begin{aligned}
--> &\E\{n\imbalance_{\model}(w)^2\}\to0 \qand \E\{C(w-\gamma)\}\to0\\
--> &\qwhere C(z)=N_1^{-1}\sum_{i:W_i=0}z_i^2 \qand
-->  \imbalance_{\model}(z)=\frac{n}{N_1}\sup_{m\in\model}
-->  \big|\Pn[\{W-(1-W)z\}m]\big|.
--> \end{aligned}
--> \]
--> \end{lemma}
theorem real_control_normalization {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Nonempty I] (P : Measure Ω) (Q : Measure (X ⊕ X))
    (Z : ℕ → Ω → X ⊕ X) (iid : IIDSample P Q Z) (θ : X → ℝ) (mθ : Measurable θ)
    (sq : MemLp (controlOdds θ) 2 Q) (f : I → X → ℝ) (pm : PointwiseMeasurableClass f)
    {p B : ℝ} (hp : 0<p) (mean : (∫ z, treated z ∂Q)=p) (hB : 0≤B) (bf : ∀ i x, |f i x| ≤ B)
    (v : (n : ℕ) → (Fin n → X ⊕ X) → Fin n → ℝ) (mv : ∀ n, Measurable (v n))
    (nn : ∀ n y j, 0 ≤ v n y j) (support : ∀ n y j, treated (y j)=1 → v n y j=0)
    (d b : ℕ → Ω → ℝ) (hd : RealNormalization.MeanZero P (fun n ω => (n:ℝ)*d n ω^2))
    (hb : RealNormalization.MeanZero P b)
    (gap : ∀ n ω, let y := fun j : Fin n => Z j ω
      |RealNormalization.total y/n-(∑ j,v n y j)/n| ≤ d n ω)
    (raw : ∀ n ω i, let y := fun j : Fin n => Z j ω
      |∑ j,(treated (y j)-v n y j)*f i (covariate (y j))|/(n:ℝ) ≤ d n ω)
    (err : ∀ n ω, let y := fun j : Fin n => Z j ω
      (∑ j,(v n y j-controlOdds θ (y j))^2)/(n:ℝ) ≤ b n ω) :
    let w := fun n ω => let y := fun j : Fin n => Z j ω; RealNormalization.normalized y (v n y)
    let t := studyDesign θ f Z
    BasedOnDesign Z w ∧ (∀ n, Measurable (w n)) ∧
      (∀ n ω, _root_.BalancingAct.Minimax.feasible (fun j : Fin n => Z j ω) (w n ω)) ∧
      (∀ n, MemLp (fun ω => (t n ω).imbalance (w n ω)) 2 P) ∧
      (∀ n, Integrable (fun ω => (t n ω).cost (w n ω-(t n ω).oddsMass)) P) ∧
      Tendsto (fun n : ℕ => ∫ ω, (n:ℝ)*((t n ω).imbalance (w n ω))^2 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, (t n ω).cost (w n ω-(t n ω).oddsMass) ∂P) atTop (𝓝 0) :=
  _root_.BalancingAct.RealNormalization.real_control_normalization P Q Z iid θ mθ sq f pm hp mean
    hB bf v mv nn support d b hd hb gap raw err

-- ---- \ref{cor:donsker-sample-correction} ----
--> Almost surely, the criterion
--> \(\Pn(u^2)/2+\sup_{h\in\calH}\Pn\{(A-Du)h\}\) has a unique minimizer \(u\)
--> satisfying
--> \[
--> \begin{aligned}
--> &|u_i|\le D_i\quad\text{for every }i,
--> \qquad
--> \sup_{h\in\calH}\Pn\{(A-Du)h\}\le\widehat\Xi_n,
--> \qand
--> \Pn(u^2)\le2\widehat\Xi_n\\
--> &\qwhere
--> \widehat\Xi_n=\sup_{h\in\calH}\Pn\{Ah-(Dh)^2/2\}.
--> \end{aligned}
--> \]
--> The minimizer has a measurable version.
theorem unique_model_correction {n : ℕ} {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (f : I → X → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (bf : ∀ i x, |f i x| ≤ B) (pm : PointwiseMeasurableClass f)
    (x : Fin n → Ω → X) (mx : ∀ j, Measurable (x j))
    (A D : Ω → RealCorrection.Row n) (mA : Measurable A) (mD : Measurable D) :
    ∃ u : Ω → RealCorrection.Row n, Measurable u ∧ ∀ ω,
      let K := RealCorrection.evaluations f B (fun j => x j ω)
      let L := RealCorrection.objective (A ω) (D ω) K
      let ξ := sSup (RealCorrection.offset (A ω) (D ω) '' K)
      L (u ω) = ξ ∧
      (∀ j, |u ω j| ≤ |D ω j|) ∧
      sSup (RealCorrection.linearScore (A ω) (D ω) (u ω) '' K) ≤ ξ ∧
      (∑ j, (u ω j)^2) ≤ 2*ξ ∧
      ∀ v, IsMinOn L univ v ↔ v = u ω :=
  _root_.BalancingAct.RealCorrection.unique_model_correction f B hB bf pm x mx A D mA mD

-- ---- \ref{cor:donsker-weighted-model} ----
--> Let \(\model\) be pointwise measurable with finite uniform entropy integral
--> for an envelope \(F\), and let \(B>0\). If \(a\) is a measurable function of
--> an observation with \(\E\{a^2(1+F/B)^2\}<\infty\), then \(a\calH\) is
--> pointwise measurable and \(\P\)-Donsker, where
--> \(\calH=\operatorname{absconv}(\{1\}\cup\model/B)\).
theorem weighted_model {E X Ω I : Type*} [MeasurableSpace E] [MeasurableSpace X]
    [MeasurableSpace Ω] [Nonempty I] (P : Measure Ω) (Q : Measure E) (Z : ℕ → Ω → E)
    (iid : IIDSample P Q Z) (f : I → X → ℝ) (F : X → ℝ)
    (N : ℝ → ℕ) (pm : PointwiseMeasurableClass f) (mF : Measurable F)
    (en : ∀ i x, |f i x| ≤ F x) (cov : FiniteCovers f F N)
    (iN : IntegrableOn (entropyDensity N) (Ioc 0 1)) (B : ℝ) (hB : 0 < B)
    (x : E → X) (mx : Measurable x) (a : E → ℝ) (ma : Measurable a)
    (env : MemLp (fun z => |a z| *(1+F (x z)/B)) 2 Q) :
    PointwiseMeasurableClass (fun t z => a z*WeightedModel.hull (WeightedModel.atom f B) t (x z)) ∧
    Empirical.Donsker P Q Z (fun t z => a z*WeightedModel.hull (WeightedModel.atom f B) t (x z)) :=
  _root_.BalancingAct.Empirical.weighted_model P Q Z iid
    (PublishedDischarged.uniformEntropyRule P Q Z) (PublishedDischarged.symmetricHullRule P Q Z)
    f F N pm mF en cov iN B hB x mx a
    ma env

end BalancingAct.MainStatements

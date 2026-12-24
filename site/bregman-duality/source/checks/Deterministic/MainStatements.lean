import Deterministic.PaperNotation
import Deterministic.RieszNotation

/-! # The deterministic behavior of balancing weights

S is the space of tests, ρ the seminorm, q the projection onto the quotient by
its kernel. The sample and population evaluate the same tests. The measures
are P̂ and P. Write ζ for the scaled penalty ζ_η and χStar for the conjugate χ*.
Each i indexes a distinct sample point with its empirical mass. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace BalancingWeights.Deterministic.Paper
open Sample

section Representer
-- ---- \ref{prop:riesz-existence} ----
-- > \begin{proposition}[Existence of the Riesz representer]
-- > \label{prop:riesz-existence}
-- > Let $1 \le p \le \infty$ with conjugate exponent $p' \in [1, \infty]$ satisfying $1/p + 1/p' = 1$, and suppose $\P\psiZ$ is $L_p$-differentiable at $m$ on $\mathcal{H}$. If $p = \infty$, suppose in addition that $\mathcal{H} \cap L_\infty(\P)$ is closed in $L_\infty(\P)$ under bounded $\P$-almost-sure limits. Then there exists a \emph{Riesz representer} $\griesz \in L_{p'}(\P)$ of $\P\dpsiZ$ on $\mathcal{H}$ such that
-- > \begin{equation}\label{eq:riesz-rep}
-- > \P\dpsiZ(h) = \P \griesz(Z) h(Z)
-- > \qqtext{for all} h \in \mathcal{H} \cap L_p(\P).
-- > \end{equation}
-- > Furthermore, if $p = 2$ and $\mathcal{H} \cap L_2(\P)$ is closed in $L_2(\P)$, there is a unique such $\griesz \in \mathcal{H} \cap L_2(\P)$.
-- > \end{proposition}
-- proved by: rieszExistenceProof from Deterministic.PaperProofs
/-- The derivative of the population functional Ψ = Pψ in direction h is the
mean of dψ h. At p = 2, M₂ consists of the almost sure equivalence classes
of the square-integrable directions in 𝓗. -/
def rieszExistence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p p' : ℝ≥0∞) [ENNReal.HolderConjugate p p'] (𝓗 : Submodule ℝ (Ω → ℝ))
    (Ψ : (Ω → ℝ) → ℝ) (m : Ω → ℝ) (dψ : 𝓗 →ₗ[ℝ] Ω → ℝ) : Prop :=
  HasLpDerivative P p 𝓗 Ψ m dψ →
  (p = ∞ → ClosedUnderBoundedLimits P 𝓗) →
  (∃ γ : Lp ℝ p' P, ∀ h : directions P p 𝓗,
    derivativeMean P 𝓗 dψ h = ∫ z, γ z * h z ∂P) ∧
  (p = 2 →
    let M₂ := (classOf P 2 𝓗).range
    IsClosed (M₂ : Set (Lp ℝ 2 P)) →
    ∃! γ : Lp ℝ 2 P, γ ∈ M₂ ∧ RepresentsDerivative P 2 𝓗 dψ γ)

end Representer

variable {S Q : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {ρ : Seminorm ℝ S} {q : S →ₗ[ℝ] Q} (ζ : ℝ≥0 → ℝ≥0∞)

section SampleFit
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {«P̂» : Measure ι} [IsProbabilityMeasure «P̂»]
  (sample : Observations «P̂» ρ q) (χ : SampleDispersion ι) (atoms : ∀ i, «P̂» {i} ≠ 0)

-- ---- \ref{thm:strong-duality} ----
-- > \begin{theorem}[Strong Duality]
-- > \label{thm:strong-duality}
-- > Suppose $\rho$ is a seminorm on the linear space $\calS$ with finite-dimensional kernel $K$.
-- > Suppose $\dotpsiZ$ is linear on $\calS$ with $\hP\dotpsiZ(f)$ finite for every $f\in\calS$.
-- > For every $g$ balancing $K$, suppose $\ell_g$ is continuous with respect to $\rho$, i.e.\ $b(g)<\infty$.
-- > At each observation $\chiZ$ is proper, lower semicontinuous, strictly convex on its effective domain and superlinear.
-- > Let $\zeta_\eta$ be nonnegative, nondecreasing, convex, lower semicontinuous and coercive on $[0,\infty)$, allowing the value $+\infty$.
-- > If $L_{\hP}(g)<\infty$ for some $g$, then $L_{\hP}$ has a unique minimizer $\hgamma$ on the sample.
-- > If $\zeta_\eta$ is continuous at $b(g)$ for one such $g$, then
-- > \[
-- > \inf_{f\in\calS}L^\conj_{\hP}(f)=-L_{\hP}(\hgamma)
-- > \quad\text{and}\quad
-- > \dchis_{Z_i}\{\hat\phi_j(Z_i)\}\longrightarrow\hgamma(Z_i)
-- > \quad\text{for every }i
-- > \]
-- > along every minimizing sequence $(\hat\phi_j)$ of $L^\conj_{\hP}$ in $\calS$.
-- > Under this continuity condition, $\hgamma=\dchisZ\comp\hat\phi$ on the sample whenever $\hat\phi$ attains the infimum.
-- > \end{theorem}
-- proved by: strongDualityProof from Deterministic.PaperProofs
/-- The map q projects the test space S onto Q = S/K, where K is the kernel
of ρ. For every weight balancing K, sample.model requires its imbalance
to be continuous on this quotient. -/
def strongDuality : Prop :=
  let L := sampleLoss sample χ ζ
  let b := maximalImbalance sample
  Penalty ζ → (∃ γ, L γ < ⊤) →
  ∃ «γ̂», Minimizes L «γ̂» ∧ (∀ γ, Minimizes L γ → γ = «γ̂») ∧
    ((∃ γ, L γ < ⊤ ∧ ContinuousAt ζ (b γ).toNNReal) →
      ∃ χStar, Conjugate χ χStar ∧ (∀ i, Differentiable ℝ (χStar i)) ∧
        let LStar := dualLoss sample atoms χStar ζ
        (⨅ f, LStar f) = -L «γ̂» ∧
        (∀ φ, MinimizingSequence LStar φ → ∀ i,
          Tendsto (fun j => deriv (χStar i) (sample.eval (φ j) i)) atTop (𝓝 («γ̂» i))) ∧
        ∀ «φ̂», LStar «φ̂» = (⨅ f, LStar f) → ∀ i, «γ̂» i = deriv (χStar i) (sample.eval «φ̂» i))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (population : Observations P ρ q) (H : PopulationDispersion P)

-- ---- \ref{eq:fit-le-budget} ----
-- > \begin{equation}
-- > \label{eq:fit-le-budget}
-- > \hP\{\dotpsiZ(r_j)-\chisZ(r_j)\}\longrightarrow\hP\{\dotpsiZ(\tilde\phi)-\chisZ(\tilde\phi)\}
-- > \qand \rho(r_j)\le\tilde\rho
-- > \qquad\text{for some }r_j\in\calS.
-- > \end{equation}
-- proved by: fitLimitProof from Deterministic.PaperProofs
def fitLimit (link : SampleLink ρ q «P̂» sample χ P population H)
    (T : PopulationReference ρ q ζ P population H link.values) : Prop :=
  (∀ i, link.point i ∉ T.null) →
  ∀ χStar, Conjugate χ χStar → ∀ γₛ : WeightBalancingKernel sample,
    approachesFit ρ (sampleFit sample atoms χStar) (referenceFit link T χStar γₛ) ‖T.certificate‖

-- ---- \ref{thm:bias-decomp-restate} ----
-- > \begin{theorem}[Bias bound]
-- > \label{thm:bias-decomp-restate}
-- > Suppose the hypotheses of \Cref{cor:population-reference}(3) and \Cref{prop:sample-specialization}(2) hold with imbalance penalty $\zeta_\eta$.
-- > For every sample avoiding the exceptional set $N$ of the population reference,
-- > \[
-- > 0\le D_{\zeta_\eta}(b,b_0)\le L^\conj_{\hP}(\tilde\phi)-\inf_{f\in\calS}L^\conj_{\hP}(f)
-- > \qwhere b=b(\hgamma)\qand b_0=b(\tilde\gamma).
-- > \]
-- > If $\zetase$ is differentiable at $\tilde\rho$, then $b_0=\dzetase(\tilde\rho)$.
-- > \end{theorem}
-- proved by: biasBoundProof from Deterministic.PaperProofs
/-- T is the population fit from Proposition D.2(3). To evaluate its loss
on the sample we can use any weight γₛ balancing the kernel of ρ.
Strict feasibility on the sample guarantees such a weight. -/
def biasBound [IsProbabilityMeasure P] [P.IsComplete]
    (link : SampleLink ρ q «P̂» sample χ P population H) : Prop :=
  Penalty ζ →
  HasStrictlyFeasibleWeight sample (sampleDispersion «P̂» χ) ζ →
  HasStrictlyFeasibleWeight population (populationDispersion H) ζ →
  ∀ {p : ℕ} (k : Module.Basis (Fin p) ℝ (LinearMap.ker q)),
  ZeroInRelativeInterior population H k →
  Nonempty (PopulationReference ρ q ζ P population H link.values) ∧
  ∀ T : PopulationReference ρ q ζ P population H link.values,
    (∀ i, link.point i ∉ T.null) →
    ∃ («γ̂» : Lp ℝ 1 «P̂») (χStar : ι → ℝ → ℝ) (b b₀ : ℝ≥0),
      Minimizes (sampleLoss sample χ ζ) «γ̂» ∧ Conjugate χ χStar ∧ ζ b ≠ ∞ ∧
      let «γ̃» := T.weight
      let «ρ̃» := ‖T.certificate‖₊
      let D := divergence ζ b b₀ «ρ̃»
      let LStar := dualLoss sample atoms χStar ζ
      (∀ γₛ : WeightBalancingKernel sample,
        0 ≤ D ∧ D ≤ referenceLoss link T χStar γₛ - ⨅ f, LStar f) ∧
      b = maximalImbalance sample «γ̂» ∧
      b₀ = maximalImbalance population «γ̃» ∧
      ∀ d, ConjugateDerivative ζ «ρ̃» d → b₀ = d

-- ---- \ref{eq:exact-slack} ----
-- > \begin{equation}
-- > \label{eq:exact-slack}
-- > L^\conj_{\hP}(\tilde\phi)-\inf_{f\in\calS}L^\conj_{\hP}(f)-D_{\zeta_\eta}(b,b_0)
-- >  =\underbrace{c+b\tilde\rho-\bar\omega(\tilde\rho)}_{\text{(I)}}
-- >  +\underbrace{\bar\omega(\tilde\rho)}_{\text{(II)}}.
-- > \end{equation}
-- proved by: slackProof from Deterministic.PaperProofs
def exactSlack (link : SampleLink ρ q «P̂» sample χ P population H)
    (T : PopulationReference ρ q ζ P population H link.values) : Prop :=
  Penalty ζ → HasStrictlyFeasibleWeight sample (sampleDispersion «P̂» χ) ζ →
  (∀ i, link.point i ∉ T.null) →
  ∃ («γ̂» : Lp ℝ 1 «P̂») (b : ℝ≥0) (χStar : ι → ℝ → ℝ),
    Minimizes (sampleLoss sample χ ζ) «γ̂» ∧
    maximalImbalance sample «γ̂» = (b : ℝ≥0∞) ∧
    ζ b ≠ ∞ ∧ Conjugate χ χStar ∧
    ∀ γₛ : WeightBalancingKernel sample,
      let «ρ̃» := ‖T.certificate‖₊
      let D := divergence ζ b ‖T.residual‖₊ «ρ̃»
      let c := empiricalSum (atomMass «P̂») χ.cost «γ̂» - referenceFit link T χStar γₛ
      let ω := modulus link T atoms χStar γₛ
      let gain := referenceLoss link T χStar γₛ - ⨅ f, dualLoss sample atoms χStar ζ f
      slackIdentity gain D c b «ρ̃» ω


-- ---- \ref{prop:offset-localization} ----
-- > \begin{proposition}[Two-sided localization]
-- > \label{prop:offset-localization}
-- > On a nonempty convex set let $G$ be concave and $U\ge0$ convex, both real valued. For $t,r\ge0$ write
-- > \[
-- >  M(t)=\sup_{U(f)\le t}G(f),\qquad
-- >  \psi(t)=M(t)-t,\qquad \hat\xi(r)=\psi(r^2),
-- > \]
-- > with $\sup\varnothing=-\infty$. If $M(t)<\infty$ for every $t$, then $M$ is nondecreasing and both $M$ and $\psi$ are concave in $t$.
-- > For $\epsilon\ge0$, every $f$ with $U(f)-G(f)\le\inf(U-G)+\epsilon$ satisfies
-- > \[
-- >  \sup_{r\ge0}\hat\xi(r)-\epsilon
-- >  \le G(f)-U(f)\le\hat\xi\bigl(\sqrt{U(f)}\bigr)\le\sup_{r\ge0}\hat\xi(r).
-- > \]
-- > Thus if $\hat\xi$ is strictly below $\sup\hat\xi-\epsilon$ throughout $[0,r_-]$ or $[r_+,\infty)$, then $U(f)>r_-^2$ or $U(f)<r_+^2$, respectively.
-- > For $0\le t_-<t_0<t_+$ it suffices to compare three values,
-- > \[
-- >  \max\{\psi(t_-),\psi(t_+)\}<\psi(t_0)-\epsilon
-- >  \quad\Longrightarrow\quad t_-<U(f)<t_+.
-- > \]
-- > Under the hypotheses of \Cref{thm:bias-decomp-restate}, with the full cost above, every minimizer $f_*$ of $L^\conj_{\hP}$ in $\calS$ satisfies
-- > \[
-- >  \hat\xi\bigl(\sqrt{D(f_*,\tilde\phi)}\bigr)
-- >  =(\P-\hP)\nu_Z(f_*-\tilde\phi)-D(f_*,\tilde\phi)
-- >  =L^\conj_{\hP}(\tilde\phi)-L^\conj_{\hP}(f_*)=\sup_{r\ge0}\hat\xi(r).
-- > \]
-- > \end{proposition}
-- proved by: offsetLocalizationProof from Deterministic.PaperProofs
/-- Both the abstract convex-analysis statement (monotonicity and concavity of M and ψ,
near-minimizer sandwich, sublevel localization, and three-point criterion) and its
specialization to the recentered sample dual loss under the hypotheses of Theorem 3.1. -/
def offsetLocalization [IsProbabilityMeasure P] [P.IsComplete]
    (link : SampleLink ρ q «P̂» sample χ P population H) : Prop :=
  (∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (C : Set E) (G U : E → ℝ),
    C.Nonempty → Convex ℝ C → ConcaveOn ℝ C G → ConvexOn ℝ C U → (∀ f ∈ C, 0 ≤ U f) →
    let M := offsetProfile C G U
    let ψ := offsetPsi C G U
    let ξ := offsetXi C G U
    let supXi := ⨆ r : {r : ℝ // 0 ≤ r}, ξ r.1
    ((∀ t ≥ 0, M t < ⊤) →
      Monotone M ∧
      (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        (a : EReal) * M t₁ + (b : EReal) * M t₂ ≤ M (a * t₁ + b * t₂) ∧
        (a : EReal) * ψ t₁ + (b : EReal) * ψ t₂ ≤ ψ (a * t₁ + b * t₂))) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ∀ f ∈ C,
      ((U f - G f : ℝ) : EReal) ≤
        (⨅ g : {g : E // g ∈ C}, ((U g.1 - G g.1 : ℝ) : EReal)) + (ε : EReal) →
      (supXi - (ε : EReal) ≤ ((G f - U f : ℝ) : EReal) ∧
        ((G f - U f : ℝ) : EReal) ≤ ξ (Real.sqrt (U f)) ∧
        ξ (Real.sqrt (U f)) ≤ supXi) ∧
      (∀ rMinus : ℝ, 0 ≤ rMinus → (∀ r ∈ Icc 0 rMinus, ξ r < supXi - (ε : EReal)) → rMinus ^ 2 < U f) ∧
      (∀ rPlus : ℝ, 0 ≤ rPlus → (∀ r : ℝ, rPlus ≤ r → ξ r < supXi - (ε : EReal)) → U f < rPlus ^ 2) ∧
      (∀ tMinus t₀ tPlus : ℝ, 0 ≤ tMinus → tMinus < t₀ → t₀ < tPlus →
        max (ψ tMinus) (ψ tPlus) < ψ t₀ - (ε : EReal) → tMinus < U f ∧ U f < tPlus))) ∧
  (Penalty ζ →
    HasStrictlyFeasibleWeight sample (sampleDispersion «P̂» χ) ζ →
    HasStrictlyFeasibleWeight population (populationDispersion H) ζ →
    ∀ {p : ℕ} (k : Module.Basis (Fin p) ℝ (LinearMap.ker q)),
    Interior population H k →
    ∃ T : PopulationReference ρ q ζ P population H link.values,
      (∀ i, link.point i ∉ T.null) →
      ∃ χStar : ι → ℝ → ℝ, Conjugate χ χStar ∧
        ∀ γₛ : WeightBalancingKernel sample,
          let LStar := dualLoss sample atoms χStar ζ
          let C : Set S := {f : S | LStar f < ⊤}
          let G := centeredScore link T atoms γₛ
          let D := fullBregmanCost link T atoms χStar
          C.Nonempty ∧ Convex ℝ C ∧ ConcaveOn ℝ C G ∧ ConvexOn ℝ C D ∧ (∀ f ∈ C, 0 ≤ D f) ∧
          ∀ fStar : S, (∀ f, LStar fStar ≤ LStar f) →
            fStar ∈ C ∧
            offsetXi C G D (Real.sqrt (D fStar)) = ((G fStar - D fStar : ℝ) : EReal) ∧
            ((G fStar - D fStar : ℝ) : EReal) = referenceLoss link T χStar γₛ - LStar fStar ∧
            referenceLoss link T χStar γₛ - LStar fStar =
              ⨆ r : {r : ℝ // 0 ≤ r}, offsetXi C G D r.1)

end SampleFit

section Population
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (population : Observations P ρ q) (H : PopulationDispersion P)

-- ---- \ref{prop:kkt-dual-norm} ----
-- > \begin{proposition}[Penalty bias on the weight scale]
-- > \label{prop:kkt-dual-norm}
-- > Suppose the hypotheses of \Cref{cor:population-reference}(2) hold with $\zeta_\eta$ in place of $\zeta$,
-- > for the quadratic shape $\zetas(\rho) = \rho^2$ with $\eta > 0$,
-- > and suppose $\griesz \in L_1(\P)$ satisfies $\P\dotpsiZ(f) = \P\,\griesz\,f$ for all $f \in \calS$.
-- > Then the population minimizer $\tilde\gamma$ and dual minimizer $\tilde\phi$ of \Cref{cor:population-reference} satisfy
-- > \begin{equation}
-- > \label{eq:kkt-dual-norm}
-- > \eta\,\rho(\tilde\phi)
-- >   =
-- >   \tfrac{1}{2}\,\|\griesz - \tilde\gamma\|_\rho^*,
-- > \end{equation}
-- > where $\|g\|_\rho^* = \sup_{f \in \calS:\,\rho(f)\le 1}|\P\,g\,f|$
-- > is the dual of the seminorm~$\rho$.
-- > \end{proposition}
-- proved by: penaltyBiasProof from Deterministic.PaperProofs
/-- Here r represents the target, ℓ is the imbalance functional of γ̃,
and ‖φ̃‖ is the population radius ρ(φ̃). -/
def penaltyBias [IsProbabilityMeasure P] [P.IsComplete] : Prop :=
  Penalty ζ → HasStrictlyFeasibleWeight population (populationDispersion H) ζ →
  ∀ η : ℝ, 0 < η → (∀ s : ℝ≥0, radialStar ζ s = ((η * (s : ℝ)^2 : ℝ) : EReal)) →
  ∀ r : Lp ℝ 1 P, (∀ f, population.target f = indexPairing P population.eval f r) →
  ∃ «γ̃» ℓ, PopulationFit population H ζ «γ̃» ℓ ∧
    ∀ «φ̃» : (Q →L[ℝ] ℝ) →L[ℝ] ℝ, IsSubgradient (fun k => ζ ‖k‖₊) ℓ «φ̃» →
      η * ‖«φ̃»‖ = (1/2) * dualSeminorm population (r - «γ̃»)

-- ---- \ref{lem:population-scalar} ----
-- > \begin{lemma}[The radius supplied by population stationarity]
-- > \label{lem:population-scalar}
-- > Suppose the hypotheses of \Cref{cor:population-reference}(2) hold with $\zeta_\eta$ in place of $\zeta$. Let $\tilde\phi\in\partial[\zeta_\eta(\norm{\cdot}_*)](\ell_{\tilde\gamma})$ be the dual minimizer of \Cref{cor:population-reference}, and put $R=\norm{\tilde\phi}_{**}$. Then
-- > \begin{equation}
-- > \label{eq:population-foc-scalar}
-- > \begin{aligned}
-- > \tilde\phi(\ell_{\tilde\gamma})
-- >  &=aR=\zeta_\eta(a)+\zetase(R),\\
-- > R&\in\partial\zeta_\eta(a)
-- > \qand a\in\partial\zetase(R).
-- > \end{aligned}
-- > \end{equation}
-- > Consequently, for every ordinary $f\in\calS$, the penalty gap
-- > \[
-- > G(f):=\zetase\{\rho(f)\}+\zeta_\eta(a)-\ell_{\tilde\gamma}(f)
-- > \]
-- > is nonnegative. These statements include $a=0$, $R=0$, and the zero quotient space.
-- > \end{lemma}
-- proved by: stationarityProof from Deterministic.PaperProofs
def stationarity [IsProbabilityMeasure P] [P.IsComplete] : Prop :=
  Penalty ζ → HasStrictlyFeasibleWeight population (populationDispersion H) ζ →
  ∃ «γ̃» ℓ, PopulationFit population H ζ «γ̃» ℓ ∧
    ∀ «φ̃» : (Q →L[ℝ] ℝ) →L[ℝ] ℝ, IsSubgradient (fun k => ζ ‖k‖₊) ℓ «φ̃» →
      let a := ‖ℓ‖₊
      let R := ‖«φ̃»‖₊
      «φ̃» ℓ = ‖ℓ‖ * ‖«φ̃»‖ ∧ ((‖ℓ‖ * ‖«φ̃»‖ : ℝ) : EReal) = (ζ a : EReal) + radialStar ζ R ∧
      ScalarStationarity ζ a R ∧
      (∀ s : ℝ≥0, radialStar ζ R + ((‖ℓ‖ * ((s : ℝ) - ‖«φ̃»‖) : ℝ) : EReal) ≤ radialStar ζ s) ∧
      ∀ f, 0 ≤ ordinaryPenaltyGap ζ ℓ (q f)

-- ---- \ref{lem:radius-comparison} ----
-- > \begin{lemma}[Radius comparison]
-- > \label{lem:radius-comparison}
-- > Suppose the hypotheses of \Cref{cor:population-reference}(2) hold with $\zeta_\eta$ in place of $\zeta$. Suppose $\griesz\in L_1(\P)$ represents the target on $\calS$, so $\P\dotpsiZ(f)=\P\griesz f$ for every $f\in\calS$, and has finite population dispersion, $\P(\chiZ\comp\griesz)(Z)<\infty$. Then, for every ordinary $f\in\calS$,
-- > \[
-- > \zetase(R)\le\P\{\chisZ(f)+\chiZ(\griesz)-\griesz f\}+\zetase\{\rho(f)\}.
-- > \]
-- > For the quadratic penalty shape this gives
-- > \begin{equation}
-- > \label{eq:comparison-bound-radius}
-- > \eta R^2
-- >  \le \P\{\chisZ(f)+\chiZ(\griesz)-\griesz f\}
-- >        +\eta\rho(f)^2
-- > \qqtext{for every ordinary }f\in\calS.
-- > \end{equation}
-- > \end{lemma}
-- proved by: comparisonProof from Deterministic.PaperProofs
def radiusComparison [IsProbabilityMeasure P] [P.IsComplete] : Prop :=
  Penalty ζ → HasStrictlyFeasibleWeight population (populationDispersion H) ζ →
  ∀ r : Lp ℝ 1 P, (∀ f, population.target f = indexPairing P population.eval f r) →
  populationDispersion H r ≠ ⊤ →
  ∃ «γ̃» ℓ, PopulationFit population H ζ «γ̃» ℓ ∧
    ∀ «φ̃» : (Q →L[ℝ] ℝ) →L[ℝ] ℝ, IsSubgradient (fun k => ζ ‖k‖₊) ℓ «φ̃» →
      (∀ γ k, Represents (indexPairing P population.eval) population.target q γ k →
        populationDispersion H «γ̃» + («φ̃» (ℓ-k) : EReal) ≤ populationDispersion H γ) →
      let gap := fun f => Bias.populationGap P H.cost r (population.eval f)
      (∀ f, radialStar ζ ‖«φ̃»‖₊ ≤ (gap f : EReal) + radialStar ζ ‖q f‖₊) ∧
      ∀ η : ℝ, (∀ s : ℝ≥0, radialStar ζ s = ((η * (s : ℝ)^2 : ℝ) : EReal)) → ∀ f,
        ((η * ‖«φ̃»‖^2 : ℝ) : EReal) ≤ (gap f : EReal) + ((η * ρ f^2 : ℝ) : EReal)

end Population

section General
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

-- ---- \ref{lem:duality-general} ----
-- > \begin{lemma}[Duality with a general weight space]
-- > \label{lem:duality-general}
-- > Suppose that $\ell_\gamma$ is continuous with respect to $\rho$ for every $\gamma\in\Gamma_0$, so that it induces an element of $\calS_K^*$, which we continue to denote by $\ell_\gamma$. Suppose also that $p(\gamma)<\infty$ for some $\gamma\in\Gamma$. Then the following hold.
-- > \begin{enumerate}
-- >     \item $p$ has a unique minimizer $\hgamma \in \Gamma$, and $\gamma_j \to \hgamma$ for any minimizing sequence $(\gamma_j)$ of $p$.
-- >     \item $\hgamma\in\Gamma_0$. If, in addition, there exists $\gamma_s\in\Gamma_0$ with $\chi(\gamma_s)<\infty$ such that $\ell \mapsto \zeta(\norm{\ell}_*)$ is continuous at $\ell_{\gamma_s}$, then there exists $\tilde\phi \in \calS_K^{**}$ such that
-- >     \[
-- >     \tilde\phi
-- >     \in
-- >     \partial\qty[\zeta(\norm{\cdot}_*)](\ell_{\hgamma})
-- >     \quad\text{and}\quad
-- >     \chi(\gamma)
-- >     \ge
-- >     \chi(\hgamma)
-- >     +
-- >     \tilde\phi(\ell_{\hgamma}-\ell_\gamma)
-- >     \quad\text{for every }\gamma\in\Gamma_0.
-- >     \]
-- > \end{enumerate}
-- > \end{lemma}
-- proved by: generalProof from Deterministic.PaperProofs
def generalDuality [CompleteSpace W] (L : S →ₗ[ℝ] W →L[ℝ] ℝ) (target : S →ₗ[ℝ] ℝ)
    (χ : W → ℝ≥0∞) : Prop :=
  let p := primalObjective ρ L target χ (extendPenalty ζ)
  QuotientModel ρ q L target → LowerSemicontinuous χ → ConvexCost χ → UniformlyConvexOnSublevels χ → Penalty ζ →
  (∃ γ, p γ < ∞) →
  ∃ «γ̂», RecoversAt p «γ̂» ∧ BalancesKernel ρ L target «γ̂» ∧
    ((∃ γ ℓ, Represents L target q γ ℓ ∧ χ γ ≠ ∞ ∧ FiniteContinuousAt (fun k : Q →L[ℝ] ℝ => ζ ‖k‖₊) ℓ) →
      ∃ ℓ, Represents L target q «γ̂» ℓ ∧ ∃ «φ̃» : (Q →L[ℝ] ℝ) →L[ℝ] ℝ,
        IsSubgradient (fun k => ζ ‖k‖₊) ℓ «φ̃» ∧ ∀ γ k, Represents L target q γ k →
          (χ «γ̂» : EReal) + («φ̃» (ℓ-k) : EReal) ≤ (χ γ : EReal))

end General

section Reference
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (population : Observations P ρ q) (H : PopulationDispersion P)

-- ---- \ref{cor:population-reference} ----
-- > \begin{proposition}[The population weights and their index]
-- > \label{cor:population-reference}
-- > In the population setting above, suppose $L_{\P}(\gamma)<\infty$ for some $\gamma\in L_1(\P)$.
-- > \begin{enumerate}
-- > \item $L_{\P}$ has a unique minimizer $\tilde\gamma\in L_1(\P)$, and every minimizing sequence of $L_{\P}$ converges to $\tilde\gamma$ in $L_1(\P)$.
-- > \item If a strictly feasible weight exists, then there exists $\tilde\phi\in\calS_K^{**}$ such that
-- > \[
-- > \tilde\phi
-- > \in
-- > \partial\qty[\zeta(\norm{\cdot}_*)](\ell_{\tilde\gamma})
-- > \quad\text{and}\quad
-- > \P(\chiZ\comp\gamma)(Z)
-- > \ge
-- > \P(\chiZ\comp\tilde\gamma)(Z)
-- > +
-- > \tilde\phi(\ell_{\tilde\gamma}-\ell_\gamma)
-- > \quad\text{whenever } \ell_\gamma \text{ vanishes on } K.
-- > \]
-- > \item If a strictly feasible weight exists and, for a basis $k_1,\ldots,k_p$ of $K$, the zero vector lies in the relative interior of $\qty{(\ell_\gamma(k_1),\ldots,\ell_\gamma(k_p)):\P(\chiZ\comp\gamma)(Z)<\infty}$ (vacuous when $K=\{0\}$), then the dual minimizer $\tilde\phi\in\calS_K^{**}$ in~(2) can be chosen together with a bounded measurable function, also written $\tilde\phi$, a $\P$-null set $N$, and a sequence $(r_j)$ in $\calS$ such that
-- > \begin{enumerate}
-- > \item[(a)] $\tilde\gamma=\dchisZ\comp\tilde\phi$ outside $N$, and $\tilde\phi(\ell_{\tilde\gamma}-\ell_\gamma)=\P\qty[(\gamma-\tilde\gamma)\tilde\phi]$ whenever $\ell_\gamma$ vanishes on $K$;
-- > \item[(b)] $\rho(r_j)\le\rho(\tilde\phi)$ for every $j$, $\ell_{\tilde\gamma}(r_j)\to\tilde\phi(\ell_{\tilde\gamma})$, and $r_j\to\tilde\phi$ pointwise outside $N$;
-- > \item[(c)] $\tilde\phi$ is a weak$^*$ cluster point in $\calS_K^{**}$ of the canonical images $([r_j]^{**})$.
-- > \end{enumerate}
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: populationProof from Deterministic.PaperProofs
def populationWeights [IsProbabilityMeasure P] [P.IsComplete] : Prop :=
  let L := populationLoss population H ζ
  Penalty ζ → (∃ γ, L γ < ⊤) →
  ∃ «γ̃», RecoversAt L «γ̃» ∧
    (HasStrictlyFeasibleWeight population (populationDispersion H) ζ →
      Certificate population (populationDispersion H) ζ «γ̃») ∧
    (HasStrictlyFeasibleWeight population (populationDispersion H) ζ →
      ∀ {p : ℕ} (k : Module.Basis (Fin p) ℝ (LinearMap.ker q)),
      ZeroInRelativeInterior population H k →
      ∀ values : S → Ω → ℝ, (∀ f, (population.eval f : Ω → ℝ) =ᵐ[P] values f) →
        ∃ T : PopulationReference ρ q ζ P population H values, T.weight = «γ̃»)

end Reference

section SampleWeights
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {«P̂» : Measure ι} [IsProbabilityMeasure «P̂»]
  (sample : Observations «P̂» ρ q) (χ : SampleDispersion ι) (atoms : ∀ i, «P̂» {i} ≠ 0)

-- ---- \ref{prop:sample-specialization} ----
-- > \begin{proposition}[Recovering the balancing weights]
-- > \label{prop:sample-specialization}
-- > In the sample setting above, suppose $L_{\hP}(\gamma)<\infty$ for some $\gamma\in L_1(\hP)$.
-- > \begin{enumerate}
-- > \item $L_{\hP}$ has a unique minimizer $\hgamma\in L_1(\hP)$, and every minimizing sequence of $L_{\hP}$ converges to $\hgamma$.
-- > \item If a strictly feasible weight exists, then there exists $\hat\phi\in\calS_K^{**}$ such that
-- > \[
-- > \hat\phi
-- > \in
-- > \partial\qty[\zeta(\norm{\cdot}_*)](\ell_{\hgamma})
-- > \quad\text{and}\quad
-- > \hP(\chiZ\comp\gamma)(Z)
-- > \ge
-- > \hP(\chiZ\comp\hgamma)(Z)
-- > +
-- > \hat\phi(\ell_{\hgamma}-\ell_\gamma)
-- > \quad\text{whenever } \ell_\gamma \text{ vanishes on } K.
-- > \]
-- > \item If $\zeta$ is continuous at $b(\gamma)$ for some $\gamma$ with finite objective, then $\dchisZ\comp f_j\to\hgamma$ at every observation along every minimizing sequence $(f_j)$ of $L^\conj_{\hP}$ in $\calS$.
-- > \item Under the continuity condition in~(3), the dual infimum is the negative of the primal minimum,
-- > \[
-- > \inf_{f\in\calS}L^\conj_{\hP}(f)=-L_{\hP}(\hgamma),
-- > \]
-- > and there is a sequence $(f_j)$ in $\calS$ along which $L^\conj_{\hP}$ converges to its infimum and $\sup_j\rho(f_j)<\infty$.
-- > \end{enumerate}
-- > \end{proposition}
-- proved by: sampleProof from Deterministic.PaperProofs
def sampleWeights : Prop :=
  let L := sampleLoss sample χ ζ
  let b := maximalImbalance sample
  Penalty ζ → (∃ γ, L γ < ⊤) →
  ∃ «γ̂», RecoversAt L «γ̂» ∧
    (HasStrictlyFeasibleWeight sample (sampleDispersion «P̂» χ) ζ →
      Certificate sample (sampleDispersion «P̂» χ) ζ «γ̂») ∧
    ((∃ γ, L γ < ⊤ ∧ ContinuousAt ζ (b γ).toNNReal) →
      ∃ χStar, Conjugate χ χStar ∧ (∀ i, Differentiable ℝ (χStar i)) ∧
        let LStar := dualLoss sample atoms χStar ζ
        (∀ φ, MinimizingSequence LStar φ → ∀ i,
          Tendsto (fun j => deriv (χStar i) (sample.eval (φ j) i)) atTop (𝓝 («γ̂» i))) ∧
        (⨅ f, LStar f) = -L «γ̂» ∧
        ∃ φ : ℕ → S, (∃ A : ℝ, ∀ j, ρ (φ j) ≤ A) ∧ MinimizingSequence LStar φ)

end SampleWeights
end BalancingWeights.Deterministic.Paper

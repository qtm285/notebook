import Deterministic.Derivations
import OffsetLocalization

/-! Quantities in Sections 2 and 3. The letter ζ denotes the scaled penalty ζ_η. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace BalancingWeights.Deterministic.Paper
open Sample
noncomputable section

section Quantities
variable {S Q Ω ι : Type*} [AddCommGroup S] [Module ℝ S]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {ρ : Seminorm ℝ S} {q : S →ₗ[ℝ] Q} {ζ : ℝ≥0 → ℝ≥0∞}
  {«P̂» : Measure ι} [IsProbabilityMeasure «P̂»] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]

/-- b(γ) is the maximal imbalance on the seminorm unit ball. -/
def maximalImbalance {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (M : Observations ν ρ q) (γ : Lp ℝ 1 ν) : ℝ≥0∞ :=
  imbalance ρ (indexPairing ν M.eval) M.target γ

def sampleDispersion («P̂» : Measure ι) (χ : SampleDispersion ι) (γ : Lp ℝ 1 «P̂») :=
  signedIntegral «P̂» (fun i => sampleFiber (χ.domain i) (χ.cost i) (γ i))

def populationDispersion (χ : PopulationDispersion P) (γ : Lp ℝ 1 P) :=
  signedIntegral P (fun z => χ.cost z (γ z))

def sampleLoss (M : Observations «P̂» ρ q) (χ : SampleDispersion ι) (ζ : ℝ≥0 → ℝ≥0∞) :=
  sampleCriterion «P̂» ρ M.eval M.target χ.domain χ.cost ζ

def populationLoss (N : Observations P ρ q) (χ : PopulationDispersion P) (ζ : ℝ≥0 → ℝ≥0∞) :=
  populationSignedCriterion P χ.cost (fun γ => extendPenalty ζ (maximalImbalance N γ))

/-- Every i denotes a distinct observation of positive empirical mass. -/
def observations (M : Observations «P̂» ρ q) (atoms : ∀ i, «P̂» {i} ≠ 0) :=
  (atomCoordinates «P̂» ∞ atoms).toLinearMap.comp M.eval

def Conjugate (χ : SampleDispersion ι) (χStar : ι → ℝ → ℝ) : Prop :=
  ∀ i, IsScalarConjugate (χ.domain i) (χ.cost i) (χStar i)

/-- L* at f is the sample average of χ* ∘ f minus the target, plus ζ*(ρ(f)). -/
def dualLoss (M : Observations «P̂» ρ q) (atoms : ∀ i, «P̂» {i} ≠ 0)
    (χStar : ι → ℝ → ℝ) (ζ : ℝ≥0 → ℝ≥0∞) :=
  ordinaryDual (observations M atoms) q M.target (empiricalSum (atomMass «P̂») χStar) ζ

def Minimizes {X : Type*} (L : X → EReal) (γ : X) : Prop :=
  L γ < ⊤ ∧ ∀ g, L γ ≤ L g

def MinimizingSequence (L : S → EReal) (φ : ℕ → S) : Prop :=
  Tendsto (L ∘ φ) atTop (𝓝 (⨅ f, L f))

/-- Zero lies in the relative interior of the imbalance vectors on a basis k
of K attainable by weights with finite population dispersion. -/
def ZeroInRelativeInterior (N : Observations P ρ q) (χ : PopulationDispersion P) {p : ℕ}
    (k : Module.Basis (Fin p) ℝ (LinearMap.ker q)) : Prop :=
  0 ∈ intrinsicInterior ℝ ((fun γ j => N.target (k j) - indexPairing P N.eval (k j) γ) ''
    {γ | populationDispersion χ γ ≠ ⊤})

abbrev Interior (N : Observations P ρ q) (χ : PopulationDispersion P) {p : ℕ}
    (k : Module.Basis (Fin p) ℝ (LinearMap.ker q)) := ZeroInRelativeInterior N χ k

/-- D_ζ(b,b₀) with the supporting slope «ρ̃» supplied by the population fit. -/
def divergence (ζ : ℝ≥0 → ℝ≥0∞) (b b₀ «ρ̃» : ℝ≥0) : ℝ :=
  (ζ b).toReal - (ζ b₀).toReal - («ρ̃» : ℝ) * ((b : ℝ) - b₀)

/-- The derivative of the conjugate at «ρ̃», including the two-sided derivative at zero.
The conjugate is constant to the left of zero. -/
def ConjugateDerivative (ζ : ℝ≥0 → ℝ≥0∞) («ρ̃» : ℝ≥0) (d : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, HasDerivAt g d («ρ̃» : ℝ) ∧
    ∀ᶠ t in 𝓝 («ρ̃» : ℝ), radialStar ζ t.toNNReal = (g t : EReal)

def dualSeminorm (N : Observations P ρ q) (g : Lp ℝ 1 P) : ℝ :=
  ⨆ f : {f : S // ρ f ≤ 1}, |∫ z, N.eval f.val z * g z ∂P|

/-- The minimizer and the two certificate inequalities of Proposition D.2. -/
def PopulationFit (N : Observations P ρ q) (χ : PopulationDispersion P)
    (ζ : ℝ≥0 → ℝ≥0∞) («γ̃» : Lp ℝ 1 P) (ℓ : Q →L[ℝ] ℝ) : Prop :=
  Minimizes (populationLoss N χ ζ) «γ̃» ∧ Represents (indexPairing P N.eval) N.target q «γ̃» ℓ ∧
  ∃ «φ̃» : (Q →L[ℝ] ℝ) →L[ℝ] ℝ, IsSubgradient (fun k => ζ ‖k‖₊) ℓ «φ̃» ∧
    ∀ γ k, Represents (indexPairing P N.eval) N.target q γ k →
      populationDispersion χ «γ̃» + («φ̃» (ℓ-k) : EReal) ≤ populationDispersion χ γ

/-- The sample weight γₛ together with its imbalance functional ℓₛ on S/K. -/
structure Evaluation (M : Observations «P̂» ρ q) where
  weight : Lp ℝ 1 «P̂»
  residual : Q →L[ℝ] ℝ
  represents : Represents (indexPairing «P̂» M.eval) M.target q weight residual

/-- To evaluate the population fit on the sample, choose any weight γₛ
balancing K and use its imbalance functional ℓₛ to evaluate the target.
Strict feasibility gives one such weight. The bound holds for every choice. -/
abbrev WeightBalancingKernel (M : Observations «P̂» ρ q) := Evaluation M

section Linked
variable {M : Observations «P̂» ρ q} {C : SampleDispersion ι}
  {N : Observations P ρ q} {H : PopulationDispersion P}
  (link : SampleLink ρ q «P̂» M C P N H)
  (T : PopulationReference ρ q ζ P N H link.values)

/-- P̂ψ̇(«φ̃») = «φ̃»(ℓₛ) + P̂(γₛ «φ̃»), also when the population index is in the bidual. -/
def referenceTarget (γₛ : WeightBalancingKernel M) : ℝ :=
  T.certificate γₛ.residual +
    ∑ i, atomMass «P̂» i * (γₛ.weight i * T.representative (link.point i))

def referenceFit (χStar : ι → ℝ → ℝ) (γₛ : WeightBalancingKernel M) : ℝ :=
  referenceTarget link T γₛ - empiricalSum (atomMass «P̂») χStar (fun i => T.representative (link.point i))

/-- L* at «φ̃» uses the population radius and the sample fit. -/
def referenceLoss (χStar : ι → ℝ → ℝ) (γₛ : WeightBalancingKernel M) : EReal :=
  radialStar ζ ‖T.certificate‖₊ - (referenceFit link T χStar γₛ : EReal)

def sampleFit (M : Observations «P̂» ρ q) (atoms : ∀ i, «P̂» {i} ≠ 0) (χStar : ι → ℝ → ℝ) (f : S) : ℝ :=
  M.target f - empiricalSum (atomMass «P̂») χStar (observations M atoms f)

/-- ω̄(s) is the best fit within radius s minus the reference fit. At the population radius it gives (II). -/
def modulus (atoms : ∀ i, «P̂» {i} ≠ 0) (χStar : ι → ℝ → ℝ)
    (γₛ : WeightBalancingKernel M) (s : ℝ≥0) : ℝ :=
  Bias.budget q (sampleFit M atoms χStar) s - referenceFit link T χStar γₛ

/-- Centered residual score (P - P̂)[ν_Z(f - φ̃)] for an ordinary index f. -/
def centeredScore (atoms : ∀ i, «P̂» {i} ≠ 0) (γₛ : WeightBalancingKernel M) (f : S) : ℝ :=
  (T.certificate T.residual - T.residual (q f)) -
    (∑ i, atomMass «P̂» i * (T.pointWeight (link.point i) *
      (observations M atoms f i - T.representative (link.point i))) -
      M.target f + referenceTarget link T γₛ)

/-- Full Bregman cost D(f, φ̃) = P̂ D_{χ*}(f, φ̃) + D_Φ(f, φ̃) on ordinary indices of finite dual loss. -/
def fullBregmanCost (atoms : ∀ i, «P̂» {i} ≠ 0) (χStar : ι → ℝ → ℝ) (f : S) : ℝ :=
  (∑ i, atomMass «P̂» i * (χStar i (observations M atoms f i) -
    χStar i (T.representative (link.point i)) -
    T.pointWeight (link.point i) * (observations M atoms f i - T.representative (link.point i)))) +
  ((radialStar ζ ‖q f‖₊).toReal - (radialStar ζ ‖T.certificate‖₊).toReal -
    (T.residual (q f) - T.certificate T.residual))

end Linked
end Quantities

export Bias (offsetProfile offsetPsi offsetXi)

-- ---- \ref{eq:fit-le-budget} ----
-- > \begin{equation}
-- > \label{eq:fit-le-budget}
-- > \hP\{\dotpsiZ(r_j)-\chisZ(r_j)\}\longrightarrow\hP\{\dotpsiZ(\tilde\phi)-\chisZ(\tilde\phi)\}
-- > \qand \rho(r_j)\le\tilde\rho
-- > \qquad\text{for some }r_j\in\calS.
-- > \end{equation}
def approachesFit {S : Type*} [AddCommGroup S] [Module ℝ S] (ρ : Seminorm ℝ S)
    (fit : S → ℝ) (referenceFit «ρ̃» : ℝ) : Prop :=
  ∃ r : ℕ → S, Tendsto (fun j => fit (r j)) atTop (𝓝 referenceFit) ∧ ∀ j, ρ (r j) ≤ «ρ̃»

-- ---- \ref{eq:exact-slack} ----
-- > \begin{equation}
-- > \label{eq:exact-slack}
-- > L^\conj_{\hP}(\tilde\phi)-\inf_{f\in\calS}L^\conj_{\hP}(f)-D_{\zeta_\eta}(b,b_0)
-- >  =\underbrace{c+b\tilde\rho-\bar\omega(\tilde\rho)}_{\text{(I)}}
-- >  +\underbrace{\bar\omega(\tilde\rho)}_{\text{(II)}}.
-- > \end{equation}
def slackIdentity (gain : EReal) (D c : ℝ) (b «ρ̃» : ℝ≥0) (ω : ℝ≥0 → ℝ) : Prop :=
  let I := c + b * («ρ̃» : ℝ) - ω «ρ̃»
  let II := ω «ρ̃»
  0 ≤ I ∧ 0 ≤ II ∧ gain - (D : EReal) = ((I + II : ℝ) : EReal)

end
end BalancingWeights.Deterministic.Paper

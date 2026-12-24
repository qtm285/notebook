module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace WhatPanelsAre
/-! These finite-sample and population bounds leave the asymptotic theorems open. -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Divergence for χ(t) = (max t 0)^2 / 2. -/
def ppq (a b : ℝ) : ℝ :=
  (max a 0)^2 / 2 - (max b 0)^2 / 2 - max b 0 * (a - b)

-- ---- \ref{lem:pinning} Margin bound under the unnormalized donor law, including strict overlap ----
-- > P\big[(1-\pi)\mathbf{1}\{\tilde{g}(X) \le \tau\}\big] \le C_m(2\tau)^\iota + \frac{2 e_n}{\tau^2}.
-- proved by: WhatPanelsAre.pinning_proof from WhatPanelsAre.Pinning
/-- Q is the unnormalized donor law on observables.
The margin envelope is Cₘ s^ι, or zero up to the strict overlap threshold.
The penalty is ηρ²(g). The bound works even away from the minimizer. -/
def pinning (Q : Measure Ω) [IsFiniteMeasure Q] (g odds : Ω → ℝ)
    (penalty τ₀ : ℝ) (margin : ℝ → ℝ) : Prop :=
  Measurable g → Measurable odds →
  Integrable (fun x => ppq (g x) (odds x)) Q →
  0 ≤ penalty →
  (∀ s : ℝ, 0 < s → s ≤ τ₀ → Q.real {x | odds x < s} ≤ margin s) →
  ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ / 2 →
    Q.real {x | g x ≤ τ} ≤ margin (2 * τ) +
      2 * ((∫ x, ppq (g x) (odds x) ∂Q) + penalty) / τ ^ 2

-- ---- \ref{prop:panels-grid-invariance} First mean-square bound from the increment condition ----
-- > $\E|U_t-U_s|^2\le C|t-s|/\tmix$ for $|t-s|\le h$, then $\E|\Phi^h-\Phi|^2\le Ch/\tmix$.
-- proved by: WhatPanelsAre.increments_proof from WhatPanelsAre.Time
/-- First bound only of Proposition 4.4. Time runs from a to b, e.g.
from ℓ to H for a lagged process. Integrating U (left t) is precisely
the length-weighted sum when left is constant on each grid cell. -/
def increments (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ → Ω → ℝ) (left : ℝ → ℝ) (a b h C τ : ℝ) : Prop :=
  a < b → 0 ≤ h → 0 ≤ C → 0 < τ →
  Measurable (Function.uncurry U) → Measurable left →
  (∀ t ∈ Ioc a b, left t ∈ Icc a b ∧ |left t - t| ≤ h) →
  (∀ᵐ ω ∂P, IntegrableOn (fun t => U t ω) (Ioc a b) ∧
    IntegrableOn (fun t => U (left t) ω) (Ioc a b)) →
  (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| ≤ h →
    Integrable (fun ω => (U s ω - U t ω)^2) P ∧
    (∫ ω, (U s ω - U t ω)^2 ∂P) ≤ C * |s - t| / τ) →
  (∫ ω, ((∫ t in Ioc a b, U (left t) ω) / (b-a) -
    (∫ t in Ioc a b, U t ω) / (b-a))^2 ∂P) ≤ C * h / τ

/-! Empirical measure -/

/-- Empirical averages use realized rows and arbitrary multiplier weights. -/
def empirical {n : ℕ} (row : Fin n → Ω) (α : Fin n → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ i, α i / n * f (row i)

-- ---- \ref{eq:decomp} Exact identity given the three score equations ----
-- > \bar{D}(\hat{\tau} - \bar{\tau}) = \Pn\alpha J(\epsilon + \Delta) - P[J\Delta] + \mathrm{Bias} - R_\epsilon - R_{\cen} - R_3,
-- proved by: WhatPanelsAre.decomposition_proof from WhatPanelsAre.Decomposition
/-- Exact sample identity at the three first-order equations. L and q
are χ' and χ''. The two pairings with m include the factor 2ζ².
Treated and control outcomes in the numerator are written as potential
outcomes. In the two population integrals D is already averaged out. -/
def decomposition {n : ℕ} (P : Measure Ω) (row : Fin n → Ω) (α : Fin n → ℝ)
    (D π Y₀ Y₁ μ m θ θhat : Ω → ℝ) (L q : ℝ → ℝ) (A B : ℝ) : Prop :=
  let E := empirical row α
  let d := E D
  let J := fun ω => D ω - (1-D ω) * L (θ ω)
  let j := fun ω => π ω - (1-π ω) * L (θ ω)
  let Δ := fun ω => μ ω - m ω
  let ε := fun ω => Y₀ ω - μ ω
  let δ := fun ω => L (θhat ω) - L (θ ω)
  let H := fun ω => q (θ ω) * (θhat ω - θ ω)
  let c := ∫ ω, (1-π ω) * H ω * Δ ω ∂P
  let τhat := (E (fun ω => D ω * Y₁ ω) -
    E (fun ω => (1-D ω) * L (θhat ω) * Y₀ ω)) / d
  let τ := E (fun ω => D ω * (Y₁ ω - Y₀ ω)) / d
  0 < d →
  Integrable (fun ω => j ω * μ ω) P →
  Integrable (fun ω => j ω * m ω) P →
  E (fun ω => (D ω - (1-D ω) * L (θhat ω)) * m ω) = A →
  (∫ ω, j ω * m ω ∂P) = B →
  c = A - B →
  d * (τhat - τ) =
    E (fun ω => J ω * (ε ω + Δ ω)) - (∫ ω, j ω * Δ ω ∂P) +
    (∫ ω, j ω * μ ω ∂P) - E (fun ω => (1-D ω) * δ ω * ε ω) -
    (E (fun ω => (1-D ω) * H ω * Δ ω) - c) -
    E (fun ω => (1-D ω) * (δ ω - H ω) * Δ ω)

/-! Covariance curvature -/

/-- The anchored ramp avoids a first-moment assumption on the curvature. -/
def potential (ν : Measure ℝ) (x : ℝ) :=
  ∫ z, max (x-z) 0 - max (-z) 0 ∂ν

-- ---- \ref{eq:quad-c2} Second mean-square bound given the integrated curvature representation ----
-- > \E|\Phi^h-\Phi|^2\le \frac{h^2}{L}\,\|C_U''\|_{\mathrm{TV}}.
-- proved by: WhatPanelsAre.quadrature_proof from WhatPanelsAre.Variation
/-- Equation (15) in the integrated form of the curvature assumption.
The finite measures are the two parts of the signed second derivative.
C is the second moment function, which differs from covariance by a
constant. U can itself be a function of the whole lagged segment. -/
def quadrature (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ → Ω → ℝ) (left C : ℝ → ℝ) (a b h : ℝ)
    (νp νm : Measure ℝ) [IsFiniteMeasure νp] [IsFiniteMeasure νm] : Prop :=
  let m := volume.restrict (Ioc a b)
  let D := fun t ω => U t ω - U (left t) ω
  let Z := fun ω => ∫ t, D t ω ∂m
  a < b → 0 ≤ h →
  (∀ t ∈ Ioc a b, a ≤ left t ∧ t - h ≤ left t ∧ left t ≤ t) →
  (∃ c r : ℝ, ∀ x, C x = c + r*x + potential νp x - potential νm x) →
  (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Integrable (fun ω => U s ω * U t ω) P ∧
     (∫ ω, U s ω * U t ω ∂P) = C (s - t)) →
  (∀ᵐ ω ∂P, Integrable (fun t => U t ω) m ∧ Integrable (fun t => U (left t) ω) m) →
  (∀ s ∈ Ioc a b, Integrable (fun p : ℝ × Ω => D s p.2 * D p.1 p.2) (m.prod P)) →
  Integrable (fun p : ℝ × Ω => D p.1 p.2 * Z p.2) (m.prod P) →
  (∫ ω, ((∫ t, U (left t) ω ∂m)/(b-a) - (∫ t, U t ω ∂m)/(b-a))^2 ∂P)
    ≤ h^2 / (b-a) * (νp.real univ + νm.real univ)

-- ---- \ref{prop:bias} Bias bound given the conditional covariance bound and population score equation ----
-- > |\mathrm{Bias}|/\bar{\pi} \le \frac{(1+M_0)L_\pi}{c_{\don}}T_n^{-1} + 2\beta|\langle\tilde{g}, \bar{\mu}\rangle|.
-- proved by: WhatPanelsAre.conditional_proof from WhatPanelsAre.Conditional
/-- X is the sigma field of observed paths. g is the unscaled
population link, m is the projected mean, and A the penalty pairing
of the normalized population index with the conditional mean. -/
def conditionalBias {Ω : Type*} (X : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (π μ g m : Ω → ℝ) (c M L πbar η A : ℝ) : Prop :=
  let u := P[μ | X]
  let e := μ - u
  let J := fun x => π x - (1 - π x) * g x
  let W := fun x => (1 - π x) * (μ x - m x) ^ 2
  X ≤ mΩ →
  0 < c → 0 ≤ M → 0 ≤ L → 0 < πbar → 0 ≤ η →
  StronglyMeasurable[X] g → StronglyMeasurable[X] m →
  Integrable μ P → Integrable (π * e) P → Integrable (g * e) P →
  Integrable ((1 + g) * (π * e)) P → Integrable (J * u) P →
  Integrable ((u - m) * e) P → Integrable (fun x => e x ^ 2) P → Integrable W P →
  (∀ᵐ x ∂P, c ≤ 1 - π x ∧ |g x| ≤ M ∧
    |(P[π * e | X]) x| ≤ L * πbar * (P[(fun z => e z ^ 2) | X]) x) →
  (∫ x, J x * u x ∂P) = 2 * πbar * η * A →
  |∫ x, J x * μ x ∂P| / πbar ≤
    (1 + M) * L / c * (∫ x, W x ∂P) + 2 * η * |A|

end WhatPanelsAre

import ShortPhase.KernelCount
import ShortPhase.GramEquation
import ShortPhase.GramReverse
import ShortPhase.Efficiency
import ShortPhase.UnitCase
import ShortPhase.MaternApplication
import ShortPhase.BoundaryTest
import ShortPhase.BoundaryResult
import ShortPhase.CircleResult
import ShortPhase.OrdinaryDrift
import ShortPhase.DriftScale
import ShortPhase.BallResult
import ShortPhase.FullPopulation
import ShortPhase.KernelTails
import ShortPhase.SampledColumn
import ShortPhase.Concentration
import ShortPhase.First
import ShortPhase.Signal
import ShortPhase.KernelRates
import ShortPhase.FitData
import ShortPhase.TargetLimit
import ShortPhase.ColumnLimit
import ShortPhase.LastStep
import ShortPhase.Diagonal
import ShortPhase.Whitening
import ShortPhase.OneColumn
import ShortPhase.Conditional
import ShortPhase.Spectral
import ShortPhase.Variation
import ShortPhase.Score
import ShortPhase.Trace
import ShortPhase.Matern
import ShortPhase.Boundary
import ShortPhase.NormalInverse
import ShortPhase.SobolevBoundary

/-! Phase-randomized balancing. Each named part below covers only that
step of the printed claim. The proof links point to ShortPhase.ReaderProof. -/
noncomputable section
open MeasureTheory Filter Topology Finset ComplexPhase Real
open scoped ENNReal RealInnerProductSpace
namespace ShortPhase
local notation "adj" => ContinuousLinearMap.adjoint
attribute [local instance] excursion_prob circle_probability

-- ---- \ref{thm:phase} ----
-- > \begin{theorem}[Efficiency]\label{thm:phase}
-- > Suppose $\bar P K(X,X)<\infty$, the inclusion $J:\hh\to L_2(\bar P_X)$ has dense range, and $P_{i,X}\le A\bar P_X$ for all $i$ and $n$ with a fixed constant $A\ge 1$.
-- > Suppose $\bar Q\ll\bar P_X$, both $\gamma$ and $\E_{\bar P}(\varepsilon^2\mid X)$ are bounded, and $L(\eta)\lesssim\eta^{-\alpha}$ for $0<\eta\le 1$ and some $\alpha\in(0,1)$.
-- > Let $\mu\in[\hh]^{\kappa_\mu}$ and $\gamma\in[\hh]^{\kappa_\gamma}$ with $0\le\kappa_\mu,\kappa_\gamma\le 1$ and $\kappa_\mu+\kappa_\gamma>\alpha$.
-- > For any fixed $c>0$, let
-- > \begin{equation}\label{eq:eta}
-- > \eta=c\{(\log n)^3/n\}^{1/\alpha}.
-- > \end{equation}
-- > Then jointly over sampling and randomization, both versions of phase-randomized balancing satisfy
-- > \begin{equation}\label{eq:efficient}
-- > \widehat\psi-\psi=(\hat Q-\bar Q)\mu+\hat P\gamma\varepsilon
-- > +o_p(n^{-1/2}).
-- > \end{equation}
-- > \end{theorem}
-- Both estimators use the joint law of the observations and random rows. A singular solve sets the estimate to zero.
-- Here κ is the order for γ and τ the order for μ. The error has a finite pooled second moment.
-- proved by: prove_joint_efficiency from ShortPhase.ReaderProof
def joint_efficiency {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ∀ n, Fin n → Measure Y) [∀ n i, IsProbabilityMeasure (P n i)]
    (Pbar : Measure Y) [IsProbabilityMeasure Pbar]
    (hp : ∀ n, Measure.sum (P n) = (n:ℝ≥0∞) • Pbar)
    (x : Y → X) (hx : Measurable x) (y : Y → ℝ) (hy : Measurable y)
    (m : ℕ → ℕ) (T : ∀ n, Fin (m n) → Measure X) [∀ n i, IsProbabilityMeasure (T n i)]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (hT : ∀ᶠ n in atTop, Measure.sum (T n) = (m n:ℝ≥0∞) • Q)
    {d : ℝ} (hd : 0 < d) (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 d))
    {A : ℝ} (hA : 1 ≤ A) (hdom : ∀ n i, (P n i).map x ≤ ENNReal.ofReal A • Pbar.map x)
    (K : X → H) (hscalar : ∀ v, Measurable (fun t => ⟪v,K t⟫))
    (hk : Integrable (fun a => ‖K a‖^2) (Pbar.map x))
    (hK : ∀ v, (∀ a, ⟪v,K a⟫ = 0) → v = 0)
    {α κ τ c D : ℝ} (ha : 0 < α) (ha' : α < 1) (hc : 0 < c) (hD : 0 < D)
    (hlev : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ D*t^(-α) ∧ ∀ u v, ⟪v,K u⟫^2 ≤
      D*t^(-α)*((∫ a, ‖⟪v,K a⟫‖^2 ∂Pbar.map x)+t*‖v‖^2))
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h : α < κ+τ) : Prop :=
    letI : IsProbabilityMeasure (Pbar.map x) :=
      (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
    let hkm := section_measurable (Pbar.map x) K hscalar hk hK ha'
      (D := D) (fun t ht hu => (hlev t ht hu).2)
    let J := Jop (Pbar.map x) K hkm.aestronglyMeasurable hk
    ∀ hJ : DenseRange J, ∃ (ι : Type) (E : Eig J ι),
    ∀ (γ μ : X → ℝ) (σ G : ℝ), Measurable γ → Measurable μ →
    ∀ (hγ₂ : MemLp γ 2 (Pbar.map x)) (hμ₂ : MemLp μ 2 (Pbar.map x)),
    hγ₂.toLp γ ∈ Set.range (powerMap E hJ (κ/2) (div_nonneg hκ zero_le_two)) →
    hμ₂.toLp μ ∈ Set.range (powerMap E hJ (τ/2) (div_nonneg ht zero_le_two)) →
    1 ≤ G → (∀ᵐ t ∂Pbar.map x, 0 ≤ γ t) → (∀ᵐ t ∂Pbar.map x, γ t ≤ G) →
    Q = (Pbar.map x).withDensity (fun t => ENNReal.ofReal (γ t)) →
    let ε := fun a => y a - μ (x a)
    MemLp ε 2 Pbar →
    Pbar[ε | MeasurableSpace.comap x ‹MeasurableSpace X›] =ᵐ[Pbar] 0 →
    (Pbar[fun a => (ε a)^2 | MeasurableSpace.comap x ‹MeasurableSpace X›]
      ≤ᵐ[Pbar] fun _ => σ^2) →
    let s := fun a => ε a * γ (x a)
    let ψ := ∫ t, μ t ∂Q
    let η := penalty c α
    efficient P excursion m T s μ ψ (fun n => oneEstimate K x y (η n)) ∧
    efficient P (fun _ => unifS3) m T s μ ψ (fun n => fourEstimate K x y (η n))

-- ---- \ref{cor:matern} Both expansions given local evaluation, dense range and spectral embedding ----
-- > On a smooth bounded domain $\Omega\subset\R^d$, suppose the reference covariate laws $P_{i,X}$ have densities bounded above uniformly in $i$ and $n$, the density of $\bar P_X$ is bounded away from zero, $\bar Q\ll\bar P_X$, and both $\gamma$ and $\E_{\bar P}(\varepsilon^2\mid X)$ are bounded.
-- > If $\mu\in H^{\beta_\mu}(\Omega)$ and $\gamma\in H^{\beta_\gamma}(\Omega)$ with $\beta_\mu,\beta_\gamma\ge 0$ and $\beta_\mu+\beta_\gamma>d/2$, then for any fixed Mat\'ern kernel of smoothness $\nu>0$ and order $s=\nu+d/2$ and any fixed $c>0$, both versions of phase-randomized balancing with $\eta=c\{(\log n)^3/n\}^{2s/d}$ satisfy~\eqref{eq:efficient}.
-- Given dense inclusion, the local evaluation bound and the spectral embedding of S, deduce both expansions. The geometric and Fourier analysis underlying those inputs is separate.
-- proved by: prove_from_local_and_embedding from ShortPhase.ReaderProof
def from_local_and_embedding {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ∀ n, Fin n → Measure Y) [∀ n i, IsProbabilityMeasure (P n i)]
    (Pbar : Measure Y) [IsProbabilityMeasure Pbar]
    (hp : ∀ n, Measure.sum (P n) = (n:ℝ≥0∞) • Pbar)
    (x : Y → X) (hx : Measurable x) (y : Y → ℝ) (hy : Measurable y)
    (m : ℕ → ℕ) (T : ∀ n, Fin (m n) → Measure X) [∀ n i, IsProbabilityMeasure (T n i)]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (hT : ∀ᶠ n in atTop, Measure.sum (T n) = (m n:ℝ≥0∞) • Q)
    {d : ℝ} (hd : 0 < d) (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 d))
    (T₀ : Measure X) {U V : ℝ} (hU : 0 ≤ U)
    (hu : ∀ n i, (P n i).map x ≤ ENNReal.ofReal U • T₀)
    (hv : T₀ ≤ ENNReal.ofReal V • Pbar.map x)
    (K : X → H) (hkm : StronglyMeasurable K)
    (hk : Integrable (fun a => ‖K a‖^2) (Pbar.map x))
    (hK : ∀ v, (∀ a, ⟪v,K a⟫ = 0) → v = 0)
    {p ν b g c D : ℝ} (hp₀ : 0 < p) (hν : 0 < ν)
    (hb : 0 ≤ b) (hg : 0 ≤ g) (hbg : p/2 < g+b) (hc : 0 < c) (hD : 1 ≤ D)
    (S : ℝ → (X → ℝ) → Prop) : Prop :=
    letI : IsProbabilityMeasure (Pbar.map x) :=
      (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
    let s := ν+p/2
    let J := Jop (Pbar.map x) K hkm.aestronglyMeasurable hk
    ∀ hJ : DenseRange J,
    (∀ u v, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ⟪v,K u⟫^2 ≤ D * ρ^(-p) *
      ((∫ a, ‖⟪v,K a⟫‖^2 ∂Pbar.map x)+ρ^(2*s)*‖v‖^2)) →
    (∀ (ι : Type) (E : Eig J ι) (a : ℝ) (_ : 0 ≤ a) (f : X → ℝ), S a f →
      ∀ (hf : MemLp f 2 (Pbar.map x)) (hn : 0 ≤ min (a/s) 1 / 2),
      hf.toLp f ∈ Set.range (powerMap E hJ _ hn)) →
    ∀ (γ μ : X → ℝ) (σ G : ℝ), Measurable γ → Measurable μ →
    MemLp γ 2 (Pbar.map x) → MemLp μ 2 (Pbar.map x) → S g γ → S b μ →
    1 ≤ G → (∀ᵐ t ∂Pbar.map x, 0 ≤ γ t) → (∀ᵐ t ∂Pbar.map x, γ t ≤ G) →
    Q = (Pbar.map x).withDensity (fun t => ENNReal.ofReal (γ t)) →
    let ε := fun a => y a - μ (x a)
    MemLp ε 2 Pbar →
    Pbar[ε | MeasurableSpace.comap x ‹MeasurableSpace X›] =ᵐ[Pbar] 0 →
    (Pbar[fun a => (ε a)^2 | MeasurableSpace.comap x ‹MeasurableSpace X›]
      ≤ᵐ[Pbar] fun _ => σ^2) →
    let score := fun a => ε a * γ (x a)
    let ψ := ∫ t, μ t ∂Q
    let η := fun n : ℕ => c * (log (n:ℝ)^3/n)^(2*s/p)
    efficient P excursion m T score μ ψ (fun n => oneEstimate K x y (η n)) ∧
    efficient P (fun _ => unifS3) m T score μ ψ (fun n => fourEstimate K x y (η n))

-- ---- \ref{cor:matern} Capped smoothness orders and penalty exponent ----
-- > If $\mu\in H^{\beta_\mu}(\Omega)$ and $\gamma\in H^{\beta_\gamma}(\Omega)$ with $\beta_\mu,\beta_\gamma\ge 0$ and $\beta_\mu+\beta_\gamma>d/2$, then for any fixed Mat\'ern kernel of smoothness $\nu>0$ and order $s=\nu+d/2$ and any fixed $c>0$, both versions of phase-randomized balancing with $\eta=c\{(\log n)^3/n\}^{2s/d}$ satisfy~\eqref{eq:efficient}.
-- The arithmetic implication for the smoothness orders and penalty only.
-- proved by: prove_capped_exponents from ShortPhase.ReaderProof
def capped_exponents (d ν b c : ℝ) (hd : 0 < d) (hv : 0 < ν)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : d/2 < b+c) : Prop :=
    let s := ν + d/2
    let α := d/(2*s)
    let b' := min (b/s) 1
    let c' := min (c/s) 1
    0 < α ∧ α < 1 ∧ 0 ≤ b' ∧ b' ≤ 1 ∧ 0 ≤ c' ∧ c' ≤ 1 ∧
      α < b' + c' ∧ 1/α = 2*s/d

-- ---- \ref{thm:boundary} ----
-- > \begin{theorem}[Equality]\label{thm:boundary}
-- > Even with i.i.d.\ observations within each group, $n=m$ and uniform $\bar P_X$, no single estimator satisfies~\eqref{eq:efficient} at every fixed law obeying the assumptions of Corollary~\ref{cor:matern} with the smoothness conditions replaced by $\beta_\mu=\beta_\gamma=d/4$.
-- > \end{theorem}
-- For every measurable estimator sequence, a single fixed law on a nonempty bounded open domain in dimension d ≥ 1 defeats the efficient expansion. The estimator may use independent randomization, including one shared draw obtained by ignoring the other draws.
-- proved by: prove_boundary_sobolev from ShortPhase.ReaderProof
def boundary_sobolev {d : ℕ} (hd : 0 < d) {Ω : Set (Rd d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {R : Type*} [MeasurableSpace R] (ν : ℕ → Measure R) [∀ n, IsProbabilityMeasure (ν n)]
    (T : ∀ n, PhaseSample (Rd d) (Rd d × ℝ) R n n → ℝ) (hT : ∀ n, Measurable (T n)) : Prop :=
    letI : IsProbabilityMeasure (unifMeasure Ω) := unifMeasure_prob hopen hne hbdd
    ∃ (f : Rd d → ℝ) (hf : BoundaryLaw d Ω f),
      letI : IsProbabilityMeasure (refLaw (unifMeasure Ω) f) := ref_prob hf.admissible
      let P_ref := (refLaw (unifMeasure Ω) f).map (fun z : Rd d × Bool => (z.1, bumpSign z.2))
      letI : IsProbabilityMeasure P_ref :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_fst.prodMk (coin_meas.comp measurable_snd)).aemeasurable).mpr inferInstance
      let Q_tgt := shiftLaw (unifMeasure Ω) f
      letI : IsProbabilityMeasure Q_tgt := shift_prob hf.admissible
      ¬ efficient (fun _ _ => P_ref) ν (fun n => n) (fun _ _ => Q_tgt)
        (fun p => (1 + f p.1) * (p.2 - f p.1)) f
        (∫ x, f x ∂Q_tgt) T

-- ---- \ref{thm:boundary} Fixed law given a complete space and signed bump bounds ----
-- > Even with i.i.d.\ observations within each group, $n=m$ and uniform $\bar P_X$, no single estimator satisfies~\eqref{eq:efficient} at every fixed law obeying the assumptions of Corollary~\ref{cor:matern} with the smoothness conditions replaced by $\beta_\mu=\beta_\gamma=d/4$.
-- > Each cube contains a rescaled copy $b_j$ of one smooth bump of mean zero supported in the interior, normalized so $Pb_j^2=1/k$.
-- > \lesssim(k/n)^{1/4}.
-- Reduction step using any complete centered space with norm dominating pointwise evaluation and arbitrarily large disjoint families with signed sums of norm at most C times the fourth root of k. See `boundary_sobolev` (backed by `ShortPhase.sobolev_boundary_efficient`) for the H^{d/4}(Ω) instantiation.
-- proved by: prove_boundary_on_ball from ShortPhase.ReaderProof
def boundary_on_ball {X E U : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    (W : Measure X) [IsProbabilityMeasure W] (aux : Measure U) [IsProbabilityMeasure aux]
    (e : X → E →L[ℝ] ℝ)
    (hmeas : ∀ a, Measurable (fun x => e x a))
    (hcenter : ∀ a, (∫ x, e x a ∂W) = 0)
    (hbound : ∀ x a, |e x a| ≤ ‖a‖) (hfam : cubeFamilies W e)
    (T : ∀ n, SignData X U n → ℝ) (hT : ∀ n, Measurable (T n)) : Prop :=
    ∃ f : E, ‖f‖ < 1/2 ∧
      ¬ vanishes (fun n => signExperiment W aux (fun a x => e x a) n f)
        (fun n z => |signRemainder (fun a x => e x a) T n f z|)

-- ---- \ref{thm:boundary} Sign experiment given local disjoint perturbations ----
-- > For a real $f\in H^{d/4}$ with $Pf=0$ and $\|f\|_\infty<1/2$, reference outcomes are signs with conditional mean $f(X)$ and targets have law $Q_f=(1+f)P$.
-- > With independent fair signs $\sigma_j$, the perturbation $h_\sigma=n^{-1/4}\sum_j\sigma_j b_j$ satisfies $Ph_\sigma^2=n^{-1/2}$ and $\|h_\sigma\|_\infty=O(n^{-1/4})$ by disjointness of the supports.
-- The full statistical conclusion for the signed reference and tilted target model. The input localBumps specifies the normalized disjoint perturbations at arbitrarily small radii. See `boundary_sobolev` for the H^{d/4}(Ω) instantiation.
-- proved by: prove_boundary_from_bumps from ShortPhase.ReaderProof
def boundary_from_bumps {A X U : Type*} [MetricSpace A] [MeasurableSpace X] [MeasurableSpace U] [BaireSpace A] [Nonempty A] (W : Measure X) [IsProbabilityMeasure W]
    (aux : Measure U) [IsProbabilityMeasure aux]
    (F : A → X → ℝ) (hf : ∀ f, Admissible W (F f))
    (hc : ∀ x, Continuous (fun f => F f x)) (hb : localBumps W F)
    (T : ∀ n, SignData X U n → ℝ) (hT : ∀ n, Measurable (T n)) : Prop :=
    ∃ f, ¬ vanishes (fun n => signExperiment W aux F n f)
      (fun n z => |signRemainder F T n f z|)

-- ---- \ref{thm:boundary} One fixed law given continuity and nearby tests ----
-- > We measure failure by $q_n(f)=\E_f\min(1,|R_n(f)|)$.
-- > For fixed $n$ this is continuous in uniform norm because the sample law is continuous in total variation and the target and influence functions vary uniformly continuously.
-- > Since $R_n(g)\to-1$ in joint probability, the average of $q_n(g)$ over signs tends to one.
-- > For arbitrarily large $n$ we can thus find a $g$ with $q_n(g)>3/4$ arbitrarily close to $f$ in both norms.
-- > For each $i$ this leaves $q_{n_i}(f_*)\ge3/4-\sum_{j>i}2^{-j-2}\ge1/2$, contradicting the supposed expansion at $f_*$.
-- Given continuity of the capped risk and nearby alternatives with the stated likelihood and shift bounds, one fixed law defeats the expansion.
-- proved by: prove_fixed_alternative from ShortPhase.ReaderProof
def fixed_alternative {A : Type*} [MetricSpace A] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, A → Measure (Ω n)) [∀ n f, IsProbabilityMeasure (P n f)]
    (R : ∀ n, A → Ω n → ℝ) [Nonempty A] [BaireSpace A]
    (hm : ∀ n f, Measurable (R n f))
    (hc : ∀ n, Continuous (fun f => clipRisk (P n f) (R n f)))
    (h : ∀ f r, 0 < r → ∃ D, 0 < D ∧ ∀ N, ∃ n ≥ N, nearbyTests P R f r D n) : Prop :=
    ∃ f, ¬ vanishes (fun n => P n f) (fun n z => |R n f z|)

-- ---- \ref{thm:boundary} Mixture bound given paired likelihood integrals ----
-- > \E_f L_n^2
-- > &=\E_{\sigma,\tau}\prod_{a=1}^2
-- > \left(1+n^{-1/2}\sum_j w_{aj}\sigma_j\tau_j\right)^n\\
-- > &\le\E_{\sigma,\tau}\exp\Bigl\{\sqrt n\sum_j(w_{1j}+w_{2j})\sigma_j\tau_j\Bigr\}\\
-- > &=\prod_j\cosh\{\sqrt n(w_{1j}+w_{2j})\}
-- > \le\exp(Cn/k),
-- The input is the inner product of the two sample likelihoods for each pair of signs. The conclusion averages over both signs and observations.
-- proved by: prove_second_moment from ShortPhase.ReaderProof
def second_moment {k n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : (Fin k → Bool) → Ω → ℝ} (hl : ∀ σ, MemLp (L σ) 2 P)
    (hn : 0 < n) (hk : 0 < k) (w v : Fin k → ℝ) {C : ℝ}
    (hw : ∀ j, |w j + v j| ≤ C/k)
    (h : ∀ σ τ, 0 ≤ drawCross n w σ τ ∧ 0 ≤ drawCross n v σ τ)
    (he : ∀ σ τ, (∫ z, L σ z * L τ z ∂P) = drawCross n w σ τ ^ n * drawCross n v σ τ ^ n) : Prop :=
    (∫ z, mixtureDensity L z ^ 2 ∂P) ≤ exp ((C^2/2)*(n/(k:ℝ)))

-- ---- \ref{eq:moments} Moment and modulus bounds for both laws ----
-- > &=1\byformat{\\[-1pt]&}{\qquad}\text{if}\quad \E Z=1\byformat{\;}{\quad}\text{and}\byformat{\;}{\quad} \E Z^k=0\quad\text{for every }k\ge2.
-- Only the moment conditions and modulus bounds. Here a = 1/R₀.
-- proved by: prove_phase_moments from ShortPhase.ReaderProof
def phase_moments (a : ℝ) (ha : 0 < a) (h : a ≤ 1/4) : Prop :=
    (∀ b : Fin 4, PhaseLaw (unifS3.map (phaseCol b)) 2) ∧
    PhaseLaw (oneLaw a) (Real.sqrt 2 / a)

-- ---- \ref{sec:method} Average real multiplier in the four coupled solves ----
-- > The real parts are $\operatorname{Re}Z_{ia}=2(1-2U_{ia}^2)$, and because $\sum_a U_{ia}^2=1$ they average to one for every observation.
-- proved by: prove_real_row from ShortPhase.ReaderProof
def real_row : Prop :=
    ∀ᵐ t ∂unifS3, (1/4 : ℝ) * ∑ b, (phaseCol b t).re = 1

-- ---- \ref{eq:angle} Excursion law and vanishing real variance ----
-- > \fitcolumn{\frac{1}{2\pi}\left[1+\frac{2\cos t}{R_0}
-- > -2(\delta^{-1}-1)\operatorname{Re}\frac{z^3}{1-z}\right]
-- > \nextrow{\qquad}\text{where}\quad z=e^{\ii t}/R_0.}
-- proved by: prove_excursions from ShortPhase.ReaderProof
def excursions (a : ℝ) (ha : 0 < a) (h : a ≤ 1/4) : Prop :=
    (∀ t, |bracket a t - 1| ≤ 5/6) ∧ IsProbabilityMeasure (oneLaw a) ∧
    (∫ z, (z.re - 1)^2 ∂oneLaw a) = delta a * ((1/a)^2 - 1) ∧
    Tendsto (fun n => ∫ z, (z.re-1)^2 ∂oneLaw (radius n)⁻¹) atTop (𝓝 0)

-- ---- \ref{eq:cp} Equivalence of singularity for nonzero multipliers and penalty ----
-- > \begin{equation}\label{eq:cp}
-- > T(Z)=q^\top (K+n\eta D^{-1})^{-1}Y
-- > \qquad\text{where}\qquad D=\operatorname{diag}(Z_1,\ldots,Z_n).
-- > \end{equation}
-- Both systems are invertible together when the penalty, the sample size and all multipliers are nonzero.
-- proved by: prove_same_singularity from ShortPhase.ReaderProof
def same_singularity {Y H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (β : H →L[ℂ] H →L[ℂ] ℂ) (K : Y → H) (η : ℂ)
    (z : (Fin n → Y) × (Fin n → ℂ)) (hn : 0 < n) (hz : ∀ i, z.2 i ≠ 0) (hη : η ≠ 0) : Prop :=
    let k := K ∘ z.1
    IsUnit (weightedCov β K z + η • (1 : H →L[ℂ] H)) ↔
    Function.Bijective (fun a => evaluateAt β k (synthesize k a) +
      ((n:ℂ)*η) • (diagonalMult z.2 hz).symm a)

-- ---- \ref{sec:identities} Normal equation and target average from a Gram solution ----
-- > T(Z)=q^\top (K+n\eta D^{-1})^{-1}Y
-- > Indeed, any solution $a$ to $(K+n\eta D^{-1})a=Y$ satisfies $n\eta a_i=Z_i\{Y_i-(Ka)_i\}$, so $\hat\mu=\sum_{i=1}^n a_i K_i$ solves~\eqref{eq:normal} and $\hat Q\hat\mu=q^\top a$; by symmetry under transpose, solving $(K+n\eta D^{-1})w=q$ gives $w_i=Z_i\hat\gamma(X_i)/n$.
-- The action of a solution of the finite matrix equation on the original normal equation and the target functional.
-- proved by: prove_finite_solution from ShortPhase.ReaderProof
def finite_solution {Y H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (β : H →L[ℂ] H →L[ℂ] ℂ) (K : Y → H) (η : ℂ) (y : Y → ℂ)
    (z : (Fin n → Y) × (Fin n → ℂ)) (hn : 0 < n) (hz : ∀ i, z.2 i ≠ 0)
    (a : Fin n → ℂ) (Q : H →L[ℂ] ℂ)
    (ha : evaluateAt β (K ∘ z.1) (synthesize (K ∘ z.1) a) +
      ((n:ℂ)*η) • (diagonalMult z.2 hz).symm a = y ∘ z.1) : Prop :=
    let k := K ∘ z.1
    (weightedCov β K z + η • (1 : H →L[ℂ] H)) (synthesize k a) = weightedRHS K y z ∧
    Q (synthesize k a) = ∑ i, Q (k i)*a i

-- ---- \ref{sec:argument} Whitening the normal equation and target functional ----
-- > \Delta &= \hat P Z\,u_X\otimes u_X-M
-- > =\frac1n\sum_i\bigl\{Z_i u_{X_i}\otimes u_{X_i}-P_i u_X\otimes u_X\bigr\},\\
-- > z_n &= \hat P Ze u_X-\bar P r u_X
-- > =\frac1n\sum_i\bigl\{Z_i e_i u_{X_i}-P_i e u_X\bigr\}.
-- > \hat\mu-S_\eta\mu &= R^{1/2}(I+\Delta)^{-1}z_n,\label{eq:signal}\\
-- > \bar Q(\hat\mu-\mu) &= -\bar P\gamma r+\langle\bar Q u_X,(I+\Delta)^{-1}z_n\rangle.\nonumber
-- Reference and target sections are indexed by observations and by covariates respectively. The normal equations are explicit inputs.
-- proved by: prove_fit_equations from ShortPhase.ReaderProof
def fit_equations {Y X H : Type*} {m : MeasurableSpace Y} [m₀ : MeasurableSpace Y] [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (P : Fin n → Measure Y) (Pbar : Measure Y) [IsProbabilityMeasure Pbar]
    (hp : Measure.sum P = (n:ℝ≥0∞) • Pbar) (hn : 0 < n)
    (β : H →L[ℂ] H →L[ℂ] ℂ) (K : Y → H) (y : Y → ℂ) (ε r : Y → ℝ)
    (hm : m ≤ m₀) (hK : StronglyMeasurable[m] K)
    (hk : MemLp K 2 Pbar) (he : MemLp ε 2 Pbar) (hr : MemLp r 2 Pbar)
    (hc : Pbar[ε | m] =ᵐ[Pbar] 0) (f fit : H) (S : H →L[ℂ] H) (η : ℂ)
    (hres : ∀ a, y a - β (K a) f = ((ε a+r a : ℝ):ℂ))
    (hpop : (∫ a, r a • K a ∂Pbar) = η • f)
    (C : H →L[ℂ] H) (hC : (∫ a, outer β (K a) ∂Pbar) = C)
    (hs : ∀ v w, β (S v) w = β v (S w))
    (hl : S * S * (C + η • 1) = 1) (hr' : (C + η • 1) * (S * S) = 1)
    (z : (Fin n → Y) × (Fin n → ℂ))
    (hfit : (weightedCov β K z + η • (1 : H →L[ℂ] H)) fit = weightedRHS K y z)
    (Qbar : Measure X) (k : X → H) (hk' : Integrable k Qbar) : Prop :=
    let A := weightedCov β K z + η • (1 : H →L[ℂ] H)
    let W := record β (fun a => S (K a)) id (rawResidual β K y f)
    let Q := β (∫ x, k x ∂Qbar)
    let q := β (∫ x, S (k x) ∂Qbar)
    S * A * S = 1 + deviation W P z ∧ S (A (fit-f)) = signal W P z ∧
    (∀ v, Q v = ∫ x, β (k x) v ∂Qbar) ∧ (∀ v, Q (S v) = q v)

-- ---- \ref{eq:signal} Invertibility and fit identities on the good event ----
-- > \hat\mu-S_\eta\mu &= R^{1/2}(I+\Delta)^{-1}z_n,\label{eq:signal}\\
-- > \bar Q(\hat\mu-\mu) &= -\bar P\gamma r+\langle\bar Q u_X,(I+\Delta)^{-1}z_n\rangle.\nonumber
-- The good event gives existence and the identities for the fitted normal solution. Invertibility is proved before using the solve.
-- proved by: prove_actual_equations from ShortPhase.ReaderProof
def actual_equations {X Y R H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (P : Fin n → Measure Y) (Pbar : Measure Y) [IsProbabilityMeasure Pbar]
    (hp : Measure.sum P = (n:ℝ≥0∞) • Pbar) (hn : 0 < n)
    (β : H →L[ℂ] H →L[ℂ] ℂ) (k : X → H) (x : Y → X) (hx : Measurable x)
    (y : Y → ℂ) (ε : Y → ℝ) (r : X → ℝ)
    (hK : StronglyMeasurable k) (hk : MemLp k 2 (Pbar.map x))
    (he : MemLp ε 2 Pbar) (hr : MemLp r 2 (Pbar.map x))
    (hc : Pbar[ε | MeasurableSpace.comap x ‹MeasurableSpace X›] =ᵐ[Pbar] 0)
    (f : H) (S : H →L[ℂ] H) (η : ℂ)
    (hres : ∀ a, y a - β (k (x a)) f = ((ε a + r (x a) : ℝ):ℂ))
    (hpop : (∫ a, r (x a) • k (x a) ∂Pbar) = η • f)
    (C : H →L[ℂ] H) (hC : (∫ a, outer β (k (x a)) ∂Pbar) = C)
    (hs : ∀ v w, β (S v) w = β v (S w))
    (hl : S * S * (C + η • 1) = 1) (hr' : (C + η • 1) * (S * S) = 1)
    (c : R → ℂ) (w : Fin n → Y × R) : Prop :=
    let z := columnData c w
    let A := weightedCov β (k ∘ x) z + η • (1 : H →L[ℂ] H)
    let W := record β (S ∘ k) x (fun a => ((ε a + r (x a) : ℝ) : ℂ))
    ‖deviation W P z‖ ≤ 1/2 →
      IsUnit A ∧ S * A * S = 1 + deviation W P z ∧
        S (A (ridge β (k ∘ x) y η c w-f)) = signal W P z

-- ---- \ref{eq:signal} Error bound given the transformed equations ----
-- > \begin{align}
-- > \hat\mu-S_\eta\mu &= R^{1/2}(I+\Delta)^{-1}z_n,\label{eq:signal}\\
-- > \bar Q(\hat\mu-\mu) &= -\bar P\gamma r+\langle\bar Q u_X,(I+\Delta)^{-1}z_n\rangle.\nonumber
-- On the good event, h is the fit difference, b the bias, d the target fluctuation and s the phase-weighted score.
-- proved by: prove_column_bound from ShortPhase.ReaderProof
def column_bound {Y H : Type*} {n : ℕ} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace Y] (Q q : H →L[ℂ] ℂ) (A S : H →L[ℂ] H) (h : H)
    (W : Y → Slot H) (P : Fin n → Measure Y) (z : (Fin n → Y) × (Fin n → ℂ))
    (hn : 1 < (n:ℝ)) (hd : ‖deviation W P z‖ ≤ 1/2) (hs : IsUnit S)
    (he : S * A * S = 1 + deviation W P z) (hz : S (A h) = signal W P z)
    (hq : ∀ v, Q (S v) = q v) (b d s : ℂ) : Prop :=
    √(n:ℝ) * ‖Q h - b + d - s‖ ≤ 2 * ‖q‖ * ‖signal W P z‖ +
      √(n:ℝ) * (‖nonlinear q W P (truncation n) z‖ +
        ‖Fj q W P 0 z - s‖ + ‖b‖ + ‖d‖)

-- ---- \ref{eq:rates} Three rates given the spectral coordinates ----
-- > L\lesssim n/(\log n)^3,\qquad
-- > G\|r\|_2=o(1)
-- > \qquad\text{and}\qquad |\bar P\gamma r|=o(n^{-1/2}).
-- Given the common spectral coordinates, ridge normal equations and leverage inequality. Both exponents include zero.
-- proved by: prove_three_rates from ShortPhase.ReaderProof
def three_rates {H F X ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Nonempty X] (J : H →L[ℝ] F) (hd : DenseRange J) (K : X → H)
    (γ μ : F) (g f : ℝ → H)
    (hg : ∀ t, 0 < t → Normal J t γ (g t)) (hf : ∀ t, 0 < t → Normal J t μ (f t))
    (e : HilbertBasis ι ℝ F) (v : ι → H) (l : ι → ℝ)
    (hl : ∀ i, 0 < l i) (he : ∀ i, J (v i) = l i • e i)
    (hadj : ∀ i w, ⟪w,v i⟫ = ⟪J w,e i⟫)
    {α κ τ c D N M : ℝ} (ha : 0 < α) (hc : 0 < c) (hD : 0 ≤ D)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h : α < κ+τ)
    (hj : HasSum (fun i => l i ^ (-κ) * ⟪γ,e i⟫^2) (N^2))
    (hk : HasSum (fun i => l i ^ (-τ) * ⟪μ,e i⟫^2) (M^2))
    (L : ℝ → ℝ) (hL : ∀ t, 0 < t → t ≤ 1 → L t ≤ D*t^(-α))
    (hev : ∀ x t, 0 < t → t ≤ 1 → ∀ w, ⟪w,K x⟫^2 ≤ L t*(‖J w‖^2+t*‖w‖^2)) : Prop :=
    let η := penalty c α
    (∀ᶠ n in atTop, L (η n) ≤ (D/c^α)*n/(log (n:ℝ))^3) ∧
    Tendsto (fun n => weightSize K γ g (η n) * ‖μ-J (f (η n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => √(n:ℝ) * |⟪γ,μ-J (f (η n))⟫|) atTop (𝓝 0)

-- ---- \ref{sec:argument} Second moment of the centered signal ----
-- > \E\|z_n\|^2
-- > &\le \frac{\E|Z|^2}{n}\bar P e^2\|u_X\|^2\\
-- Only the vector second moment. Here s is the residual times the transformed feature.
-- proved by: prove_signal_bound from ShortPhase.ReaderProof
def signal_bound {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (P : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (P i)]
    (Pbar : Measure Y) [IsProbabilityMeasure Pbar]
    (hp : Measure.sum P = (n:ℝ≥0∞) • Pbar) (hn : 0 < n)
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hz : MemLp (fun z : ℂ => z) 2 μ) (hm : (∫ z, z ∂μ) = 1)
    (s : Y → H) (hs : MemLp s 2 Pbar) : Prop :=
    (∫ a : Fin n → Y × ℂ, ‖(n:ℂ)⁻¹ • (∑ i, ((a i).2 • s (a i).1 - ∫ y, s y ∂P i))‖^2
      ∂Measure.pi (fun i => (P i).prod μ)) ≤
      (∫ z, ‖z‖^2 ∂μ) / (n:ℝ) * ∫ y, ‖s y‖^2 ∂Pbar

-- ---- \ref{lem:count} ----
-- > If $L\le n$, then for any $j\ge1$,
-- > \E|F_j|^2\le\frac{(4Bj)^{2j}}{n}\left(\frac{A L}{n}\right)^{j-1}
-- > \bigl(\sigma^2\|\gamma\|_2^2+G^2\|r\|_2^2\bigr).
-- The bound averages over phases and observations for every j = d+1. Here g = J*γ, S = (C + ηI)⁻¹ᐟ², with he, hpair and hq identifying the complex extension on real sections.
-- proved by: prove_paper_count from ShortPhase.ReaderProof
def paper_count {X Y H F E : Type*} {n : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [MeasurableSpace Y] [MeasurableSpace X] [Nonempty Y]
    (x : Y → X) (P : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (P i)]
    (Pbar : Measure Y) [IsProbabilityMeasure Pbar] (ε : Y → ℝ) (r : X → ℝ)
    (A L σ G : ℝ) (hp : Measure.sum P = (n:ℝ≥0∞) • Pbar)
    (hx : Measurable x) (hε : Measurable ε) (hr : Measurable r)
    (hε₂ : MemLp ε 2 Pbar) (hr₂ : MemLp r 2 (Pbar.map x))
    (hc : Pbar[ε | MeasurableSpace.comap x ‹MeasurableSpace X›] =ᵐ[Pbar] 0)
    (hv : Pbar[fun y => (ε y)^2 | MeasurableSpace.comap x ‹MeasurableSpace X›]
      ≤ᵐ[Pbar] fun _ => σ^2)
    (hA : 1 ≤ A) (hL : 1 ≤ L) (hdom : ∀ i, (P i).map x ≤ ENNReal.ofReal A • Pbar.map x)
    (K : X → H) (J : H →L[ℝ] F) (C S : H →L[ℝ] H) (η : ℝ) (hη : 0 < η)
    (hC : ∀ v w, ⟪C v,w⟫ = ⟪J v,J w⟫)
    (hS : ∀ v w, ⟪S v,w⟫ = ⟪v,S w⟫)
    (hl : ∀ v, S (S (C v + η • v)) = v)
    (hi : ∀ v, C (S (S v)) + η • S (S v) = v)
    (hJ : ∀ v, (∫ a, ‖⟪v,K a⟫‖^2 ∂Pbar.map x) = ‖J v‖^2)
    (γ : F) (g : H) (hg : ∀ v, ⟪g,v⟫ = ⟪γ,J v⟫)
    (hb : ∀ a, ‖S (K a)‖^2 ≤ L) (hG : ∀ a, ‖⟪S g,S (K a)⟫‖ ≤ G)
    (q : E →L[ℂ] ℂ) (u : X → E) (β : E →L[ℂ] E →L[ℂ] ℂ)
    (hu : StronglyMeasurable u) (he : ∀ a, ‖u a‖ = ‖S (K a)‖) (hβ : ‖β‖ ≤ 1)
    (hpair : ∀ a b, β (u a) (u b) = (⟪S (K a),S (K b)⟫ : ℝ))
    (hq : ∀ a, q (u a) = (⟪S g,S (K a)⟫ : ℝ))
    (hn : L ≤ n) (μ : Measure ℂ) (B : ℝ) (hμ : PhaseLaw μ B) (d : ℕ) : Prop :=
    let W := record β u x (fun y => ((ε y + r (x y) : ℝ) : ℂ))
    Integrable (fun z => ‖Fj q W P d z‖^2) (sampleLaw P μ) ∧
    (∫ z, ‖Fj q W P d z‖^2 ∂sampleLaw P μ) ≤
      (4*B*((d+1:ℕ):ℝ))^(2*(d+1)) / n * (A*L/n)^d *
        (σ^2 * ‖γ‖^2 + G^2 * ∫ a, (r a)^2 ∂Pbar.map x)

-- ---- \ref{sec:count} Target fluctuation given consistency and measurability ----
-- > The targets are independent of the fit, so $(\hat Q-\bar Q)(\hat\mu-\mu)$ has conditional mean zero and conditional variance bounded by
-- > \frac1{m^2}\sum_j Q_j|\hat\mu-\mu|^2
-- > =\frac1m\bar Q|\hat\mu-\mu|^2=o_p(m^{-1}).
-- > Conditional Chebyshev and $m\asymp n$ therefore give $\hat Q(\hat\mu-\mu)=F_1+o_p(n^{-1/2})$.
-- Empirical target fluctuation from consistency under the fixed average target law and event measurability.
-- proved by: prove_conditional_targets from ShortPhase.ReaderProof
def conditional_targets {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : Type*} [MeasurableSpace X] (m : ℕ → ℕ) (Q : ∀ n, Fin (m n) → Measure X)
    (hQ : ∀ n i, IsProbabilityMeasure (Q n i)) (Qbar : Measure X) [IsProbabilityMeasure Qbar]
    (hp : ∀ᶠ n in atTop, Measure.sum (Q n) = (m n:ℝ≥0∞) • Qbar)
    {C : ℝ} (hc : 0 < C) (hm : ∀ᶠ n : ℕ in atTop, 0 < m n ∧ (n:ℝ) ≤ C*m n)
    (f : ∀ n, Ω n → X → ℂ) (hf : ∀ n w, MemLp (f n w) 2 Qbar)
    (hv : vanishes P (fun n w => ∫ x, ‖f n w x‖^2 ∂Qbar)) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ (n : ℕ) (t : ℝ), MeasurableSet {w | t ≤ ∫ x, ‖f n w x‖^2 ∂Qbar})
    (hd : ∀ n : ℕ, MeasurableSet {z : Ω n × (Fin (m n) → X) |
      δ ≤ √(n:ℝ) * ‖targetError Qbar (f n z.1) z.2‖}) : Prop :=
    Tendsto (fun n : ℕ => targetProb (P n) (Q n) Qbar (f n) n δ) atTop (𝓝 0)

-- ---- \ref{sec:count} Measurability of the two target events ----
-- > The targets are independent of the fit, so $(\hat Q-\bar Q)(\hat\mu-\mu)$ has conditional mean zero and conditional variance bounded by
-- > Conditional Chebyshev and $m\asymp n$ therefore give $\hat Q(\hat\mu-\mu)=F_1+o_p(n^{-1/2})$.
-- Both events used for the conditional argument are measurable for the zero-extended ridge solve.
-- proved by: prove_random_target_events from ShortPhase.ReaderProof
def random_target_events {X Y R H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace R] [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (Qbar : Measure X) [IsProbabilityMeasure Qbar]
    (β : H →L[ℂ] H →L[ℂ] ℂ) (k : X → H) (hk : StronglyMeasurable k)
    (x : Y → X) (hx : Measurable x) (y : Y → ℂ) (hy : Measurable y) (η : ℂ)
    (c : R → ℂ) (hc : Measurable c) (μ : X → ℂ) (hμ : Measurable μ) (n m : ℕ) : Prop :=
    let f := prediction β k (ridge (n := n) β (k ∘ x) y η c) μ
    (∀ t : ℝ, MeasurableSet {w | t ≤ ∫ a, ‖f w a‖^2 ∂Qbar}) ∧
    ∀ δ : ℝ, MeasurableSet {z : (Fin n → Y × R) × (Fin m → X) | δ ≤ √(n:ℝ) *
      ‖targetError Qbar (f z.1) z.2‖}

-- ---- \ref{sec:argument} One empirical column given sampling and population bounds ----
-- > Conditional Chebyshev and $m\asymp n$ therefore give $\hat Q(\hat\mu-\mu)=F_1+o_p(n^{-1/2})$.
-- > Thus each column contributes $\hat P Z\gamma\varepsilon$ to first order.
-- Joint-law conclusion from SamplingBounds, population rates, contraction and the matching good-event identities.
-- proved by: prove_empirical_column from ShortPhase.ReaderProof
def empirical_column {X Y H F R : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup F] (P : ∀ n, Fin n → Measure Y) [∀ n i, IsProbabilityMeasure (P n i)]
    (ν : ℕ → Measure R) [∀ n, IsProbabilityMeasure (ν n)] (c : ℕ → R → ℂ)
    (W : ℕ → Y → Slot H) (q : ℕ → H →L[ℂ] ℂ) (s : Y → ℝ)
    {D A : ℝ} (hD : 0 < D) (hA : 0 < A) (L B a b : ℕ → ℝ) (σ Γ : ℝ)
    (hL : envelope D L B) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, SamplingBounds (P n) (ν n) (c n) (W n) (q n) s
      A (L n) (B n) σ Γ (a n) (b n))
    (m : ℕ → ℕ) (T : ∀ n, Fin (m n) → Measure X)
    [hT : ∀ n i, IsProbabilityMeasure (T n i)]
    (Pbar Qbar : Measure X) [IsProbabilityMeasure Qbar]
    (hp : ∀ᶠ n in atTop, Measure.sum (T n) = (m n:ℝ≥0∞) • Qbar)
    {C G : ℝ} (hc : 0 < C) (hm : ∀ᶠ n : ℕ in atTop, 0 < m n ∧ (n:ℝ) ≤ C*m n)
    (hG : 0 < G) (hdom : Qbar ≤ ENNReal.ofReal G • Pbar)
    (f : ∀ n, (Fin n → Y × R) → X → ℂ)
    (hf : ∀ n w, MemLp (f n w) 2 Pbar) (hmeas : ∀ n, Measurable (Function.uncurry (f n)))
    (J : H → F) (Q : H →L[ℂ] ℂ) (S : ℕ → H →L[ℂ] H)
    (N : ∀ n, (Fin n → Y × R) → H →L[ℂ] H)
    (h : ∀ n, (Fin n → Y × R) → H) (r : ℕ → F) (bias : ℕ → ℂ)
    (hr : Tendsto (fun n => ‖r n‖) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => √(n:ℝ)*‖bias n‖) atTop (𝓝 0))
    (hq : ∀ᶠ n in atTop, ‖q n‖ ≤ G ∧ IsUnit (S n) ∧ (∀ v, Q (S n v) = q n v) ∧
      ∀ v, ‖J (S n v)‖ ≤ ‖v‖)
    (he : ∀ᶠ n in atTop, ∀ w, ‖deviation (W n) (P n) (columnData (c n) w)‖ ≤ 1/2 →
      S n * N n w * S n = 1 + deviation (W n) (P n) (columnData (c n) w) ∧
      S n (N n w (h n w)) = signal (W n) (P n) (columnData (c n) w) ∧
      (∫ x, f n w x ∂Qbar) = Q (h n w) - bias n ∧
      (∫ x, ‖f n w x‖^2 ∂Pbar) = ‖J (h n w)-r n‖^2) : Prop :=
    vanishes (fun n => experiment (P n) (ν n) (T n)) (fun n z => √(n:ℝ)*
      ‖(∑ i, f n z.1 (z.2 i))/(m n:ℂ) -
        phased (fun i => s (z.1 i).1) (fun i => c n (z.1 i).2)‖)

-- ---- \ref{sec:argument} Mean square bound for the first term minus the score ----
-- > n\E|F_1-\hat P Z\gamma\varepsilon|^2
-- > &\le \E|Z|^2\,\bar P\bigl[\{(\gamma_\eta-\gamma)\varepsilon+\gamma_\eta r\}^2\bigr]\\
-- > &\le \E|Z|^2\bigl(\sigma^2\|\gamma_\eta-\gamma\|_2^2+G^2\|r\|_2^2\bigr)
-- The second-moment inequality for the first score only. Here w is the fitted population weight.
-- proved by: prove_first_score_error from ShortPhase.ReaderProof
def first_score_error {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {m : MeasurableSpace Y} [m₀ : MeasurableSpace Y] {n : ℕ} (q : H →L[ℂ] ℂ) (W : Y → Slot H)
    (P : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (P i)]
    (Pbar : Measure Y) [IsProbabilityMeasure Pbar]
    (hp : Measure.sum P = (n:ℝ≥0∞) • Pbar) (hn : 0 < n)
    (hW : ∀ i, Integrable W (P i)) (hm : m ≤ m₀)
    (ε γ w r : Y → ℝ) (σ G : ℝ)
    (hscore : ∀ y, q (W y).1 = ((w y * (ε y + r y) : ℝ) : ℂ))
    (hε : MemLp ε 2 Pbar) (hγ : MemLp γ ∞ Pbar) (hr : MemLp r 2 Pbar)
    (hw : MemLp w ∞ Pbar) (hG : ∀ᵐ y ∂Pbar, ‖w y‖ ≤ G)
    (hγm : StronglyMeasurable[m] γ) (hwm : StronglyMeasurable[m] w)
    (hrm : StronglyMeasurable[m] r) (h0 : Pbar[ε | m] =ᵐ[Pbar] 0)
    (hv : Pbar[fun y => (ε y)^2 | m] ≤ᵐ[Pbar] fun _ => σ^2)
    (μ : Measure ℂ) (B : ℝ) (hμ : PhaseLaw μ B) : Prop :=
    (n:ℝ) * (∫ z, ‖Fj q W P 0 (fun i => (z i).1, fun i => (z i).2) -
      (∑ i, ((ε (z i).1 * γ (z i).1 : ℝ) : ℂ) * (z i).2) / (n:ℂ)‖^2
        ∂Measure.pi (fun i => (P i).prod μ)) ≤
      (∫ z, ‖z‖^2 ∂μ) * (σ^2 * (∫ y, (w y - γ y)^2 ∂Pbar) +
        G^2 * ∫ y, (r y)^2 ∂Pbar)

-- ---- \ref{sec:argument} Column expansion given separate error bounds ----
-- > Thus each column contributes $\hat P Z\gamma\varepsilon$ to first order.
-- The joint-law implication given the deterministic identities and separate bounds on the operator, signal, nonlinear terms, first term, bias and targets.
-- proved by: prove_column_contribution from ShortPhase.ReaderProof
def column_contribution {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {M : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (M n)]
    {Y H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace Y] (P : ∀ n, Fin n → Measure Y) (W : ℕ → Y → Slot H)
    (z : ∀ n, Ω n → (Fin n → Y) × (Fin n → ℂ))
    (Q : H →L[ℂ] ℂ) (q : ℕ → H →L[ℂ] ℂ)
    (A : ∀ n, Ω n → H →L[ℂ] H) (S : ℕ → H →L[ℂ] H)
    (h : ∀ n, Ω n → H) (b : ℕ → ℂ)
    (d s error : ∀ n, Ω n → ℂ) {C : ℝ} (hc : 0 < C)
    (hq : ∀ᶠ n in atTop, ‖q n‖ ≤ C ∧ IsUnit (S n) ∧ ∀ v, Q (S n v) = q n v)
    (he : ∀ᶠ n in atTop, ∀ w, ‖deviation (W n) (P n) (z n w)‖ ≤ 1/2 →
      S n * A n w * S n = 1 + deviation (W n) (P n) (z n w) ∧
      S n (A n w (h n w)) = signal (W n) (P n) (z n w) ∧
      error n w = Q (h n w) - b n + d n w)
    (hd : Tendsto (fun n => (M n).real {w | 1/2 < ‖deviation (W n) (P n) (z n w)‖})
      atTop (𝓝 0))
    (hz : vanishes M (fun n w => ‖signal (W n) (P n) (z n w)‖))
    (ht : vanishes M (fun n w => √(n:ℝ)*‖nonlinear (q n) (W n) (P n) (truncation n) (z n w)‖))
    (hf : vanishes M (fun n w => √(n:ℝ)*‖Fj (q n) (W n) (P n) 0 (z n w) - s n w‖))
    (hb : Tendsto (fun n : ℕ => √(n:ℝ)*‖b n‖) atTop (𝓝 0))
    (hx : vanishes M (fun n w => √(n:ℝ)*‖d n w‖)) : Prop :=
    vanishes M (fun n w => √(n:ℝ)*‖error n w - s n w‖)

-- ---- \ref{eq:efficient} Averaging four expansions with vanishing failure probabilities ----
-- > \widehat\psi-\psi=(\hat Q-\bar Q)\mu+\hat P\gamma\varepsilon
-- > +o_p(n^{-1/2}).
-- From the individual column contributions and failure probabilities. No independence among the four columns is assumed.
-- proved by: prove_four_conclusion from ShortPhase.ReaderProof
def four_conclusion {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {M : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (M n)] (s : ∀ n, Ω n → Fin n → ℝ) (u : ∀ n, Ω n → Fin n → Fin 4 → ℝ)
    (hu : ∀ n i, MeasurePreserving (fun w => u n w i) (M n) unifS3)
    (fit : Fin 4 → ∀ n, Ω n → ℂ) (y : ∀ n, Ω n → ℝ) (ψ : ℝ)
    (h : ∀ a, vanishes M (fun n w => √(n:ℝ) * ‖fit a n w - (y n w : ℂ) -
      phased (s n w) (fun i => phaseCol a (u n w i))‖))
    (fail : Fin 4 → ∀ n, Set (Ω n))
    (hf : ∀ a, Tendsto (fun n => (M n).real (fail a n)) atTop (𝓝 0))
    (estimate : ∀ n, Ω n → ℝ)
    (he : ∀ n w, (∀ a, w ∉ fail a n) → estimate n w = 1/4 * ∑ a, (fit a n w).re) : Prop :=
    vanishes M (fun n w => √(n:ℝ) *
      |(estimate n w - ψ) - ((y n w - ψ) + unphased (s n w))|)

-- ---- \ref{sec:argument} Second moment of the extra one-solve score ----
-- > n\E\bigl|\hat P\{(\bar Z-1)\gamma\varepsilon\}\bigr|^2
-- > &=\E(\bar Z-1)^2\,\bar P\gamma^2\varepsilon^2\longrightarrow0.
-- One-solve second moment, with s = γ ε. The limit uses excursions.
-- proved by: prove_one_solve_score from ShortPhase.ReaderProof
def one_solve_score {X : Type*} [MeasurableSpace X] {n : ℕ} (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (Pbar : Measure X) (hp : Measure.sum P = (n : ℝ≥0∞) • Pbar)
    (s : X → ℝ) (hs : MemLp s 2 Pbar)
    {a : ℝ} (ha : 0 < a) (h : a ≤ 1/4) (hn : 0 < n) : Prop :=
    (n : ℝ) * (∫ b, ((∑ i, s (b i).1 * ((b i).2.re-1)) / n)^2
      ∂Measure.pi (fun i => (P i).prod (oneLaw a))) =
      delta a * ((1/a)^2 - 1) * (∫ x, s x^2 ∂Pbar)

-- ---- \ref{eq:efficient} Real part of a single column given its expansion ----
-- > \widehat\psi-\psi=(\hat Q-\bar Q)\mu+\hat P\gamma\varepsilon
-- > +o_p(n^{-1/2}).
-- From the individual column contribution. The extra noise term is handled here with the actual marginal of the one-solve law.
-- proved by: prove_one_conclusion from ShortPhase.ReaderProof
def one_conclusion {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {M : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (M n)] {X : Type*} [MeasurableSpace X]
    (P : ∀ n, Fin n → Measure X) [∀ n i, IsProbabilityMeasure (P n i)]
    (Pbar : Measure X) (hp : ∀ n, Measure.sum (P n) = (n:ℝ≥0∞) • Pbar)
    (s : X → ℝ) (hs : MemLp s 2 Pbar) (a : ∀ n, Ω n → Fin n → X × ℂ)
    (ha : ∀ᶠ n in atTop, MeasurePreserving (a n) (M n)
      (Measure.pi (fun i => (P n i).prod (oneLaw (radius n)⁻¹))))
    (fit : ∀ n, Ω n → ℂ) (y : ∀ n, Ω n → ℝ) (ψ : ℝ)
    (h : vanishes M (fun n w => √(n:ℝ) * ‖fit n w - (y n w : ℂ) -
      phased (fun i => s (a n w i).1) (fun i => (a n w i).2)‖)) : Prop :=
    vanishes M (fun n w => √(n:ℝ) *
      |((fit n w).re - ψ) - ((y n w - ψ) + unphased (fun i => s (a n w i).1))|)

-- ---- \ref{lem:population} ----
-- > Under the hypotheses of Theorem~\ref{thm:phase} apart from the choice of penalty, $S_\eta$ is a contraction on both $L_2(\bar P_X)$ and $\hh$ for every $\eta>0$, and $S_\eta f\to f$ in $L_2(\bar P_X)$ as $\eta\downarrow0$ for every $f\in L_2(\bar P_X)$.
-- > At the penalty~\eqref{eq:eta},~\eqref{eq:rates} holds.
-- Both contractions, the strong limit and all three rates. The leverage input is the equivalent variational form at every section.
-- proved by: prove_full_population from ShortPhase.ReaderProof
def full_population {X H : Type*} [MeasurableSpace X] [Nonempty X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Measure X) [IsProbabilityMeasure P] (K : X → H)
    (hm : AEStronglyMeasurable K P) (hk : Integrable (fun x => ‖K x‖^2) P)
    (hK : ∀ v, (∀ x, ⟪v,K x⟫ = 0) → v = 0)
    (hd : DenseRange (Jop P K hm hk))
    {α κ τ c D : ℝ} (ha : 0 < α) (ha' : α < 1) (hc : 0 < c) (hD : 0 ≤ D)
    (L : ℝ → ℝ) (hL : ∀ t, 0 < t → t ≤ 1 → 0 ≤ L t ∧ L t ≤ D*t^(-α))
    (hev : ∀ t, 0 < t → t ≤ 1 → ∀ x v,
      ⟪v,K x⟫^2 ≤ L t*(‖Jop P K hm hk v‖^2+t*‖v‖^2))
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h : α < κ+τ) : Prop :=
    let J := Jop P K hm hk
    ∃ (fit : Lp ℝ 2 P → ℝ → H) (ι : Type) (E : Eig J ι),
    (∀ u t, 0 < t → Normal J t u (fit u t)) ∧
    (∀ u t, 0 < t → ‖J (fit u t)‖ ≤ ‖u‖) ∧
    (∀ v t, 0 < t → ‖fit (J v) t‖ ≤ ‖v‖) ∧
    (∀ u, Tendsto (fun t => J (fit u t)) (𝓝[>] 0) (𝓝 u)) ∧
    ∀ γ μ : Lp ℝ 2 P,
    γ ∈ Set.range (powerMap E hd (κ/2) (div_nonneg hκ zero_le_two)) →
    μ ∈ Set.range (powerMap E hd (τ/2) (div_nonneg ht zero_le_two)) →
    let η := penalty c α
    (∀ᶠ n in atTop, L (η n) ≤ (D/c^α)*n/(log (n:ℝ))^3) ∧
    Tendsto (fun n => weightSize K γ (fit γ) (η n) * ‖μ-J (fit μ (η n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => √(n:ℝ) * |⟪γ,μ-J (fit μ (η n))⟫|) atTop (𝓝 0)

-- ---- \ref{lem:population} Trace identity after proving countability ----
-- > For any orthonormal basis $\{h_\beta\}$ of $\hh$, Tonelli's theorem gives $\sum_\beta\|Jh_\beta\|_2^2=\bar P K(X,X)<\infty$, so $T=JJ^*$ is positive and trace-class on $L_2(\bar P_X)$; because $J$ has dense range, $\ker T=\ker J^*=\{0\}$.
-- Only the equality of the two trace expressions, with countability derived first.
-- proved by: prove_integrated_trace from ShortPhase.ReaderProof
def integrated_trace {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace X] [CompleteSpace H] (P : Measure X) (K : X → H) (e : HilbertBasis ι ℝ H)
    (hd : Integrable (fun x => ‖K x‖^2) P)
    (hi : ∀ i, Integrable (fun x => ‖⟪e i,K x⟫‖^2) P)
    (S : ℕ → H →L[ℝ] H) (ρ L : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n) (hs : ∀ n x y, ⟪S n x,y⟫ = ⟪x,S n y⟫)
    (hinv : ∀ v : H, (∫ x, ‖⟪v,K x⟫‖^2 ∂P) = 0 → ∀ n, S n (S n (ρ n • v)) = v)
    (hL : ∀ n x, ‖S n (K x)‖^2 ≤ L n)
    (ht : Tendsto (fun n => ρ n * L n) atTop (𝓝 0))
    (hK : ∀ w, (∀ x, ⟪w,K x⟫ = 0) → w = (0 : H)) : Prop :=
    (∑' i, ∫ x, ‖⟪e i,K x⟫‖^2 ∂P) = ∫ x, ‖K x‖^2 ∂P

-- ---- \ref{eq:objective} Objective value and minimum given the normal equation ----
-- > \begin{equation}\label{eq:objective}
-- > \langle f,(I-S_\eta)f\rangle_2
-- > =\|f-S_\eta f\|_2^2+\eta\|RJ^*f\|_\hh^2
-- > =\inf_{h\in\hh}\{\|f-Jh\|_2^2+\eta\|h\|_\hh^2\}.
-- proved by: prove_ridge_objective from ShortPhase.ReaderProof
def ridge_objective {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (J : H →L[ℝ] F)
    (η : ℝ) (hp : 0 < η) (f : F) (h : H) (hn : Normal J η f h) : Prop :=
    ⟪f,f-J h⟫ = ‖f-J h‖^2 + η * ‖h‖^2 ∧
    (∀ v, ‖f-J h‖^2 + η * ‖h‖^2 ≤ ‖f-J v‖^2 + η * ‖v‖^2) ∧ ‖J h‖ ≤ ‖f‖

-- ---- \ref{eq:approx} Squared bias bound from the two objectives ----
-- > |\bar P\gamma r|&\le
-- > \langle\gamma,(I-S_\eta)\gamma\rangle_2^{1/2}
-- > \langle\mu,(I-S_\eta)\mu\rangle_2^{1/2}
-- The first inequality, squared. The separate spectral bound is spectral_objective.
-- proved by: prove_product_inequality from ShortPhase.ReaderProof
def product_inequality {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (J : H →L[ℝ] F)
    (η : ℝ) (hp : 0 < η) (f g : F) (h k : H) (hf : Normal J η f h) (hg : Normal J η g k) : Prop :=
    ⟪f,g-J k⟫^2 ≤ ⟪f,f-J h⟫ * ⟪g,g-J k⟫

-- ---- \ref{lem:population} Pointwise bound for the fitted density ratio ----
-- > Summing over the $\bar l+2$ pieces bounds $\sup_x|\gamma_\eta(x)|$ by a constant times $\|\gamma\|_{[\hh]^{\kappa_\gamma}}$ when $\kappa_\gamma>\alpha$ (where $\sum_{l=1}^{\bar l} 2^{l(\alpha-\kappa_\gamma)/2}$ converges geometrically and $\eta^{(\kappa_\gamma-\alpha)/2}\le 1$), by a constant times $(1+\log(1/\eta))\|\gamma\|_{[\hh]^{\kappa_\gamma}}$ when $\kappa_\gamma=\alpha$, and by a constant times $\eta^{-(\alpha-\kappa_\gamma)/2}\|\gamma\|_{[\hh]^{\kappa_\gamma}}$ when $\kappa_\gamma<\alpha$.
-- The pointwise bound used for G. Here κ is the order of the density ratio. Scales are indexed by penalties.
-- proved by: prove_uniform_weight from ShortPhase.ReaderProof
def uniform_weight {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : H →L[ℝ] F) (f : F) (h : ℝ → H) (K : H)
    (hn : ∀ t, 0 < t → Normal J t f (h t))
    {κ α D N : ℝ} (hk : 0 ≤ κ) (hD : 0 ≤ D)
    (hobj : ∀ t, 0 < t → ⟪f,f-J (h t)⟫ ≤ t^κ * N^2)
    (heval : ∀ ρ, 0 < ρ → ρ ≤ 1 → ∀ v, ⟪v,K⟫^2 ≤ D * ρ^(-α) * (‖J v‖^2 + ρ*‖v‖^2))
    {η : ℝ} (hp : 0 < η) (hu : η ≤ 1) : Prop :=
    |⟪h η,K⟫| ≤ √(D * (‖J (h 1)‖^2 + ‖h 1‖^2)) + √(2*D*N^2) * scaleFactor ((κ-α)/2) η

-- ---- \ref{lem:population} Rates given the inverse square root identities ----
-- > Under the hypotheses of Theorem~\ref{thm:phase} apart from the choice of penalty, $S_\eta$ is a contraction on both $L_2(\bar P_X)$ and $\hh$ for every $\eta>0$, and $S_\eta f\to f$ in $L_2(\bar P_X)$ as $\eta\downarrow0$ for every $f\in L_2(\bar P_X)$.
-- > At the penalty~\eqref{eq:eta},~\eqref{eq:rates} holds.
-- Rates with the inclusion into L², square-root identities and all-section leverage bound. The basis and power ranges are constructed here.
-- proved by: prove_inclusion_rates from ShortPhase.ReaderProof
def inclusion_rates {X H : Type*} [MeasurableSpace X] [Nonempty X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : Measure X) [IsProbabilityMeasure P] (K : X → H)
    (hm : AEStronglyMeasurable K P) (hk : Integrable (fun x => ‖K x‖^2) P)
    (hK : ∀ v, (∀ x, ⟪v,K x⟫ = 0) → v = 0)
    (hd : DenseRange (Jop P K hm hk)) (S : ℝ → H →L[ℝ] H)
    (hs : ∀ t, 0 < t → ∀ v w, ⟪S t v,w⟫ = ⟪v,S t w⟫)
    (hl : ∀ t, 0 < t → ∀ v, S t (S t (Cint P K v + t • v)) = v)
    (hr : ∀ t, 0 < t → ∀ v, Cint P K (S t (S t v)) + t • S t (S t v) = v)
    (L : ℝ → ℝ) (hb : ∀ t, 0 < t → t ≤ 1 → ∀ x, ‖S t (K x)‖^2 ≤ L t)
    {α κ τ c D : ℝ} (ha : 0 < α) (ha' : α < 1) (hc : 0 < c) (hD : 0 ≤ D)
    (hL : ∀ t, 0 < t → t ≤ 1 → L t ≤ D*t^(-α))
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h : α < κ+τ) : Prop :=
    let J := Jop P K hm hk
    ∃ (ι : Type) (E : Eig J ι), ∀ γ μ : Lp ℝ 2 P,
    γ ∈ Set.range (powerMap E hd (κ/2) (div_nonneg hκ zero_le_two)) →
    μ ∈ Set.range (powerMap E hd (τ/2) (div_nonneg ht zero_le_two)) →
    let η := penalty c α
    let g := fun t => S t (S t (adj J γ))
    let f := fun t => S t (S t (adj J μ))
    (∀ᶠ n in atTop, L (η n) ≤ (D/c^α)*n/(log (n:ℝ))^3) ∧
    Tendsto (fun n => weightSize K γ g (η n) * ‖μ-J (f (η n))‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => √(n:ℝ) * |⟪γ,μ-J (f (η n))⟫|) atTop (𝓝 0)

-- ---- \ref{lem:matern} Change of scale given the local evaluation bound ----
-- > Taking $\rho=\eta^{1/(2s)}$ for $0<\eta\le 1$ and substituting $h=R^{1/2}z$ gives
-- Here z is the evaluation, a and b are the squared L² and kernel norms, and t is the penalty.
-- The local inequality and the Sobolev embedding remain analytic inputs.
-- proved by: prove_leverage_scale from ShortPhase.ReaderProof
def leverage_scale {s d D a b z : ℝ} (hs : 0 < s) (hd : 0 < d) (hD : 1 ≤ D)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → z^2 ≤ D * ρ^(-d) * (a + ρ^(2*s) * b))
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) : Prop :=
    1 ≤ D * t^(-(d/(2*s))) ∧ z^2 ≤ D * t^(-(d/(2*s))) * (a + t * b)

-- ---- \ref{lem:concentration} Both tail bounds from the whitened kernel ----
-- > \|\widehat M-M\|=O_p(\sqrt{L\log n/n})
-- > \qquad\text{and}\qquad \|\Delta\|=O_p(B\sqrt{L\log n/n}).
-- The population diagonalization follows from the inclusion here. The complex extensions are identified by their two real components.
-- proved by: prove_kernel_concentration from ShortPhase.ReaderProof
def kernel_concentration {X H E : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (Pbar : Measure X) [IsProbabilityMeasure Pbar] (hp : Measure.sum P = (n:ℝ≥0∞) • Pbar)
    (ν : Fin n → Measure ℂ) [∀ i, IsProbabilityMeasure (ν i)]
    (K : X → H) (hkm : StronglyMeasurable K) (hk : Integrable (fun x => ‖K x‖^2) Pbar)
    (hJ : Function.Injective (Jop Pbar K hkm.aestronglyMeasurable hk))
    (S : H →L[ℝ] H) {η : ℝ} (hη : 0 < η) (hs : ∀ v w, ⟪S v,w⟫ = ⟪v,S w⟫)
    (hleft : ∀ v, S (S (Cint Pbar K v + η • v)) = v)
    (hright : ∀ v, Cint Pbar K (S (S v)) + η • S (S v) = v)
    (B L : ℝ) (hn : 0 < (n:ℝ)) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hb : ∀ i, ∀ᵐ z ∂ν i, ‖z‖ ≤ B) (hz : ∀ i, (∫ z, z ∂ν i) = 1)
    (hl : ∀ x, ‖S (K x)‖^2 ≤ L) (hlog : 1 ≤ log n) (hx : L*log n ≤ n)
    (U V : (Fin n → X × ℂ) → E →L[ℂ] E) (re im : E → H)
    (hv : ∀ v, ‖v‖^2 = ‖re v‖^2 + ‖im v‖^2)
    (hu : ∀ z, extendsReal (opError (S ∘ K) Complex.re 1 Pbar z) (U z) re im)
    (hw : ∀ z, extendsReal (opError (S ∘ K) Complex.im 0 Pbar z) (V z) re im) : Prop :=
    let Q := Measure.pi fun i => (P i).prod (ν i)
    Q.real {z | 5*√(L*log (n:ℝ)/n) < ‖opError (S ∘ K) (fun _ => 1) 1 Pbar z‖} ≤ 4/(n:ℝ) ∧
    Q.real {z | 10*B*√(L*log (n:ℝ)/n) < ‖U z + Complex.I • V z‖} ≤ 8/(n:ℝ)

-- ---- \ref{lem:concentration} Two tail bounds given a diagonalization ----
-- > \|\widehat M-M\|=O_p(\sqrt{L\log n/n})
-- > \qquad\text{and}\qquad \|\Delta\|=O_p(B\sqrt{L\log n/n}).
-- Finite probability bounds for the two fluctuations, given the diagonalization and the real and imaginary parts of Δ.
-- proved by: prove_operator_tails from ShortPhase.ReaderProof
def operator_tails {H E X ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace X] {n : ℕ} [Countable ι] (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (Pbar : Measure X) [IsProbabilityMeasure Pbar] (hp : Measure.sum P = (n:ℝ≥0∞) • Pbar)
    (ν : Fin n → Measure ℂ) [∀ i, IsProbabilityMeasure (ν i)]
    (u : X → H) (hu : StronglyMeasurable u)
    (b : HilbertBasis ι ℝ H) (l : ι → ℝ) (B L : ℝ)
    (hn : 0 < (n:ℝ)) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hb : ∀ i, ∀ᵐ z ∂ν i, ‖z‖ ≤ B) (hz : ∀ i, (∫ z, z ∂ν i) = 1)
    (hl : ∀ x, ‖u x‖^2 ≤ L)
    (hm : ∀ v, (∫ x, ⟪u x,v⟫^2 ∂Pbar) ≤ ‖v‖^2)
    (hd : ∀ v, (∫ x, ⟪u x,v⟫^2 ∂Pbar) = ∑' j, l j * (b.repr v j)^2)
    (hlog : 1 ≤ log n) (hx : L*log n ≤ n)
    (U V : (Fin n → X × ℂ) → E →L[ℂ] E) (re im : E → H)
    (hv : ∀ v, ‖v‖^2 = ‖re v‖^2 + ‖im v‖^2)
    (hu' : ∀ z, extendsReal (opError u Complex.re 1 Pbar z) (U z) re im)
    (hw' : ∀ z, extendsReal (opError u Complex.im 0 Pbar z) (V z) re im) : Prop :=
    let Q := Measure.pi fun i => (P i).prod (ν i)
    Q.real {z | 5*√(L*log (n:ℝ)/n) < ‖opError u (fun _ => 1) 1 Pbar z‖} ≤ 4/(n:ℝ) ∧
    Q.real {z | 10*B*√(L*log (n:ℝ)/n) < ‖U z + Complex.I • V z‖} ≤ 8/(n:ℝ)

-- ---- \ref{lem:concentration} Invertibility of the normal operator ----
-- > On $\|\Delta\|<1$ the normal operator in~\eqref{eq:avg-normal} is invertible, as is the matrix in~\eqref{eq:cp} for nonzero multipliers.
-- Here W is the weighted covariance, C is its mean and S² is the inverse of C + ηI.
-- proved by: prove_normal_solution from ShortPhase.ReaderProof
def normal_solution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (S C W : H →L[ℂ] H) (η : ℂ)
    (hl : S * S * (C + η • 1) = 1) (hr : (C + η • 1) * (S * S) = 1)
    (h : ‖S * (W-C) * S‖ < 1) : Prop :=
    IsUnit (W + η • 1)

-- ---- \ref{lem:concentration} Gram invertibility from injectivity of the normal operator ----
-- > On $\|\Delta\|<1$ the normal operator in~\eqref{eq:avg-normal} is invertible, as is the matrix in~\eqref{eq:cp} for nonzero multipliers.
-- The finite matrix implication given injectivity of the normal operator, invertible D and nonzero Gram penalty d.
-- proved by: prove_gram_inverse from ShortPhase.ReaderProof
def gram_inverse {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] (U : H →ₗ[ℂ] F) (V : F →ₗ[ℂ] H) (D : F ≃ₗ[ℂ] F)
    (d : ℂ) (hd : d ≠ 0)
    (h : ∀ x, V (D (U x)) + d • x = 0 → x = 0) : Prop :=
    Function.Bijective (fun a => U (V a) + d • D.symm a)

-- ---- \ref{prop:failure} Both phase estimates for the example at unit Gram penalty ----
-- > Suppose the covariates in both samples are i.i.d.\ with this density, $Y=\mu(X)$ and $m=n$.
-- > Let the kernel be periodic with Fourier eigenvalues $(1+k^2)^{-3/4}$ and the Gram penalty be $n\eta=1$.
-- > At the same penalty both phase estimates satisfy~\eqref{eq:efficient}.
-- The specified density, periodic kernel and regression. The divergence of ordinary ridge remains open in Lean.
-- proved by: prove_periodic_phase from ShortPhase.ReaderProof
def periodic_phase : Prop :=
    let laws := fun n (_ : Fin n) => circleLaw
    let ψ := ∫ x, multiScaleF x ∂circleLaw
    efficient laws excursion id laws (fun _ => 0) multiScaleF ψ
      (fun n => oneEstimate kernelSection id multiScaleF (unitPenalty n)) ∧
    efficient laws (fun _ => unifS3) id laws (fun _ => 0) multiScaleF ψ
      (fun n => fourEstimate kernelSection id multiScaleF (unitPenalty n))

-- ---- \ref{prop:failure} Noiseless phase estimates given kernel hypotheses ----
-- > Suppose the covariates in both samples are i.i.d.\ with this density, $Y=\mu(X)$ and $m=n$.
-- > Let the kernel be periodic with Fourier eigenvalues $(1+k^2)^{-3/4}$ and the Gram penalty be $n\eta=1$.
-- > At the same penalty both phase estimates satisfy~\eqref{eq:efficient}.
-- Only the phase conclusion. This uses the kernel assumptions from the circle case and a constant function in the kernel space.
-- proved by: prove_unit_phase from ShortPhase.ReaderProof
def unit_phase {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : Measure X) [IsProbabilityMeasure P] (K : X → H)
    (hkm : StronglyMeasurable K) (hk : Integrable (fun t => ‖K t‖^2) P)
    (hK : ∀ v, (∀ t, ⟪v,K t⟫ = 0) → v = 0)
    (hd : DenseRange (Jop P K hkm.aestronglyMeasurable hk))
    (hc : ∃ v, ∀ t, ⟪K t,v⟫ = 1)
    {α D : ℝ} (ha : α < 1) (hD : 0 < D)
    (L : ℝ → ℝ) (hL : ∀ t, 0 < t → t ≤ 1 → 1 ≤ L t ∧ L t ≤ D*t^(-α))
    (hev : ∀ t, 0 < t → t ≤ 1 → ∀ x v,
      ⟪v,K x⟫^2 ≤ L t*(‖Jop P K hkm.aestronglyMeasurable hk v‖^2+t*‖v‖^2))
    (μ : X → ℝ) (hμ : Measurable μ) (hμ₂ : MemLp μ 2 P) : Prop :=
    let laws := fun n (_ : Fin n) => P
    let ψ := ∫ t, μ t ∂P
    efficient laws excursion id laws (fun _ => 0) μ ψ
      (fun n => oneEstimate K id μ (unitPenalty n)) ∧
    efficient laws (fun _ => unifS3) id laws (fun _ => 0) μ ψ
      (fun n => fourEstimate K id μ (unitPenalty n))

-- ---- \ref{sec:failure} Density bounds and weighted cosine sum ----
-- > We choose $N_j=2^{4^j}$ so that $N_{j+1}=N_j^4$.
-- > With $c_j=2^{-j}$ and $\delta=10^{-6}$, the density and regression are
-- > q(x)&=1+\sum_{j\ge1}\epsilon_j\cos(2\pi N_jx)
-- > &&\text{where }\epsilon_j=\delta c_j,\\
-- > f(x)&=\sum_{j\ge1}u_j(x)
-- > &&\text{where }u_j(x)=F_j\cos(2\pi N_jx)
-- > \quad\text{and}\quad F_j=c_j\lambda_{N_j}^{1/8}.
-- > Both series converge uniformly and $P(dx)=q(x)\,dx$ has continuous density between $1-\delta$ and $1+\delta$.
-- > Since $F_j^2(1+N_j^2)^{3/16}=c_j^2$, we have $\|f\|_{H^{3/16}}^2=\sum_j c_j^2/2$.
-- Periodic representatives on the unit interval. The last equality concerns the weighted cosine amplitude sum with the cosine factor one half.
-- proved by: prove_periodic_inputs from ShortPhase.ReaderProof
def periodic_inputs : Prop :=
    IsProbabilityMeasure circleLaw ∧ Continuous densityChange ∧ Function.Periodic densityChange 1 ∧
    (∀ x, 1-1/1000000 ≤ 1+densityChange x ∧ 1+densityChange x ≤ 1+1/1000000) ∧
    Continuous multiScaleF ∧ Function.Periodic multiScaleF 1 ∧ (∀ x, |multiScaleF x| ≤ 1) ∧
    HasSum (fun m : ℕ => (modeAmp (m+1))^2 *
      (1 + (dyadicFreq (m+1) : ℝ)^2)^((3:ℝ)/16) / 2) (1/6)

-- ---- \ref{sec:failure} Sign and size of the linear coefficient ----
-- > &\qquad=\frac{\epsilon_j F(1-t_N)}2\{\mathcal N-t_0\mathcal N-A_N\}\\
-- > &\qquad=-\frac{\epsilon_j F(1-t_N)}2\{A_N-\eta t_0\mathcal N\}.
-- > For $0\le k\le N$ we have $t_k\ge1/3$ and $t_{k+N}\ge1/7$, so $A_N\ge N/21$.
-- > Splitting the sum for $\mathcal N$ at $N$ and bounding $\sum_{k>N}k^{-3/2}\le2N^{-1/2}$ gives $\mathcal N\le20N$ for large $N$.
-- > Hence $A_N-\eta t_0\mathcal N\ge\mathcal N/840$ for large $N$, and $1-t_N\ge1/3$ makes the degree-one term at most $-\epsilon_jF\mathcal N/5040$.
-- The sign and size of the displayed coefficient, including the ordinary multiplier at frequency zero. The integral identity giving this coefficient is separate.
-- proved by: prove_linear_coefficient from ShortPhase.ReaderProof
def linear_coefficient {N : ℕ} (hN : 840 ≤ N) {ε F : ℝ} (he : 0 ≤ ε) (hf : 0 ≤ F) : Prop :=
    let t := selectedPenalty N
    let M := ordinaryTrace t
    let A := modeOverlap t N
    ε*F*(1-ordinaryMode t (N:ℤ))/2 * (M-ordinaryMode t 0*M-A) ≤ -(ε*F*M/5040)

-- ---- \ref{sec:failure} Degree required to cancel a missing frequency ----
-- > Without such a factor, later frequencies are even multiples of $N$, so earlier frequencies must together contribute at least $N$ in absolute value to cancel the regression frequency.
-- > Each is at most $N_{j-1}$, which requires $p\ge N/N_{j-1}$.
-- The density factors may have either sign and arbitrarily large frequencies. Their total must be plus or minus the selected frequency.
-- proved by: prove_separated_modes from ShortPhase.ReaderProof
def separated_modes {j p : ℕ} (hj : 1 ≤ j) (h : omitsCurrent j p) : Prop :=
    dyadicFreq j ≤ p * dyadicFreq (j-1)

-- ---- \ref{sec:failure} Sign of the series given bounds at each degree ----
-- > Higher powers cannot change the sign.
-- > Choosing a position for a density factor at $\pm N$ bounds the total absolute integral of terms containing one by $(2p+1)pF\mathcal N\epsilon_j\delta^{p-1}$.
-- > Since $20\delta<1/(2\cdot5040)$, the degree-one term determines the sign.
-- Given the bounds for each degree and the support condition for a nonzero term without the selected density factor, sum all degrees and bound the result. The index m denotes degree m+2.
-- proved by: prove_summed_sign from ShortPhase.ReaderProof
def summed_sign {j : ℕ} (hj : 2 ≤ j) (a b : ℕ → ℝ) : Prop :=
    let N := dyadicFreq j
    let t := selectedPenalty N
    let M := ordinaryTrace t
    let A := modeOverlap t N
    let F := modeAmp j
    let U := currentAmp j*(F*M)
    (∀ m, |a m| ≤ (2*((m:ℝ)+2)+1)*((m:ℝ)+2)*U*densityScale^(m+1)) →
    (∀ m, |b m| ≤ (2*((m:ℝ)+2)+1)*(F*M)*densityScale^(m+2)) →
    (∀ m, b m ≠ 0 → omitsCurrent j (m+2)) →
    Summable a ∧ Summable b ∧
    currentAmp j*F*(1-ordinaryMode t (N:ℤ))/2 * (M-ordinaryMode t 0*M-A) +
      (∑' m, a m) + (∑' m, b m) ≤ -(U/10080)

-- ---- \ref{sec:failure} Divergence of the deterministic scale only ----
-- > We take $n=n_j=\lfloor\lambda_N^{-1}\rfloor$, so $\lambda_N/2\le\eta\le2\lambda_N$ for large $j$.
-- > We show that $-\E\mathcal D\asymp D_j$ for $D_j=\epsilon_jF_jN_j/n_j$.
-- > \qquad\text{and}\qquad \sqrt{n_j}D_j\asymp\epsilon_jc_jN_j^{1/16}\longrightarrow\infty
-- The deterministic sequence D at the exact floor sample size. This statement alone does not control the ridge fit.
-- proved by: prove_growth_of_scale from ShortPhase.ReaderProof
def growth_of_scale : Prop :=
    Tendsto (fun j => selectedSize (dyadicFreq j)) atTop atTop ∧
    Tendsto (fun j => √(selectedSize (dyadicFreq j):ℝ) * driftScale j) atTop atTop

-- ---- \ref{sec:boundary} Baire argument from local failure and continuity ----
-- > The functions converge in both norms to the same admissible $f_*$, since both norms imply $L_2$ convergence and the total change is at most $1/4$.
-- > For each $i$ this leaves $q_{n_i}(f_*)\ge3/4-\sum_{j>i}2^{-j-2}\ge1/2$, contradicting the supposed expansion at $f_*$.
-- Extraction from local failure and continuity. The statistical premises are separate.
-- proved by: prove_fixed_law_step from ShortPhase.ReaderProof
def fixed_law_step {X : Type*} [MetricSpace X] [BaireSpace X] [Nonempty X]
    (q : ℕ → X → ℝ) (hc : ∀ n, Continuous (q n))
    (hw : ∀ f : X, ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ n ≥ N, ∃ g, dist g f < r ∧ 3/4 < q n g) : Prop :=
    ∃ f : X, (∃ᶠ n in atTop, 3/4 < q n f) ∧ ¬ Tendsto (fun n => q n f) atTop (𝓝 0)
end ShortPhase

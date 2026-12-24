import SurvivalBlockFit
import SurvivalTrajectoryHilbert
import SurvivalStudentized
import SurvivalHazardFit
import VisitEffFinal
import SomeBounds.Inference.InferencePoisson

/-! Read with spinoff3.tex at 366a30e. The accompanying index identifies the
primitive hypotheses discharged for each statement and the remaining steps. -/

open Filter MeasureTheory ProbabilityTheory Finset Set
open SurvivalTrajectory SurvivalFoldMoments SurvivalEmpirical SurvivalPathAverage SurvivalPathRegularity
open BalancingWeights.Offset (averageLaw)
open scoped Topology RealInnerProductSpace

namespace SurvivalRevised

-- ---- \ref{thm:survival} studentization given score replacement and linearization ----
-- > and whenever $\sigma^2 = \Var(V_i) > 0$, $\sqrt{n}(\hat\psi - \psi)/\hat\sigma \xrightarrow{d} N(0,1)$ with $\hat\sigma^2 = n^{-1}\sum_{i=1}^n (\hat V_i - \hat\psi)^2 \to_p \sigma^2$
/-- Inference after mean-square score replacement and the two-fold
linearization. The reference rows X are uncentered, with target E X. -/
theorem static_inference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (fit : ℕ → ℕ → Ω → ℝ)
    (mfit : ∀ n i, Measurable (fit n i)) (mX : ∀ i, Measurable (X i))
    (hX : MemLp (X 0) 2 P) (ind : iIndepFun X P) (iid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (pos : 0 < variance (X 0) P)
    (replace : TendstoInMeasure P (fun n o => SurvivalStudentized.rowMean n
      (fun i => (fit n i o-X i o)^2)) atTop (fun _ => 0))
    (linear : TendstoInMeasure P (fun (n : ℕ) o =>
      Real.sqrt n * (SurvivalStudentized.rowMean n (fun i => fit n i o) - ∫ u, X 0 u ∂P) -
      (Real.sqrt n)⁻¹ * (∑ i ∈ range n, X i o - n * ∫ u, X 0 u ∂P)) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n o => SurvivalStudentized.rowVar n (fun i => fit n i o))
      atTop (fun _ => variance (X 0) P) ∧
    TendstoInDistribution (fun (n : ℕ) o =>
      Real.sqrt n * (SurvivalStudentized.rowMean n (fun i => fit n i o) - ∫ u, X 0 u ∂P) /
        Real.sqrt (SurvivalStudentized.rowVar n (fun i => fit n i o))) atTop id
      (fun _ => P) (gaussianReal 0 1) :=
  ⟨SurvivalStudentized.feasible_variance (P := P) X fit mfit mX hX ind iid replace,
   SurvivalStudentized.studentized_clt (P := P) X fit mfit mX hX ind iid pos replace linear⟩

-- ---- \ref{app:hazard-estimation} loss and prediction on the tube given the energy bound ----
-- > Inside the resulting uniform tube, Lipschitz continuity of $A'$ and overlap give $\|\hat\lambda - \lambda\|_{\LtP}^2 = O_p(R_\lambda) = o_p(n^{-1/2})$
/-- Loss and hazard prediction for either printed link on the localized
index tube. The only fit input is a bound on its population prediction
energy plus penalty. π compares the at-risk and target measures. -/
theorem hazard_on_tube {Z : Type*} [MeasurableSpace Z] (m ν : Measure Z)
    (t : SurvivalObjective.TimeModel) (f₀ f : Z → ℝ) {b π pen R : ℝ}
    (hπ : 0 < π) (hpen : 0 ≤ pen)
    (tube : ∀ᵐ z ∂m, f₀ z ∈ Icc (-b) b ∧ f z ∈ Icc (-b) b)
    (sqint : Integrable (fun z => (f z-f₀ z)^2) m)
    (energy : (∫ z, (f z-f₀ z)^2 ∂m) + pen ≤ R)
    (overlap : ∀ g : Z → ℝ, Integrable g m → (∀ z, 0 ≤ g z) →
      π*(∫ z, g z ∂ν) ≤ ∫ z, g z ∂m)
    (ilink : Integrable (fun z => (SurvivalObjective.link t (f z) - SurvivalObjective.link t (f₀ z))^2) m) :
    let A := SurvivalObjective.cumulant t
    let link := SurvivalObjective.link t
    let C := SurvivalObjective.upper t b
    (∫ z, A (f z) - A (f₀ z) - link (f₀ z)*(f z-f₀ z) ∂m) + pen ≤ max C 1 * R ∧
    (∫ z, (link (f z)-link (f₀ z))^2 ∂ν) ≤ (2*C)^2/π * R := by
  intro A link C
  have eq (z : Z) : f₀ z+(f z-f₀ z) = f z := by ring
  have curvature := tube.mono fun z hz =>
    SurvivalObjective.model_curvature t (u := f z-f₀ z) hz.1 (by rw [eq]; exact hz.2)
  simp only [eq] at curvature
  have ibound : (∫ z, A (f z)-A (f₀ z)-link (f₀ z)*(f z-f₀ z) ∂m) ≤
      C * ∫ z, (f z-f₀ z)^2 ∂m := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (curvature.mono fun z hz =>
      (mul_nonneg (SurvivalObjective.lower_pos t b).le (sq_nonneg _)).trans hz.1)
      (sqint.const_mul C) (curvature.mono fun _ hz => hz.2)
  have zsq : 0 ≤ ∫ z, (f z-f₀ z)^2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have hs := mul_le_mul_of_nonneg_right (le_max_left C 1) zsq
  have hp := mul_le_mul_of_nonneg_right (le_max_right C 1) hpen
  constructor
  · linarith [mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ max C 1)]
  · have links := tube.mono fun z hz =>
        pow_le_pow_left₀ (abs_nonneg _) (SurvivalHazardFit.hazard_lipschitz t hz.1 hz.2) 2
    have bound := integral_mono_ae ilink (sqint.const_mul ((2*C)^2))
      (by
        filter_upwards [links] with z hz
        simpa only [C,mul_pow,sq_abs] using hz)
    rw [integral_const_mul] at bound
    have cap := (overlap _ ilink (fun _ => sq_nonneg _)).trans
      (bound.trans (mul_le_mul_of_nonneg_left (by linarith : (∫ z, (f z-f₀ z)^2 ∂m) ≤ R) (sq_nonneg _)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
    simpa only [mul_comm π] using cap

-- ---- \ref{cor:bootstrap} conditional normal limit at the population scale given a vanishing refit remainder ----
-- > form $\hat\psi^* = (\sum_i \xi_i)^{-1}\sum_i \xi_i \hat V_i^*$
-- > Then $\sup_t \abs{\P^*(\sqrt{n}(\hat\psi^* - \hat\psi) \le t) - \Phi(t/\sigma)} \to_p 0$
/-- Conditional Poisson multiplier limit at a positive scale. The input
`remainder` measures the difference for the actual self-normalized refit. -/
theorem poisson_refit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (u : (n : ℕ) → Ω n → Fin n → ℝ) (mu : ∀ n i, Measurable fun o => u n o i)
    (oracle : ∀ δ > (0:ℝ), Tendsto (fun n => (P n).real
      {o | ¬ (|∑ i, (u n o i)^2 - 1| ≤ δ ∧ ∀ i, |u n o i| ≤ δ)}) atTop (𝓝 0))
    (ψ : (n : ℕ) → Ω n → ℝ) (scores : (n : ℕ) → Ω n × (Fin n → ℕ) → Fin n → ℝ)
    {σ : ℝ} (_hσ : 0 < σ) :
    let Q := fun n => Measure.pi fun _ : Fin n => poissonMeasure 1
    let oracleSum := fun n (p : Ω n × (Fin n → ℕ)) => ∑ i, u n p.1 i * ((p.2 i:ℝ)-1)
    let refit := fun n (p : Ω n × (Fin n → ℕ)) => Real.sqrt n / σ *
      ((∑ i, (p.2 i:ℝ) * scores n p i)/(∑ i, (p.2 i:ℝ)) - ψ n p.1)
    (∀ n, Measurable (refit n)) →
    InferenceToolkit.VanishesInProbability (fun n => (P n).prod (Q n)) atTop
      (fun n p => refit n p - oracleSum n p) → InferenceToolkit.CondTracks P Q refit := by
  intro Q oracleSum refit measurable_refit remainder
  obtain ⟨lp,mean,var⟩ := InferenceToolkit.poisson_centered
  have clt := InferenceToolkit.condTracks_multiplier (Pd := P) (poissonMeasure 1)
    lp Measurable.of_discrete mean var u oracle
  apply InferenceToolkit.condTracks_of_vanishing_sub (X := oracleSum) clt _ measurable_refit remainder
  intro n
  apply Finset.measurable_sum
  intro i _
  exact ((mu n i).comp measurable_fst).mul
    ((show Measurable (fun j : ℕ => (j : ℝ)-1) from .of_discrete).comp
      ((measurable_pi_apply i).comp measurable_snd))

-- ---- \ref{lem:block-fit} deterministic bound on the localization event ----
-- > \hat N_\eta(\hat f - f_0)^2 + N_\eta(\hat f - f_0)^2 = O_p(R)
/-- Deterministic conclusion on the score, norm comparison and compactness event. -/
theorem time_averaged_fit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (loss pop supNorm : E → ℝ) {N : ℕ} (hN : 0 < N)
    {d η ρ₀ e c s K a C b : ℝ} (hd : 0 < d) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hK : 0 < K) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (large : (s+1)*K + 2 < c*K^2)
    (conv : ConvexOn ℝ univ loss)
    (compare : ∀ h, 0 ≤ pop h ∧ pop h ≤ C*‖h‖)
    (synthesis : ∀ h, supNorm h ≤ a*‖h‖)
    (taylor : ∀ h, supNorm h ≤ b →
      c*‖h‖^2 - (s*Real.sqrt (d/N)+e)*‖h‖ - 2*η*ρ₀^2 ≤ loss h - loss 0)
    (τ : TopologicalSpace E) (compact : @IsCompact E τ {h | loss h ≤ loss 0})
    (lsc : letI := τ; LowerSemicontinuousOn loss {h | loss h ≤ loss 0})
    (tube : a*(K*Real.sqrt (d/N+η*ρ₀^2+e^2)) ≤ b) :
    let R := d/N+η*ρ₀^2+e^2
    (∃ x, ∀ y, loss x ≤ loss y) ∧ ∀ x, loss x ≤ loss 0 →
      ‖x‖^2 + (pop x)^2 ≤ (1+C^2)*K^2*R ∧ supNorm x ≤ a*(K*Real.sqrt R) :=
  SurvivalBlockFit.energy_rate loss pop supNorm hN hd hη hs hK ha hC large conv compare
    synthesis taylor τ compact lsc tube

-- ---- \ref{lem:bellman-hilbert} trajectory fluctuations in A3 given one-person moments ----
-- > so $d_\eta/(n\eta) \to 0$ gives~\emph{(A2)} and~\emph{(A3)}.
/-- Localized score, operator and anchor fluctuations from standardized
one-person moments. The companion covariance estimate is covariance_A2. -/
theorem trajectory_fluctuations {G S : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [CompleteSpace G] [CompleteSpace S] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (Mixed G S)] [BorelSpace (Mixed G S)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (r : (n : ℕ) → Fin n → Ω n → S) (L : (n : ℕ) → Fin n → Ω n → Mixed G S)
    (drift : (n : ℕ) → Fin n → Ω n → G) (η d : ℕ → ℝ) {C K M R : ℝ}
    (mr : ∀ n, PersonMoment (P n) (r n) (C*d n))
    (mL : ∀ n, PersonMoment (P n) (L n) (C*d n))
    (md : ∀ n, PersonMoment (P n) (drift n) (C*d n))
    (hη : ∀ n, 0 < η n) (hK : 0 ≤ K) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (rate : Tendsto (fun n : ℕ => d n/(n*η n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (P n).real {o | ¬ Fluctuations (centeredAverage (P n) (r n) o)
      (centeredAverage (P n) (L n) o) (centeredAverage (P n) (drift n) o)
      (K*Real.sqrt (η n)) M R (ε*Real.sqrt (η n))}) atTop (𝓝 0) :=
  SurvivalTrajectory.fluctuations_A3 P r L drift η d mr mL md hη hK hM hR rate hε

-- ---- \ref{thm:bellman-balancing} A2 given standardized leverage and trace bounds ----
-- > with probability tending to $1$, $|(\hP_{\mathrm{RB}} - \P_{\mathrm{RB}})[R_s w_0\delta^2]| \le \frac{1}{2}\P_{\mathrm{RB}}[R_s w_0\delta^2] + \frac{c_\Gamma\eta_\Gamma}{4}\|\delta\|_\Gamma^2$ for all $\delta \in \Gamma$.
/-- Finite-sample failure probability of the A2 inequality for integrated
record Gram operators in curvature-standardized coordinates. -/
theorem covariance_equivalence {Ω O Z G : Type*} [MeasurableSpace Ω]
    [MeasurableSpace O] [MeasurableSpace Z] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [MeasurableSpace (Square G)] [BorelSpace (Square G)]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (Q : Fin n → Measure O) [∀ i, IsProbabilityMeasure (Q i)] (X : Fin n → Ω → O) (mx : ∀ i, Measurable (X i))
    (law : ∀ i, P.map (X i) = Q i) (ind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (μ : Kernel O Z) [IsFiniteKernel μ] (mass : ∀ o, (μ o).real univ ≤ 1)
    (v : Z → G) (hv : BM v) {η κ d : ℝ} (hη : 0 < η) (hκ : 0 ≤ κ)
    (lev : ∀ z, ‖v z‖^2 ≤ κ/η) (trace : (∫ z, ‖v z‖^2 ∂(μ ∘ₘ averageLaw Q)) ≤ d)
    (pen : G → ℝ) (geo : ∀ h, ‖h‖^2 = ⟪rankOne h,pathTensor (μ ∘ₘ averageLaw Q) v⟫ + pen h) :
    let C := pathTensor (μ ∘ₘ averageLaw Q) v
    let Ĉ := fun o => pathTensor (average fun i => μ (X i o)) v
    P.real {o | ∃ h, ⟪rankOne h,C⟫/2 + pen h/4 <
      |⟪rankOne h,Ĉ o⟫ - ⟪rankOne h,C⟫|} ≤ 16*κ*d/(n*η) :=
  SurvivalTrajectory.covariance_A2 P hn Q X mx law ind μ mass v hv hη hκ lev trace pen geo

-- ---- \ref{prop:bellman-visits} full-history discrete visits only ----
-- > \emph{(Full-history discrete visits.)}
-- > Then at $\eta_\Gamma = \eta = n^{-a}$, $b(\hgamma) = o_p(n^{-1/2})$, $\|\hgamma - \tilde\gamma\|_\Gamma = o_p(1)$, and $\|\hgamma - \griesz\|_\infty = o_p(1)$.
/-- Balancing and weight consistency for full-history visits. With zero running reward, the
two-fold expansion and CLT additionally require every regression fit to be in the mixed
Sobolev space and its error seminorm to be bounded in probability. -/
theorem full_history_visits :
    SurvivalDynamics.BellmanVisits ∧ SurvivalDynamics.BellmanEfficiencyVisits :=
  ⟨SurvivalDynamics.bellmanVisits, SurvivalDynamics.bellmanEfficiencyVisits⟩

-- ---- \ref{thm:bellman-visits-jumps} centered operator tail given the bracket isometry and trace bound ----
-- > a continuous-time bounded-rate covariate jump process
/-- Centering and averaging the compensated person operators. The bracket
isometry and the ridge-normalized exposure trace are explicit inputs.
The same statement applies to the Brownian part of the diffusion theorem. -/
theorem bracket_average_tail {Ω Z G S : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [MeasurableSpace (SurvivalTrajectory.Mixed G S)] [BorelSpace (SurvivalTrajectory.Mixed G S)]
    (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → SurvivalTrajectory.Mixed G S) (ν : Fin n → Measure Z)
    (v : Z → G) (D : Fin n → Fin k → Z → S) {B d t : ℝ} (hB : 0 ≤ B) (ht : 0 < t)
    (mom : ∀ i, MemLp (X i) 2 P) (ind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (eval : ∀ i, ∀ᵐ z ∂ν i, ∑ j, ‖D i j z‖^2 ≤ B)
    (iv : ∀ i, Integrable (fun z => ‖v z‖^2) (ν i))
    (ibr : ∀ i, Integrable (fun z => ∑ j, ‖SurvivalTrajectory.rank (v z) (D i j z)‖^2) (ν i))
    (isometry : ∀ i, (∫ o, ‖X i o‖^2 ∂P) =
      ∫ z, ∑ j, ‖SurvivalTrajectory.rank (v z) (D i j z)‖^2 ∂ν i)
    (trace : (∑ i, ∫ z, ‖v z‖^2 ∂ν i) ≤ n*d) :
    P.real {o | t ≤ ‖SurvivalFoldMoments.centeredAverage P X o‖} ≤ (B*d/n)/t^2 := by
  apply SurvivalTrajectory.person_tail P hn X mom ind _ ht
  calc
    _ ≤ ∑ i, B * ∫ z, ‖v z‖^2 ∂ν i := Finset.sum_le_sum fun i _ =>
      SurvivalTrajectory.bracket_operator_sq P (ν i) (X i) v (D i) (eval i) hB
        (iv i) (ibr i) (isometry i) le_rfl
    _ ≤ B*(n*d) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left trace hB
    _ = _ := by ring

-- ---- \ref{lem:markov-projection} variance inequality given the projection identity ----
-- > Then $\phi_{\mathrm{Markov}}$ is the $L_2(\P)$-orthogonal projection of $\phi_{\mathrm{CAR}}$ onto the Markov coarsening-at-random tangent space $\mathcal{T}_{\mathrm{Markov}} = \mathcal{T}_0 \oplus \mathcal{T}_{\mathrm{trans}} \oplus \mathcal{T}_{\mathrm{fail}} \oplus \mathcal{T}_T \oplus \mathcal{T}_{\mathrm{cens}}$, and $\P\phi_{\mathrm{Markov}}^2 \le \P\phi_{\mathrm{CAR}}^2$.
/-- Variance comparison conditional on identifying the Markov influence
function as the projection on the model tangent space in L²(P). -/
theorem projected_score_second_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Submodule ℝ (Ω →₂[P] ℝ)) [T.HasOrthogonalProjection] (car markov : Ω →₂[P] ℝ)
    (projection : markov = T.starProjection car) :
    (∫ o, (markov o)^2 ∂P) ≤ ∫ o, (car o)^2 ∂P := by
  have energy (f : Ω →₂[P] ℝ) : (∫ o, (f o)^2 ∂P) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  rw [energy,energy,projection]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.norm_starProjection_apply_le car) 2

end SurvivalRevised

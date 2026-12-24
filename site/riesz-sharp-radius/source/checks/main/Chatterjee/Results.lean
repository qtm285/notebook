import Deterministic.MainStatements
import Chatterjee.ConcentrationProof
import Chatterjee.FixedDesignProof

/-! Chatterjee’s offset method. The finite-sample weights below use the empirical mass of
each distinct observation, including its multiplicity. The penalty ζ is at the scale in use. -/
open Set Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped Topology ENNReal NNReal
namespace BalancingWeights.Chatterjee
open Offset Sample Applications

/-- A lower semicontinuous convex function on a compact interval is continuous,
including at the endpoints. At x the two chords to the extreme points bound
the function from above, and lower semicontinuity supplies the other side. -/
theorem interval_continuity : Deterministic.IntervalRule := by
  intro s f compact convex lower x hx
  obtain ⟨a, ha⟩ := compact.exists_isLeast ⟨x, hx⟩
  obtain ⟨b, hb⟩ := compact.exists_isGreatest ⟨x, hx⟩
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun l hl => lower x hx l hl, fun u hu => ?_⟩
  let chord (z y : ℝ) := (1 - (y-x)/(z-x)) * f x + (y-x)/(z-x) * f z
  have cont (z) : Continuous (chord z) := by unfold chord; fun_prop
  have near := ((cont a).max (cont b)).continuousAt (x := x)
  have upper : ∀ᶠ y in 𝓝 x, max (chord a y) (chord b y) < u :=
    near.tendsto.eventually_lt_const (by simpa [chord] using hu)
  filter_upwards [upper.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hys
  have bound (z : ℝ) (hz : z ∈ s) (ne : z ≠ x)
      (lo : 0 ≤ (y-x)/(z-x)) (hi : (y-x)/(z-x) ≤ 1) : f y ≤ chord z y := by
    have mix : (1 - (y-x)/(z-x)) • x + ((y-x)/(z-x)) • z = y := by
      simp only [smul_eq_mul]
      field_simp [sub_ne_zero.mpr ne]
      ring
    have h := convex.2 hx hz (sub_nonneg.mpr hi) lo (sub_add_cancel 1 _)
    rw [mix] at h
    exact h
  rcases lt_trichotomy y x with left | rfl | right
  · have ax := (ha.2 hys).trans_lt left
    apply lt_of_le_of_lt (bound a ha.1 ax.ne
      (div_nonneg_of_nonpos (sub_nonpos.mpr left.le) (sub_nonpos.mpr ax.le)) ?_) (max_lt_iff.mp hy).1
    rw [div_le_iff_of_neg (sub_neg.mpr ax), one_mul]
    exact sub_le_sub (ha.2 hys) le_rfl
  · exact hu
  · have xb := right.trans_le (hb.2 hys)
    apply lt_of_le_of_lt (bound b hb.1 xb.ne'
      (div_nonneg (sub_nonneg.mpr right.le) (sub_nonneg.mpr xb.le)) ?_) (max_lt_iff.mp hy).2
    rw [div_le_iff₀ (sub_pos.mpr xb), one_mul]
    exact sub_le_sub (hb.2 hys) le_rfl

/-- The sample conclusions used by downstream applications. -/
structure Peak (M : ℝ → ℝ) (rhat : ℝ) : Prop where
  nonneg : 0 ≤ rhat
  concave : ConcaveOn ℝ (Ici 0) M
  monotone : MonotoneOn M (Ici 0)
  strict : StrictConcaveOn ℝ (Ici 0) (fun r => M r-r^2)
  maximum : ∀ r, 0 ≤ r → M r-r^2 ≤ M rhat-rhat^2
  unique : ∀ r, 0 ≤ r → M r-r^2 = M rhat-rhat^2 → r = rhat

section Rate
variable {Z S Q ι : Type*} [MeasurableSpace Z] [AddCommGroup S] [Module ℝ S]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {n : ℕ} [NeZero n] (obs : Fin n → ι) (onto : Function.Surjective obs) (z : ι → Z)
variable (point dot : Z → S →ₗ[ℝ] ℝ) (P : Measure Z) [IsProbabilityMeasure P]
local notation "μₙ" => empiricalLaw obs
local notation "sₙ" => (z ∘ obs)
local instance (obs : Fin n → ι) : IsProbabilityMeasure (empiricalLaw obs) :=
  empiricalLaw_probability (Nat.pos_of_ne_zero (NeZero.ne n)) obs
local notation "evₙ" => sampleEvaluation point μₙ (empiricalLaw_atoms obs onto) z
local notation "Tₙ" => empiricalTarget dot sₙ
local notation "Eₙ" => LinearMap.pi (fun i => point (z i))

/-- The population weight is supplied with its continuous imbalance and finite penalty.
The empirical duality theorem gives the minimizer, its uniqueness and recovery along
every dual minimizing sequence. Downstream papers use the fitted radius in atom coordinates. -/
theorem rate (ev : S →ₗ[ℝ] Lp ℝ ∞ P) (T : S →ₗ[ℝ] ℝ) (x : Lp ℝ 1 P)
    (version : ∀ f, ⇑(ev f) =ᵐ[P] fun u => point u f) (mean : ∀ f, T f = ∫ u, dot u f ∂P)
    (integrable : ∀ f, Integrable (fun u => dot u f) P) (ρ : Seminorm ℝ S)
    (π : S →ₗ[ℝ] Q) (model : Deterministic.QuotientModel ρ π (indexPairing μₙ evₙ) Tₙ)
    (l : Q →L[ℝ] ℝ) (rep : Represents (indexPairing P ev) T π x l)
    (ζ : ℝ≥0 → ℝ≥0∞) (finite : ζ ‖l‖₊ ≠ ∞) (penalty : Deterministic.Penalty ζ)
    (rules : Deterministic.SubgradientRules (kernelDirections ρ (indexPairing μₙ evₙ)) (Q →L[ℝ] ℝ))
    (fenchel : Deterministic.ConjugacyRules (empiricalPairing (atomMass μₙ))) (interval : Deterministic.IntervalRule) :
    let p := sampleCriterion μₙ ρ evₙ Tₙ (fun _ => univ) (fun _ => quadratic) ζ
    let d := ordinaryDual Eₙ π Tₙ (quadraticSum (atomMass μₙ)) ζ
    let size := sampleSize (atomMass μₙ) (fun i => x (z i))
    let J := paperScore P (fun f u => x u * point u f - dot u f) (fun f => (ordinaryPenaltyGap ζ l (π f)).toReal)
    (∃ y, p y < ⊤ ∧ ContinuousAt ζ (imbalance ρ (indexPairing μₙ evₙ) Tₙ y).toNNReal) →
    ∀ M : ℝ → ℝ, (∀ r, 0 < r → IsLUB (J sₙ '' {f | empiricalMean sₙ (fun u => (point u f-x u)^2/2) ≤ r^2 ∧
      ∃ v : ℝ, radialStar ζ ‖π f‖₊ = (v : EReal)}) (M r)) → Tendsto M (𝓝[>] 0) (𝓝 (M 0)) →
    ∃ fit : Lp ℝ 1 μₙ, p fit < ⊤ ∧ p fit = (⨅ y, p y) ∧ (∀ y, p y = (⨅ v, p v) → y = fit) ∧
      Peak M (size (atomCoordinates μₙ 1 (empiricalLaw_atoms obs onto) fit)) ∧
      ∀ f : ℕ → S, Tendsto (d ∘ f) atTop (𝓝 (⨅ t, d t)) →
        Tendsto (fun j => size (Eₙ (f j))) atTop (𝓝 (size (atomCoordinates μₙ 1 (empiricalLaw_atoms obs onto) fit))) := by
  intro p d size J qual M budget zeroLimit
  have hE := sampleEvaluation_coordinates point μₙ (empiricalLaw_atoms obs onto) z
  have h := fitted_radius_from_sample_duality μₙ (empiricalLaw_atoms obs onto) ρ evₙ Tₙ π model.onto model.norm_eq
    model.calibrated ζ penalty.closed penalty.monotone penalty.convex rules.sum rules.chain
    fenchel.reciprocity fenchel.singleton fenchel.scalar fenchel.vector interval penalty.coercive qual
    (fun i => x (z i)) ‖l‖₊ finite M (by
      dsimp only
      rw [hE]
      intro r hr
      rw [observed_budget_image point dot P (Nat.pos_of_ne_zero (NeZero.ne n)) obs z ev x version T mean integrable π l rep ζ finite hr.le]
      exact budget r hr) zeroLimit
  dsimp only at h
  rw [hE] at h
  obtain ⟨fit,hfin,hopt,huniq,hfit⟩ := h
  exact ⟨fit,hfin,hopt,huniq,⟨norm_nonneg _,hfit.concave,hfit.monotone,hfit.strictOffset,hfit.maximum,
    fun _ hr he => hfit.unique hr he⟩,hfit.radii⟩
end Rate

section Concentration
variable {Z F : Type*} [MeasurableSpace Z] {n : ℕ} (P : Measure Z) (μ : Measure (Fin n → Z))
local notation "Ω" => Fin n → Z
local notation "𝔓" => μ

variable (ν : F → Z → ℝ) (G : F → ℝ) (q : F)
local notation "shift" => anchorShift P (ν q) (G q)
local notation "J" => paperScore P ν G
local notation "Δ" => fun f z => ν f z-ν q z

-- ---- \ref{eq:variance-proxy} ----
-- > \sigma_{q,\calH}^2:=
-- > \E\sup_{f\in\calH}\hP\nu_Z(f-q)^2
-- > +\sup_{f\in\calH}\P\nu_Z(f-q)^2.
/-- At one radius, B is the empirical ball and K consists of candidates with finite gap.
We maximize over H ∩ K. The two terms in σ² are 𝔓[empirical] and population.
Both suprema use all of H. The sequence e expresses separability. -/
structure ComparisonUnder (K : Set F) (B : Ω → Set F) (M : Ω → ℝ) where
  H : Set F
  e : ℕ → F
  mem : ∀ j, e j ∈ H ∩ K
  anchor : e 0 = q
  fixedM : Ω → ℝ
  empirical : Ω → ℝ
  population : ℝ
  p : ℝ
  A : Set Ω
  measurable : MeasurableSet A
  failure : (𝔓).real Aᶜ ≤ p
  good : ∀ w ∈ A, q ∈ B w ∧ IsLUB (J w '' (B w ∩ K)) (M w) ∧ M w ≤ fixedM w
  full : ∀ᵐ w ∂𝔓, IsLUB (J w '' (H ∩ K)) (fixedM w)
  separable : ∀ᵐ w ∂𝔓, IsLUB (range fun j => J w (e j)) (fixedM w)
  emp : ∀ᵐ w ∂𝔓, IsLUB ((fun f => empiricalMean w (fun z => (Δ f z)^2)) '' H) (empirical w)
  pop : IsLUB ((fun f => ∫ z, (Δ f z)^2 ∂P) '' H) population
  tests : ∀ j, Measurable (Δ (e j)) ∧ MemLp (Δ (e j)) 2 P
  fourth : MemLp (fun w => M w + shift w) 4 𝔓
  second : MemLp (fun w => fixedM w + shift w) 2 𝔓
  envelope : Integrable empirical 𝔓

end Concentration

/-! ## Concentration for independent observations -/

section Independent
variable {Z F : Type*} [MeasurableSpace Z] {n : ℕ} (Q : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Q i)]
local notation "P" => averageLaw Q
local notation "Ω" => Fin n → Z
local notation "𝔓" => Measure.pi Q

variable (ν : F → Z → ℝ) (G : F → ℝ) (q : F)
local notation "shift" => anchorShift P (ν q) (G q)
local notation "J" => paperScore P ν G
local notation "Δ" => fun f z => ν f z-ν q z

/-- Almost surely the fitted radius maximizes the sample offset as in Theorem 1.
The comparison event requires anchor feasibility and domination of the supremum. -/
theorem concentration_rows (hn : 0 < n) (integrable : ∀ f, Integrable (ν f) P)
    (point : Z → F → ℝ) (g : Z → ℝ) (K : Set F) (M : ℝ → Ω → ℝ) (fit : Ω → ℝ)
    (path : ∀ᵐ w ∂𝔓, 0 ≤ fit w ∧ ConcaveOn ℝ (Ici 0) (fun r => M r w) ∧
      IsMaxOn (fun r => M r w - r^2) (Ici 0) (fit w))
    (means : ∀ r, 0 ≤ r → Integrable (M r) 𝔓)
    {r₀ u : ℝ} (hr : 0 < r₀) (hu : 0 < u) (hu' : u < 1)
    (maxMean : ∀ r, 0 ≤ r → (∫ w, M r w ∂𝔓)-r^2 ≤ (∫ w, M r₀ w ∂𝔓)-r₀^2) (V : ℝ → ℝ)
    (compare : ∀ r ∈ ({(1-u)*r₀,r₀,(1+u)*r₀} : Set ℝ), ∃ c : ComparisonUnder P 𝔓 ν G q K
      (fun w => {f | empiricalMean w (fun z => (point z f-g z)^2/2) ≤ r^2}) (M r),
        V r = 2*((∫ w, c.empirical w ∂𝔓)+c.population)/n +
          ((∫ w, c.fixedM w ∂𝔓)+G q)^2 - ((∫ w, M r w ∂𝔓)+G q)^2 +
          Real.sqrt (c.p * ∫ w, (M r w+shift w)^4 ∂𝔓))
    (C : ℝ := 9) (hC : 4 ≤ C := by norm_num) :
    (𝔓).real {w | u*r₀ ≤ |fit w-r₀|} ≤ C/(u^4*r₀^4)*(V ((1-u)*r₀)+V r₀+V ((1+u)*r₀)) := by
  apply ChatterjeeProof.centered_tail Q hn (ν q) (integrable q) (G q) M fit r₀ u hr hu hu' means
    (path.mono fun _ h => h.2.1) (path.mono fun _ h => (offset_strict h.2.1).concaveOn)
    (path.mono fun _ h => h.1) (path.mono fun _ h => h.2.2) maxMean V _ C hC
  intro r h
  obtain ⟨c,hV⟩ := compare r h
  have pos : 0 ≤ r := by
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with he|he|he <;> rw [he] <;> nlinarith [mul_pos (sub_pos.mpr hu') hr, mul_pos hu hr]
  rw [hV]
  refine ⟨c.fourth.mono_exponent (by norm_num),?_⟩
  apply ChatterjeeProof.one_radius Q hn ν G q integrable (M r) c.fixedM c.empirical c.population c.p
    c.e c.A c.measurable c.failure _ c.separable c.tests _ _ c.envelope (means r pos) c.fourth c.second
  · intro w hw
    obtain ⟨feas,sup,dom⟩ := c.good w hw
    exact ⟨sup.1 (mem_image_of_mem _ ⟨feas,c.anchor ▸ (c.mem 0).2⟩),dom⟩
  · exact c.emp.mono fun _ s j => s.1 (mem_image_of_mem _ (c.mem j).1)
  · exact fun j => c.pop.1 (mem_image_of_mem _ (c.mem j).1)
end Independent

section Concentration
variable {Z F : Type*} [MeasurableSpace Z] {n : ℕ} (P : Measure Z) [IsProbabilityMeasure P]
local notation "Ω" => Fin n → Z
local notation "𝔓" => iidLaw P n

/-- Boucheron, Lugosi & Massart, Theorem 3.1, positive-part replacement inequality.
The coordinates are independent with law P and the input statistic is square-integrable. -/
def EfronStein (P : Measure Z) [IsProbabilityMeasure P] (n : ℕ) : Prop :=
  ∀ U : (Fin n → Z) → ℝ, MemLp U 2 (iidLaw P n) → variance U (iidLaw P n) ≤
    ∫ w, ∑ i, ∫ z, (max (U w-U (Function.update w i z)) 0)^2 ∂P ∂(iidLaw P n)

variable (ν : F → Z → ℝ) (G : F → ℝ) (q : F)
local notation "shift" => anchorShift P (ν q) (G q)
local notation "J" => paperScore P ν G
local notation "Δ" => fun f z => ν f z-ν q z

/-- Common-law specialization used by Fine Balance. -/
abbrev Comparison (K : Set F) (B : Ω → Set F) (M : Ω → ℝ) :=
  ComparisonUnder P 𝔓 ν G q K B M

theorem concentration (hn : 0 < n) (_blm : EfronStein P n) (integrable : ∀ f, Integrable (ν f) P)
    (point : Z → F → ℝ) (g : Z → ℝ) (K : Set F) (M : ℝ → Ω → ℝ) (fit : Ω → ℝ)
    (path : ∀ w, Peak (fun r => M r w) (fit w)) (means : ∀ r, 0 ≤ r → Integrable (M r) 𝔓)
    {r₀ u : ℝ} (hr : 0 < r₀) (hu : 0 < u) (hu' : u < 1)
    (maxMean : ∀ r, 0 ≤ r → (∫ w, M r w ∂𝔓)-r^2 ≤ (∫ w, M r₀ w ∂𝔓)-r₀^2) (V : ℝ → ℝ)
    (compare : ∀ r ∈ ({(1-u)*r₀,r₀,(1+u)*r₀} : Set ℝ), ∃ c : Comparison P ν G q K
      (fun w => {f | empiricalMean w (fun z => (point z f-g z)^2/2) ≤ r^2}) (M r),
        V r = 2*((∫ w, c.empirical w ∂𝔓)+c.population)/n +
          ((∫ w, c.fixedM w ∂𝔓)+G q)^2 - ((∫ w, M r w ∂𝔓)+G q)^2 +
          Real.sqrt (c.p * ∫ w, (M r w+shift w)^4 ∂𝔓)) :
    (𝔓).real {w | u*r₀ ≤ |fit w-r₀|} ≤ 9/(u^4*r₀^4)*(V ((1-u)*r₀)+V r₀+V ((1+u)*r₀)) := by
  have applyRows := @concentration_rows Z F _ n (fun _ => P) (fun _ => inferInstance)
    ν G q hn
  simp only [averageLaw_const P hn] at applyRows
  apply applyRows integrable point g K M fit
    (.of_forall fun w => ⟨(path w).nonneg, (path w).concave, (path w).maximum⟩) means hr hu hu' maxMean V
  rw [averageLaw_const P hn]
  exact compare
end Concentration

end BalancingWeights.Chatterjee

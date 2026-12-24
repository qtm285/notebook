import Chatterjee.Results

/-! # A Trivial Generalization of Chatterjee's Offset Method

This file covers the two theorems and the lemma in the letter.
Supporting.lean gives the variance bound for a fixed set of candidates.

P is the population law and 𝔓 is the law of the sample. P[h] is the integral of h.
P̂ averages over the observations, including repetitions. IsLUB A x says x is the
finite supremum of A. We write γ₀ for γ̃. A subscript n on a sample quantity
corresponds to its hat in the note, as in Mₙ for M̂ and rₙ for r̂. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BalancingWeights.Chatterjee
open Offset Sample Applications

section Sample
variable {Z S Q ι : Type*} [MeasurableSpace Z] [AddCommGroup S] [Module ℝ S]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {n : ℕ} [NeZero n] (obs : Fin n → ι) (onto : Function.Surjective obs) (z : ι → Z)
variable (point ψ : Z → S →ₗ[ℝ] ℝ) (P : Measure Z) [IsProbabilityMeasure P]

-- The observed values z are indexed by ι. Observation i has label obs i.
-- point u f is f(u), and ψ u f is the paper's linear functional at u.
local notation "μₙ" => empiricalLaw obs
local notation "P̂[" h "]" => empiricalMean (z ∘ obs) h
local instance (obs : Fin n → ι) : IsProbabilityMeasure (empiricalLaw obs) :=
  empiricalLaw_probability (Nat.pos_of_ne_zero (NeZero.ne n)) obs
local notation "evₙ" => sampleEvaluation point μₙ (empiricalLaw_atoms obs onto) z
local notation "Tₙ" => empiricalTarget ψ (z ∘ obs)
local notation "Eₙ" => LinearMap.pi (fun i => point (z i))

-- ---- \ref{main/thm:offset-rate} ----
-- > It has exactly one maximizer, and that maximizer is the fitted radius,
/-- Theorem 1. The quotient map π realizes the seminorm ρ. The reference weights γ₀
may be any weights with continuous imbalance ℓ and finite penalty ζη ‖ℓ‖₊.
The scaled penalty ηΦ is finite on K. -/
theorem fitted_radius
    (ev : S →ₗ[ℝ] Lp ℝ ∞ P) (T : S →ₗ[ℝ] ℝ) (γ₀ : Lp ℝ 1 P)
    (version : ∀ f, ⇑(ev f) =ᵐ[P] fun u => point u f)
    (mean : ∀ f, T f = P[fun u => ψ u f])
    (integrable : ∀ f, Integrable (fun u => ψ u f) P)
    (ρ : Seminorm ℝ S) (π : S →ₗ[ℝ] Q)
    (model : Deterministic.QuotientModel ρ π (indexPairing μₙ evₙ) Tₙ)
    (ℓ : Q →L[ℝ] ℝ) (imb : Represents (indexPairing P ev) T π γ₀ ℓ)
    (ζη : ℝ≥0 → ℝ≥0∞) (finite : ζη ‖ℓ‖₊ ≠ ∞) (penalty : Deterministic.Penalty ζη) :
    let L := sampleCriterion μₙ ρ evₙ Tₙ (fun _ => univ) (fun _ => quadratic) ζη
    let bₙ := imbalance ρ (indexPairing μₙ evₙ) Tₙ
    let ηΦ := fun f => radialStar ζη ‖π f‖₊
    let Ldual := fun f => (↑(P̂[fun u => (point u f)^2 / 2 - ψ u f]) : EReal) + ηΦ f
    let ν := fun f u => γ₀ u * point u f - ψ u f
    let G := fun f => ηΦ f + ((ζη ‖ℓ‖₊ : EReal) - ℓ (π f))
    let Jₙ := fun f => P[ν f] - P̂[ν f] - (G f).toReal
    let Bₙ := fun r : ℝ => {f | P̂[fun u => (point u f - γ₀ u)^2 / 2] ≤ r^2}
    let K := {f | ∃ v : ℝ, ηΦ f = (v : EReal)}
    (∃ γ, L γ < ⊤ ∧ ContinuousAt ζη (bₙ γ).toNNReal) →
    ∀ Mₙ : ℝ → ℝ, (∀ r > 0, IsLUB (Jₙ '' (Bₙ r ∩ K)) (Mₙ r)) →
      Tendsto Mₙ (𝓝[>] 0) (𝓝 (Mₙ 0)) →
    ∃ γₙ, L γₙ < ⊤ ∧ L γₙ = (⨅ γ, L γ) ∧ (∀ γ, L γ = (⨅ g, L g) → γ = γₙ) ∧
      let rₙ := √(μₙ[fun i => (γₙ i - γ₀ (z i))^2 / 2])
      let ξₙ := fun r => Mₙ r - r^2
      0 ≤ rₙ ∧ ConcaveOn ℝ (Ici 0) Mₙ ∧ MonotoneOn Mₙ (Ici 0) ∧
      StrictConcaveOn ℝ (Ici 0) ξₙ ∧ IsMaxOn ξₙ (Ici 0) rₙ ∧
      (∀ r ≥ 0, ξₙ r = ξₙ rₙ → r = rₙ) ∧
      ∀ f : ℕ → S, Tendsto (Ldual ∘ f) atTop (𝓝 (⨅ g, Ldual g)) →
        Tendsto (fun j => √(P̂[fun u => (point u (f j) - γ₀ u)^2 / 2])) atTop (𝓝 rₙ) := by
  intro L bₙ ηΦ Ldual ν G Jₙ Bₙ K qual Mₙ budget zero
  obtain ⟨γₙ, fin, minimizer, unique, peak, convergence⟩ :=
    rate obs onto z point ψ P ev T γ₀ version mean integrable ρ π model ℓ imb ζη finite penalty
      ⟨Deterministic.subgradientSumRule _, Deterministic.subgradientChainRule _ _⟩
      ⟨Deterministic.conjugateSupportRule, Deterministic.singletonDerivativeRule,
        Deterministic.scalarBiconjugacy, Deterministic.finiteBiconjugacy _⟩
      interval_continuity qual Mₙ budget zero
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have radius (g : ι → ℝ) :
      √(empiricalMean obs (fun i => (g i - γ₀ (z i))^2 / 2)) =
        sampleSize (atomMass μₙ) (fun i => γ₀ (z i)) g := by
    rw [← observed_size_sq hn obs (fun i => γ₀ (z i)) g,
      Real.sqrt_sq (show 0 ≤ sampleSize (atomMass μₙ) (fun i => γ₀ (z i)) g from norm_nonneg _)]
  have loss : Ldual = ordinaryDual Eₙ π Tₙ (quadraticSum (atomMass μₙ)) ζη := by
    funext f
    have sq := empiricalLaw_average hn obs (fun i => (point (z i) f)^2 / 2)
    change quadraticSum (atomMass μₙ) (Eₙ f) = _ at sq
    simp only [Ldual, ordinaryDual, sq, ηΦ, empiricalMean, empiricalTarget, Function.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib, sub_div]
  refine ⟨γₙ, fin, minimizer, unique, ?_⟩
  dsimp only
  have average (v : ι → ℝ) : μₙ[v] = empiricalMean obs v := by
    have hv := (atom_memLp μₙ 1 v).integrable (by norm_num)
    rw [← empiricalLaw_average hn obs v]
    simpa [atomMass, smul_eq_mul] using integral_fintype hv
  rw [average, radius (fun i => γₙ i)]
  refine ⟨peak.nonneg, peak.concave, peak.monotone, peak.strict, peak.maximum, peak.unique, ?_⟩
  rw [loss]
  intro f h
  exact (convergence f h).congr' (.of_forall fun j => (radius (Eₙ (f j))).symm)

end Sample

section Gap
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Mₙ : ℝ → Ω → ℝ)

-- ---- \ref{main/lem:gap} ----
-- > Suppose $M(r)$ is finite for every $r\ge0$.
/-- Lemma 1. Take the expectation of the concave sample modulus from Theorem 1. -/
theorem gap (means : ∀ r ≥ 0, Integrable (Mₙ r) μ)
    (concave : ∀ᵐ w ∂μ, ConcaveOn ℝ (Ici 0) (fun r => Mₙ r w))
    {r₀ : ℝ} (hr : 0 < r₀) :
    let M := fun r => μ[Mₙ r]
    let ξ := fun r => M r - r^2
    IsMaxOn ξ (Ici 0) r₀ →
    (∀ r ≥ 0, (r - r₀)^2 ≤ ξ r₀ - ξ r) ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      u^2 * r₀^2 ≤ min (ξ r₀ - ξ ((1-u)*r₀)) (ξ r₀ - ξ ((1+u)*r₀)) := by
  intro M ξ maximum
  have drop (r : ℝ) (h : 0 ≤ r) : (r - r₀)^2 ≤ ξ r₀ - ξ r :=
    comparison_gap (mean_concave means concave) hr.le h maximum
  refine ⟨drop, ?_⟩
  intro u hu hu'
  apply le_min
  · exact le_trans (le_of_eq (by ring)) (drop _ (mul_nonneg (sub_nonneg.mpr hu'.le) hr.le))
  · exact le_trans (le_of_eq (by ring)) (drop _ (mul_nonneg (add_nonneg zero_le_one hu.le) hr.le))

end Gap

section Independent
variable {Z S Q : Type*} [MeasurableSpace Z] [AddCommGroup S] [Module ℝ S]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} [NeZero n]
  (Pᵢ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (Pᵢ i)]
local notation "Ω" => Fin n → Z
local notation "P" => averageLaw Pᵢ
local notation "𝔓" => Measure.pi Pᵢ
local notation "P̂[" w "," h "]" => empiricalMean w h
local notation "μₙ" => empiricalLaw (id : Fin n → Fin n)
local instance : IsProbabilityMeasure (averageLaw Pᵢ) :=
  averageLaw_prob Pᵢ (Nat.pos_of_ne_zero (NeZero.ne n))
local instance : IsProbabilityMeasure (empiricalLaw (id : Fin n → Fin n)) :=
  empiricalLaw_probability (Nat.pos_of_ne_zero (NeZero.ne n)) id

-- ---- \ref{main/thm:concentration} ----
-- > Suppose that, with probability at least $1-p_r$, both $q\in \hat B_r$ and $\hat M(r)\le \hat M_{\calH_r}$.
/-- Theorem 2. P averages the individual laws Pᵢ. Almost surely the sample
conditions of Theorem 1 hold and the modulus Mₙ is finite at every radius,
so Theorem 1 supplies concavity of Mₙ and maximization at the fitted radius rₙ.
K is the set of candidates with finite penalty, and G gives the penalty gap.
At each radius we fix a class H containing q. With probability at least 1 - c.p,
q lies in the ball and the supremum over H dominates Mₙ. σ₂ denotes σ², the
expected empirical supremum plus the population supremum. -/
theorem radius_concentration
    (point ψ : Z → S →ₗ[ℝ] ℝ)
    (ev : S →ₗ[ℝ] Lp ℝ ∞ P) (T : S →ₗ[ℝ] ℝ) (γ₀ : Lp ℝ 1 P)
    (version : ∀ f, ⇑(ev f) =ᵐ[P] fun u => point u f)
    (mean : ∀ f, T f = P[fun u => ψ u f])
    (integrable : ∀ f, Integrable (fun u => ψ u f) P)
    (ρ : Seminorm ℝ S) (π : S →ₗ[ℝ] Q)
    (ℓ : Q →L[ℝ] ℝ) (imb : Represents (indexPairing P ev) T π γ₀ ℓ)
    (ζη : ℝ≥0 → ℝ≥0∞) (finite : ζη ‖ℓ‖₊ ≠ ∞) (penalty : Deterministic.Penalty ζη)
    (q : S) (Mₙ : ℝ → Ω → ℝ) (rₙ : Ω → ℝ)
    (means : ∀ r ≥ 0, Integrable (Mₙ r) 𝔓)
    {r₀ u : ℝ} (hr : 0 < r₀) (hu : 0 < u) (hu' : u < 1)
    (maxMean : IsMaxOn (fun r => 𝔓[Mₙ r] - r^2) (Ici 0) r₀) (V : ℝ → ℝ) :
    let evₙ := fun w : Ω => sampleEvaluation point μₙ (empiricalLaw_atoms id Function.surjective_id) w
    let Tₙ := fun w : Ω => empiricalTarget ψ w
    let L := fun w : Ω => sampleCriterion μₙ ρ (evₙ w) (Tₙ w) (fun _ => univ) (fun _ => quadratic) ζη
    let bₙ := fun w : Ω => imbalance ρ (indexPairing μₙ (evₙ w)) (Tₙ w)
    let ηΦ := fun f => radialStar ζη ‖π f‖₊
    let ν := fun f u => γ₀ u * point u f - ψ u f
    let G := fun f => (ηΦ f + ((ζη ‖ℓ‖₊ : EReal) - ℓ (π f))).toReal
    let K := {f | ∃ v : ℝ, ηΦ f = (v : EReal)}
    let Bₙ := fun (r : ℝ) (w : Ω) => {f | P̂[w, fun z => (point z f - γ₀ z)^2 / 2] ≤ r^2}
    let Jₙ := fun (w : Ω) f => P[ν f] - P̂[w, ν f] - G f
    let X := fun r w => Mₙ r w - Jₙ w q
    let R := ({(1-u)*r₀, r₀, (1+u)*r₀} : Set ℝ)
    (∀ᵐ w ∂𝔓,
      Deterministic.QuotientModel ρ π (indexPairing μₙ (evₙ w)) (Tₙ w) ∧
      (∃ γ, L w γ < ⊤ ∧ ContinuousAt ζη (bₙ w γ).toNNReal) ∧
      (∀ r > 0, IsLUB (Jₙ w '' (Bₙ r w ∩ K)) (Mₙ r w)) ∧
      Tendsto (fun r => Mₙ r w) (𝓝[>] 0) (𝓝 (Mₙ 0 w))) →
    (∀ᵐ w ∂𝔓, ∃ γₙ, L w γₙ = (⨅ γ, L w γ) ∧
      rₙ w = √(μₙ[fun i => (γₙ i - γ₀ (w i))^2 / 2])) →
    (∀ r ∈ R, ∃ c : ComparisonUnder P 𝔓 ν G q K (Bₙ r) (Mₙ r),
      let Y := fun w => c.fixedM w - Jₙ w q
      let σ₂ := 𝔓[c.empirical] + c.population
      V r = 2 * σ₂ / n + 𝔓[Y] ^ 2 - 𝔓[X r] ^ 2 +
        √(c.p * 𝔓[fun w => (X r w)^4])) →
    (𝔓).real {w | u*r₀ ≤ |rₙ w - r₀|} ≤
      4 / (u^4 * r₀^4) * (V ((1-u)*r₀) + V r₀ + V ((1+u)*r₀)) := by
  intro evₙ Tₙ L bₙ ηΦ ν G K Bₙ Jₙ X R sample fitted compare
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have int_ν (f : S) : Integrable (ν f) P := by
    have pair : (fun u => ev f u * γ₀ u) =ᵐ[P] (fun u => γ₀ u * point u f) :=
      (version f).mono fun u hu => (congrArg (fun t => t * γ₀ u) hu).trans (mul_comm _ _)
    have hi : Integrable (fun u => ev f u * γ₀ u) P :=
      memLp_one_iff_integrable.mp ((Lp.memLp (ev f)).mul (r := 1) (Lp.memLp γ₀))
    exact (hi.congr pair).sub (integrable f)
  have path : ∀ᵐ w ∂𝔓, 0 ≤ rₙ w ∧ ConcaveOn ℝ (Ici 0) (fun r => Mₙ r w) ∧
      IsMaxOn (fun r => Mₙ r w - r^2) (Ici 0) (rₙ w) := by
    filter_upwards [sample, fitted] with w hsample hfit
    obtain ⟨model, qual, budget, zero⟩ := hsample
    obtain ⟨γ₁, _, _, unique, hr₁, hconc, _, _, hmax, _, _⟩ :=
      fitted_radius id Function.surjective_id w point ψ P ev T γ₀ version mean integrable
        ρ π model ℓ imb ζη finite penalty qual (fun r => Mₙ r w) budget zero
    obtain ⟨γ₂, hmin₂, hr₂⟩ := hfit
    have hγ : γ₂ = γ₁ := unique γ₂ hmin₂
    rw [hr₂, hγ]
    exact ⟨hr₁, hconc, hmax⟩
  refine concentration_rows Pᵢ ν G q hn
    int_ν (fun z f => point z f) γ₀ K Mₙ rₙ path means hr hu hu' maxMean V ?_ 4 le_rfl
  intro r h
  obtain ⟨c, bound⟩ := compare r h
  let a : Ω → ℝ := anchorShift P (ν q) (G q)
  have shift (m : Ω → ℝ) (w) : m w - Jₙ w q = m w + a w := by
    dsimp only [Jₙ, a, anchorShift]
    ring
  obtain ⟨ha, ea⟩ := anchorShift_mean_rows Pᵢ hn (ν q) (int_ν q) (G q)
  have gain (m : Ω → ℝ) (hm : MemLp (fun w => m w + a w) 2 𝔓) :
      𝔓[fun w => m w - Jₙ w q] = 𝔓[m] + G q := by
    have hi : Integrable m 𝔓 := by
      apply ((hm.integrable (by norm_num)).sub ha).congr
      exact .of_forall fun w => add_sub_cancel_right (m w) (a w)
    simp_rw [shift]
    rw [integral_add hi ha, ea]
  refine ⟨c, ?_⟩
  dsimp only [X] at bound
  rw [gain _ c.second, gain _ (c.fourth.mono_exponent (by norm_num))] at bound
  simpa only [shift] using bound

end Independent

end BalancingWeights.Chatterjee

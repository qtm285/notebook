import OneStep
import ReferenceUI
import ReverseKLProbability
import RelativeGram

open MeasureTheory ProbabilityTheory Filter Topology Set Finset InferenceToolkit
namespace Bregman.CLT

universe u

-- Each row has a product design law P and a conditional kernel κ for the noise.
-- We use measurable versions with independent centered coordinates of finite
-- second moment. Rcen and Rcoh are the two terms of the shift. V is nσ̂².

-- ---- \ref{thm:asymptotic-normality} (Shifted CLT with weighted variance shares and random remainder scale) ----
-- > Then $\sqrt{n}(\hat\psi - \psi - E_n) / \tilde\sigma \to_d N(0, 1)$ if the following conditions hold:
-- proved by: Bregman.CLT.shifted_clt from ShiftedCLT
set_option linter.unusedVariables false in
def shifted_normality : Prop := ∀ {Z : Type u} [MeasurableSpace Z]
    (P : (n : ℕ) → Fin n → Measure Z) [∀ n i, IsProbabilityMeasure (P n i)]
    (κ : (n : ℕ) → Kernel (Fin n → Z) (Fin n → ℝ)) [∀ n, IsMarkovKernel (κ n)]
    (κind : ∀ n ω, iIndepFun (fun i (v : Fin n → ℝ) => v i) (κ n ω))
    (κ2 : ∀ n ω i, MemLp (fun v : Fin n → ℝ => v i) 2 (κ n ω))
    (κ0 : ∀ n ω i, ∫ v, v i ∂κ n ω = 0)
    (γ : (n : ℕ) → (Fin n → Z) → Fin n → ℝ) (hγm : ∀ n i, Measurable (fun ω => γ n ω i))
    (γt μ : ℕ → Z → ℝ) (μp : (n : ℕ) → Fin n → Z → ℝ)
    (μh : (n : ℕ) → (Fin n → Z) × (Fin n → ℝ) → Z → ℝ)
    (ψZ ψd : Z → (Z → ℝ) → ℝ)
    (lin_ψd : ∀ n p x, ψd x (fun y => μ n y - μh n p y) = -ψd x (fun y => μh n p y - μ n y))
    (i1 : ∀ n p i, Integrable (fun x => ψZ x (μh n p)) (P n i))
    (i2 : ∀ n i, Integrable (fun x => ψZ x (μ n)) (P n i))
    (i3 : ∀ n p i, Integrable (fun x => ψd x (fun y => μh n p y - μ n y)) (P n i))
    (i4 : ∀ n i, Integrable (fun x => γt n x*μp n i x) (P n i))
    (ψ : ℕ → ℝ) (hψ : ∀ n, ψ n = (∑ i, ∫ x, ψZ x (μ n) ∂P n i)/(n:ℝ))
    (hmm : ∀ n i, Measurable (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n))
    (hm2 : ∀ n i, MemLp (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n) 2 (P n i))
    (Γ σ : ℕ → ℝ) {vlo c : ℝ} (hvlo : 0 < vlo) (hc : 0 < c) (hΓ : ∀ n, c ≤ Γ n)
    (σpos : ∀ n, 0 < σ n)
    (hσ : ∀ n, σ n^2 = Γ n +
      (∑ i, variance (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n) (P n i))/(n:ℝ))
    (floor : ∀ n ω i, γ n ω i ≠ 0 → vlo ≤ noiseVar (κ n) ω i)
    (veq : ∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | δ < |empVar (κ n) (γ n) ω/Γ n - 1|}) atTop (𝓝 0))
    (infin : ∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | ∃ i, δ*((n:ℝ)*empVar (κ n) (γ n) ω) < (γ n ω i)^2*noiseVar (κ n) ω i}) atTop (𝓝 0))
    (ui : ∀ δ > 0, ∃ M, ∀ᶠ n in atTop, (Measure.pi (P n)).real
      {ω | ∃ i, δ < noiseTail (κ n) M ω i} < δ)
    (lind : ∀ a > 0, Tendsto (fun n => (σ n)⁻¹^2*((∑ i, ∫ x in
      {x | a*(Real.sqrt n*σ n) < |(γt n x*μp n i x + ψZ x (μ n) - ψ n) -
        ∫ y, (γt n y*μp n i y + ψZ y (μ n) - ψ n) ∂P n i|},
        ((γt n x*μp n i x + ψZ x (μ n) - ψ n) -
          ∫ y, (γt n y*μp n i y + ψZ y (μ n) - ψ n) ∂P n i)^2 ∂P n i)/(n:ℝ))) atTop (𝓝 0))
    (Rlin Rimb Rstab Rcoh : (n : ℕ) → (Fin n → Z) × (Fin n → ℝ) → ℝ) (Rcen : ℕ → ℝ)
    (dlin : ∀ n p, Rlin n p = (∑ i, ∫ x, ψZ x (μh n p) ∂P n i)/(n:ℝ) -
      (∑ i, ∫ x, ψd x (fun y => μh n p y - μ n y) ∂P n i)/(n:ℝ) - ψ n)
    (dimb : ∀ n p, Rimb n p = (∑ i, γ n p.1 i*(μ n (p.1 i) - μh n p (p.1 i)))/(n:ℝ) -
      (∑ i, ψd (p.1 i) (fun y => μ n y - μh n p y))/(n:ℝ))
    (dstab : ∀ n p, Rstab n p =
      (∑ i, (ψZ (p.1 i) (μh n p) - ψZ (p.1 i) (μ n) - ψd (p.1 i) (fun y => μh n p y - μ n y)))/(n:ℝ) -
      (∑ i, ∫ x, (ψZ x (μh n p) - ψZ x (μ n) - ψd x (fun y => μh n p y - μ n y)) ∂P n i)/(n:ℝ))
    (dcoh : ∀ n p, Rcoh n p = (∑ i, (γ n p.1 i - γt n (p.1 i))*μp n i (p.1 i))/(n:ℝ))
    (dcen : ∀ n, Rcen n = (∑ i, ∫ x, γt n x*μp n i x ∂P n i)/(n:ℝ))
    (vlin : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rlin n p/Real.sqrt (empVar (κ n) (γ n) p.1)))
    (vimb : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rimb n p/Real.sqrt (empVar (κ n) (γ n) p.1)))
    (vstab : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rstab n p/Real.sqrt (empVar (κ n) (γ n) p.1)))
    (hSm : ∀ n, AEMeasurable (fun p : (Fin n → Z) × (Fin n → ℝ) => Real.sqrt n*((∑ i,
      (ψZ (p.1 i) (μh n p) + γ n p.1 i*(μ n (p.1 i) + μp n i (p.1 i) + p.2 i - μh n p (p.1 i))))/(n:ℝ)
        - ψ n - (Rcen n + Rcoh n p))/σ n) (Measure.pi (P n) ⊗ₘ κ n)),
    TendstoInDistribution (fun n (p : (Fin n → Z) × (Fin n → ℝ)) => Real.sqrt n*((∑ i,
      (ψZ (p.1 i) (μh n p) + γ n p.1 i*(μ n (p.1 i) + μp n i (p.1 i) + p.2 i - μh n p (p.1 i))))/(n:ℝ)
        - ψ n - (Rcen n + Rcoh n p))/σ n)
      atTop id (fun n => Measure.pi (P n) ⊗ₘ κ n) (gaussianReal 0 1)

-- ---- \ref{thm:main-clt} (Both shift terms retained, with independent designs and centered conditional noise) ----
-- > Then $\sqrt{n}(\hat\psi - \psi - E_n)/\tilde\sigma \to_d N(0, 1)$. If in addition $H_n := n^{-1}\sum_{i=1}^n (P_i\tilde m_i - \P\tilde m)^2 = o(\tilde\sigma^2)$ and $\hP\{\hgamma^2(\hat\mu^\sigma - \mu)^2\} + \hP\{\psiZ(\hat\mu^\sigma) - \psiZ(\mu)\}^2 = o_p(\tilde\sigma^2)$ in~\eqref{eq:variance-estimate}, then
-- proved by: Bregman.CLT.studentized from StudentizedAssembly
set_option linter.unusedVariables false in
def studentized_statement : Prop := ∀ {Z : Type u} [MeasurableSpace Z]
    (P : (n : ℕ) → Fin n → Measure Z) [∀ n i, IsProbabilityMeasure (P n i)]
    (κ : (n : ℕ) → Kernel (Fin n → Z) (Fin n → ℝ)) [∀ n, IsMarkovKernel (κ n)]
    (κind : ∀ n ω, iIndepFun (fun i (v : Fin n → ℝ) => v i) (κ n ω))
    (κ2 : ∀ n ω i, MemLp (fun v : Fin n → ℝ => v i) 2 (κ n ω))
    (κ0 : ∀ n ω i, ∫ v, v i ∂κ n ω = 0)
    (γ : (n : ℕ) → (Fin n → Z) → Fin n → ℝ) (hγm : ∀ n i, Measurable (fun ω => γ n ω i))
    (γt μ : ℕ → Z → ℝ) (μp : (n : ℕ) → Fin n → Z → ℝ)
    (μh : (n : ℕ) → (Fin n → Z) × (Fin n → ℝ) → Z → ℝ)
    (ψZ ψd : Z → (Z → ℝ) → ℝ)
    (lin_ψd : ∀ n p x, ψd x (fun y => μ n y - μh n p y) = -ψd x (fun y => μh n p y - μ n y))
    (i1 : ∀ n p i, Integrable (fun x => ψZ x (μh n p)) (P n i))
    (i2 : ∀ n i, Integrable (fun x => ψZ x (μ n)) (P n i))
    (i3 : ∀ n p i, Integrable (fun x => ψd x (fun y => μh n p y - μ n y)) (P n i))
    (i4 : ∀ n i, Integrable (fun x => γt n x*μp n i x) (P n i))
    (ψ : ℕ → ℝ) (hψ : ∀ n, ψ n = (∑ i, ∫ x, ψZ x (μ n) ∂P n i)/(n:ℝ))
    (hmm : ∀ n i, Measurable (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n))
    (hm2 : ∀ n i, MemLp (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n) 2 (P n i))
    (Γ σ : ℕ → ℝ) {vlo c : ℝ} (hvlo : 0 < vlo) (hc : 0 < c) (hΓ : ∀ n, c ≤ Γ n)
    (σpos : ∀ n, 0 < σ n)
    (hσ : ∀ n, σ n^2 = Γ n +
      (∑ i, variance (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n) (P n i))/(n:ℝ))
    (floor : ∀ n ω i, γ n ω i ≠ 0 → vlo ≤ noiseVar (κ n) ω i)
    (veq : ∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | δ < |empVar (κ n) (γ n) ω/Γ n - 1|}) atTop (𝓝 0))
    {vhi : ℝ} (hvhi : 0 < vhi) (ceiling : ∀ n ω i, γ n ω i ≠ 0 → noiseVar (κ n) ω i ≤ vhi)
    (share : ∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | ∃ i, δ*(∑ j, (γ n ω j)^2) < (γ n ω i)^2}) atTop (𝓝 0))
    (ui : ∀ δ > 0, ∃ M, ∀ᶠ n in atTop, (Measure.pi (P n)).real
      {ω | ∃ i, δ < noiseTail (κ n) M ω i} < δ)
    (lind : ∀ a > 0, Tendsto (fun n => (σ n)⁻¹^2*((∑ i, ∫ x in
      {x | a*(Real.sqrt n*σ n) < |(γt n x*μp n i x + ψZ x (μ n) - ψ n) -
        ∫ y, (γt n y*μp n i y + ψZ y (μ n) - ψ n) ∂P n i|},
        ((γt n x*μp n i x + ψZ x (μ n) - ψ n) -
          ∫ y, (γt n y*μp n i y + ψZ y (μ n) - ψ n) ∂P n i)^2 ∂P n i)/(n:ℝ))) atTop (𝓝 0))
    (Rlin Rimb Rstab Rcoh : (n : ℕ) → (Fin n → Z) × (Fin n → ℝ) → ℝ) (Rcen : ℕ → ℝ)
    (dlin : ∀ n p, Rlin n p = (∑ i, ∫ x, ψZ x (μh n p) ∂P n i)/(n:ℝ) -
      (∑ i, ∫ x, ψd x (fun y => μh n p y - μ n y) ∂P n i)/(n:ℝ) - ψ n)
    (dimb : ∀ n p, Rimb n p = (∑ i, γ n p.1 i*(μ n (p.1 i) - μh n p (p.1 i)))/(n:ℝ) -
      (∑ i, ψd (p.1 i) (fun y => μ n y - μh n p y))/(n:ℝ))
    (dstab : ∀ n p, Rstab n p =
      (∑ i, (ψZ (p.1 i) (μh n p) - ψZ (p.1 i) (μ n) - ψd (p.1 i) (fun y => μh n p y - μ n y)))/(n:ℝ) -
      (∑ i, ∫ x, (ψZ x (μh n p) - ψZ x (μ n) - ψd x (fun y => μh n p y - μ n y)) ∂P n i)/(n:ℝ))
    (dcoh : ∀ n p, Rcoh n p = (∑ i, (γ n p.1 i - γt n (p.1 i))*μp n i (p.1 i))/(n:ℝ))
    (dcen : ∀ n, Rcen n = (∑ i, ∫ x, γt n x*μp n i x ∂P n i)/(n:ℝ))
    (vlin : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rlin n p/σ n))
    (vimb : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rimb n p/σ n))
    (vstab : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rstab n p/σ n))
    (hSm : ∀ n, AEMeasurable (fun p : (Fin n → Z) × (Fin n → ℝ) => Real.sqrt n*((∑ i,
      (ψZ (p.1 i) (μh n p) + γ n p.1 i*(μ n (p.1 i) + μp n i (p.1 i) + p.2 i - μh n p (p.1 i))))/(n:ℝ)
        - ψ n - (Rcen n + Rcoh n p))/σ n) (Measure.pi (P n) ⊗ₘ κ n))
    (coh2 : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => (∑ i, ((γ n p.1 i - γt n (p.1 i))*μp n i (p.1 i))^2)/(n:ℝ)/σ n^2)),
    let ψhat := fun (n : ℕ) (p : (Fin n → Z) × (Fin n → ℝ)) =>
      (∑ i, (ψZ (p.1 i) (μh n p) + γ n p.1 i*(μ n (p.1 i) + μp n i (p.1 i) + p.2 i - μh n p (p.1 i))))/(n:ℝ)
    let A := fun (n : ℕ) p => Real.sqrt n*(ψhat n p - ψ n - (Rcen n + Rcoh n p))
    let law := fun n => Measure.pi (P n) ⊗ₘ κ n
    TendstoInDistribution (fun n p => A n p/σ n) atTop id law (gaussianReal 0 1) ∧
    ∀ μs : (n : ℕ) → (Fin n → Z) × (Fin n → ℝ) → Z → ℝ,
    let V := fun (n : ℕ) (p : (Fin n → Z) × (Fin n → ℝ)) =>
      (∑ i, (γ n p.1 i*(μ n (p.1 i) + μp n i (p.1 i) + p.2 i - μs n p (p.1 i)) +
        ψZ (p.1 i) (μs n p) - ψhat n p)^2)/(n:ℝ)
    let a := fun (n : ℕ) (i : Fin n) => ∫ x, (γt n x*μp n i x + ψZ x (μ n) - ψ n) ∂P n i
    let H := fun (n : ℕ) => (∑ i, (a n i - (∑ k, a n k)/(n:ℝ))^2)/(n:ℝ)
    VanishesInProbability law atTop
      (fun n p => ((∑ i, (γ n p.1 i*(μ n (p.1 i) - μs n p (p.1 i)))^2)/(n:ℝ) +
        (∑ i, (ψZ (p.1 i) (μs n p) - ψZ (p.1 i) (μ n))^2)/(n:ℝ))/σ n^2) →
    VanishesInProbability law atTop (fun n p => V n p/(σ n^2 + H n) - 1) ∧
    ((∀ n, AEMeasurable (V n) (law n)) → Tendsto (fun n => H n/σ n^2) atTop (𝓝 0) →
      VanishesInProbability law atTop (fun n p => V n p/σ n^2-1) ∧
      TendstoInDistribution (fun n p => A n p/Real.sqrt (V n p)) atTop id law (gaussianReal 0 1))

-- ---- \ref{prop:variance-consistency} (Relative to the variance plus row heterogeneity, with a pivot for negligible heterogeneity) ----
-- > If $\hP\hgamma^2(\hat\mu^\sigma - \mu)^2 + \hP\{\psiZ(\hat\mu^\sigma) - \psiZ(\mu)\}^2 = o_p(\tilde\sigma^2)$ for the nuisance estimate $\hat\mu^\sigma$ used in~\eqref{eq:variance-estimate}, then $n\hat\sigma^2/\tilde\sigma^2=1+H_n/\tilde\sigma^2+o_p(1+H_n/\tilde\sigma^2)$. In particular $n\hat\sigma^2/\tilde\sigma^2 \to_p 1$ and $(\hat\psi - \psi - E_n)/\hat\sigma \to_d N(0,1)$ whenever $H_n=o(\tilde\sigma^2)$.
-- proved by: Bregman.CLT.variance_assembled from VarianceAssembly
set_option linter.unusedVariables false in
def variance_statement : Prop := ∀ {Z : Type u} [MeasurableSpace Z]
    (P : (n : ℕ) → Fin n → Measure Z) [∀ n i, IsProbabilityMeasure (P n i)]
    (κ : (n : ℕ) → Kernel (Fin n → Z) (Fin n → ℝ)) [∀ n, IsMarkovKernel (κ n)]
    (κind : ∀ n ω, iIndepFun (fun i (v : Fin n → ℝ) => v i) (κ n ω))
    (κ2 : ∀ n ω i, MemLp (fun v : Fin n → ℝ => v i) 2 (κ n ω))
    (κ0 : ∀ n ω i, ∫ v, v i ∂κ n ω = 0)
    (γ : (n : ℕ) → (Fin n → Z) → Fin n → ℝ) (hγm : ∀ n i, Measurable (fun ω => γ n ω i))
    (γt μ : ℕ → Z → ℝ) (μp : (n : ℕ) → Fin n → Z → ℝ)
    (μh : (n : ℕ) → (Fin n → Z) × (Fin n → ℝ) → Z → ℝ)
    (ψZ ψd : Z → (Z → ℝ) → ℝ)
    (lin_ψd : ∀ n p x, ψd x (fun y => μ n y - μh n p y) = -ψd x (fun y => μh n p y - μ n y))
    (i1 : ∀ n p i, Integrable (fun x => ψZ x (μh n p)) (P n i))
    (i2 : ∀ n i, Integrable (fun x => ψZ x (μ n)) (P n i))
    (i3 : ∀ n p i, Integrable (fun x => ψd x (fun y => μh n p y - μ n y)) (P n i))
    (i4 : ∀ n i, Integrable (fun x => γt n x*μp n i x) (P n i))
    (ψ : ℕ → ℝ) (hψ : ∀ n, ψ n = (∑ i, ∫ x, ψZ x (μ n) ∂P n i)/(n:ℝ))
    (hmm : ∀ n i, Measurable (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n))
    (hm2 : ∀ n i, MemLp (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n) 2 (P n i))
    (Γ σ : ℕ → ℝ) {vlo c : ℝ} (hvlo : 0 < vlo) (hc : 0 < c) (hΓ : ∀ n, c ≤ Γ n)
    (σpos : ∀ n, 0 < σ n)
    (hσ : ∀ n, σ n^2 = Γ n +
      (∑ i, variance (fun x => γt n x*μp n i x + ψZ x (μ n) - ψ n) (P n i))/(n:ℝ))
    (floor : ∀ n ω i, γ n ω i ≠ 0 → vlo ≤ noiseVar (κ n) ω i)
    (veq : ∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | δ < |empVar (κ n) (γ n) ω/Γ n - 1|}) atTop (𝓝 0))
    (infin : ∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | ∃ i, δ*((n:ℝ)*empVar (κ n) (γ n) ω) < (γ n ω i)^2*noiseVar (κ n) ω i}) atTop (𝓝 0))
    (ui : ∀ δ > 0, ∃ M, ∀ᶠ n in atTop, (Measure.pi (P n)).real
      {ω | ∃ i, δ < noiseTail (κ n) M ω i} < δ)
    (lind : ∀ a > 0, Tendsto (fun n => (σ n)⁻¹^2*((∑ i, ∫ x in
      {x | a*(Real.sqrt n*σ n) < |(γt n x*μp n i x + ψZ x (μ n) - ψ n) -
        ∫ y, (γt n y*μp n i y + ψZ y (μ n) - ψ n) ∂P n i|},
        ((γt n x*μp n i x + ψZ x (μ n) - ψ n) -
          ∫ y, (γt n y*μp n i y + ψZ y (μ n) - ψ n) ∂P n i)^2 ∂P n i)/(n:ℝ))) atTop (𝓝 0))
    (Rlin Rimb Rstab Rcoh : (n : ℕ) → (Fin n → Z) × (Fin n → ℝ) → ℝ) (Rcen : ℕ → ℝ)
    (dlin : ∀ n p, Rlin n p = (∑ i, ∫ x, ψZ x (μh n p) ∂P n i)/(n:ℝ) -
      (∑ i, ∫ x, ψd x (fun y => μh n p y - μ n y) ∂P n i)/(n:ℝ) - ψ n)
    (dimb : ∀ n p, Rimb n p = (∑ i, γ n p.1 i*(μ n (p.1 i) - μh n p (p.1 i)))/(n:ℝ) -
      (∑ i, ψd (p.1 i) (fun y => μ n y - μh n p y))/(n:ℝ))
    (dstab : ∀ n p, Rstab n p =
      (∑ i, (ψZ (p.1 i) (μh n p) - ψZ (p.1 i) (μ n) - ψd (p.1 i) (fun y => μh n p y - μ n y)))/(n:ℝ) -
      (∑ i, ∫ x, (ψZ x (μh n p) - ψZ x (μ n) - ψd x (fun y => μh n p y - μ n y)) ∂P n i)/(n:ℝ))
    (dcoh : ∀ n p, Rcoh n p = (∑ i, (γ n p.1 i - γt n (p.1 i))*μp n i (p.1 i))/(n:ℝ))
    (dcen : ∀ n, Rcen n = (∑ i, ∫ x, γt n x*μp n i x ∂P n i)/(n:ℝ))
    (vlin : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rlin n p/Real.sqrt (empVar (κ n) (γ n) p.1)))
    (vimb : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rimb n p/Real.sqrt (empVar (κ n) (γ n) p.1)))
    (vstab : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => Real.sqrt n*Rstab n p/Real.sqrt (empVar (κ n) (γ n) p.1)))
    (hSm : ∀ n, AEMeasurable (fun p : (Fin n → Z) × (Fin n → ℝ) => Real.sqrt n*((∑ i,
      (ψZ (p.1 i) (μh n p) + γ n p.1 i*(μ n (p.1 i) + μp n i (p.1 i) + p.2 i - μh n p (p.1 i))))/(n:ℝ)
        - ψ n - (Rcen n + Rcoh n p))/σ n) (Measure.pi (P n) ⊗ₘ κ n))
    (coh2 : InferenceToolkit.VanishesInProbability (fun n => Measure.pi (P n) ⊗ₘ κ n) atTop
      (fun n p => (∑ i, ((γ n p.1 i - γt n (p.1 i))*μp n i (p.1 i))^2)/(n:ℝ)/σ n^2)),
    let ψhat := fun (n : ℕ) (p : (Fin n → Z) × (Fin n → ℝ)) =>
      (∑ i, (ψZ (p.1 i) (μh n p) + γ n p.1 i*(μ n (p.1 i) + μp n i (p.1 i) + p.2 i - μh n p (p.1 i))))/(n:ℝ)
    let A := fun (n : ℕ) p => Real.sqrt n*(ψhat n p - ψ n - (Rcen n + Rcoh n p))
    let law := fun n => Measure.pi (P n) ⊗ₘ κ n
    TendstoInDistribution (fun n p => A n p/σ n) atTop id law (gaussianReal 0 1) ∧
    ∀ μs : (n : ℕ) → (Fin n → Z) × (Fin n → ℝ) → Z → ℝ,
    let V := fun (n : ℕ) (p : (Fin n → Z) × (Fin n → ℝ)) =>
      (∑ i, (γ n p.1 i*(μ n (p.1 i) + μp n i (p.1 i) + p.2 i - μs n p (p.1 i)) +
        ψZ (p.1 i) (μs n p) - ψhat n p)^2)/(n:ℝ)
    let a := fun (n : ℕ) (i : Fin n) => ∫ x, (γt n x*μp n i x + ψZ x (μ n) - ψ n) ∂P n i
    let H := fun (n : ℕ) => (∑ i, (a n i - (∑ k, a n k)/(n:ℝ))^2)/(n:ℝ)
    VanishesInProbability law atTop
      (fun n p => ((∑ i, (γ n p.1 i*(μ n (p.1 i) - μs n p (p.1 i)))^2)/(n:ℝ) +
        (∑ i, (ψZ (p.1 i) (μs n p) - ψZ (p.1 i) (μ n))^2)/(n:ℝ))/σ n^2) →
    VanishesInProbability law atTop (fun n p => V n p/(σ n^2 + H n) - 1) ∧
    ((∀ n, AEMeasurable (V n) (law n)) → Tendsto (fun n => H n/σ n^2) atTop (𝓝 0) →
      VanishesInProbability law atTop (fun n p => V n p/σ n^2-1) ∧
      TendstoInDistribution (fun n p => A n p/Real.sqrt (V n p)) atTop id law (gaussianReal 0 1))

-- ---- \ref{eq:variance-equiv-bound} (Bounded curvature tube only, with variances bounded at the observed sites) ----
-- > \abs{\hP\, \hgamma^2 \nu - \hP\, \tilde\gamma^2 \nu}
-- > \;\le\; M\Omega\bar\nu\,\hP\big[a(2|\tilde\gamma|+M\Omega a)\big].
-- proved by: Bregman.CLT.variance_equiv from VarianceEquiv
set_option linter.unusedVariables false in
def bounded_curvature : Prop :=
  ∀ {n : ℕ} {χ₁ χ₂ : Fin n → ℝ → ℝ}
    (d : ∀ i x, HasDerivAt (χ₁ i) (χ₂ i x) x) (c0 : ∀ i x, 0 ≤ χ₂ i x)
    (φ h v : Fin n → ℝ) {M Ω vbar : ℝ} (hM : ∀ i, |h i| ≤ M) (hv : ∀ i, 0 ≤ v i) (hvb : ∀ i, v i ≤ vbar)
    (tube : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, χ₂ i (φ i + t*h i) ≤ Ω*χ₂ i (φ i)) (hΩ : 0 ≤ Ω),
    |(∑ i, χ₁ i (φ i + h i)^2*v i)/(n:ℝ) - (∑ i, χ₁ i (φ i)^2*v i)/(n:ℝ)| ≤
      M*Ω*vbar*((∑ i, χ₂ i (φ i)*(2*|χ₁ i (φ i)| + M*Ω*χ₂ i (φ i)))/(n:ℝ))

-- ---- \ref{eq:kl-tail-split} ----
-- > \hP\bigl\{\nu(Z)(\hgamma - \tilde\gamma)^2\bigr\}
-- >   \;\le\; 2K\,\hP\bigl\{\nu(Z)\,D_{\chisZ}(\hat\phi, \tilde\phi)\bigr\}
-- >     + \bar\nu\,\hP\bigl\{(\hgamma - c)^2\ind{\hgamma - c > K} + (\tilde\gamma - c)^2\ind{\tilde\gamma - c > K}\bigr\}.
-- proved by: Bregman.CLT.reverseKL_tail_split from ReverseKL
set_option linter.unusedVariables false in
def kl_tail_split : Prop :=
  ∀ {n : ℕ} (a b v : Fin n → ℝ) (c K V : ℝ)
    (hK : 0 < K) (hv : ∀ i, 0 ≤ v i) (hvV : ∀ i, v i ≤ V),
    (∑ i, v i * ((c + Real.exp (b i)) - (c + Real.exp (a i)))^2) / (n : ℝ) ≤
      2 * K * ((∑ i, v i * reverseKL (Real.exp (a i)) (Real.exp (b i))) / (n : ℝ)) +
      V * ((∑ i, (klTail K (Real.exp (b i)) + klTail K (Real.exp (a i)))) / (n : ℝ))

-- ---- \ref{lem:variance-equiv} (ii) Empirical squared error, variance equivalence and infinitesimality under ordinary overlap ----
-- > In particular, if $\hP D_{\chisZ}(\hat\phi_n, \tilde\phi_n) \to_p 0$, $\|\hat\phi_n - \tilde\phi_n\|_\infty = O_p(1)$, $\Gamma_n = \P\tilde\gamma_n^2\nu \ge c_0 > 0$, and $\{\tilde\gamma_n(Z)^2\}$ is uniformly integrable under $\P$ (requiring neither bounded $\tilde\phi_n$ nor $L_3$ moments), then $\hP(\hgamma - \tilde\gamma_n)^2 \to_p 0$ and conditions~\eqref{cond:an-inf-weights}--\eqref{cond:variance-equiv} hold.
-- proved by: Bregman.CLT.reverseKL_variance from ReverseKLProbability
set_option linter.unusedVariables false in
def kl_variance : Prop :=
  ∀ {Z : Type u} [MeasurableSpace Z]
    (P : (n : ℕ) → Fin n → Measure Z) [∀ n i, IsProbabilityMeasure (P n i)]
    (a : ℕ → Z → ℝ) (b : (n : ℕ) → (Fin n → Z) → Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ n, Measurable (fun x => c + Real.exp (a n x)))
    (hi : ∀ n i, Integrable (fun x => (c + Real.exp (a n x))^2) (P n i))
    (ui : AvgUI P (fun n _ x => (c + Real.exp (a n x))^2))
    (tight : klTight P a b)
    (kl : ∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | δ < klRow a b n ω}) atTop (𝓝 0))
    (v : (n : ℕ) → Fin n → Z → ℝ) (vm : ∀ n i, Measurable (v n i))
    {V : ℝ} (hV : 0 < V) (v0 : ∀ n i x, 0 ≤ v n i x) (upper : ∀ n i x, v n i x ≤ V)
    (Γ : ℕ → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) (floor : ∀ n, c₀ ≤ Γ n)
    (ref : ∀ n, 0 < n → Γ n =
      (∑ i, ∫ x, (c + Real.exp (a n x))^2 * v n i x ∂P n i) / (n : ℝ)),
    let g := fun n ω i => c + Real.exp (b n ω i)
    let t := fun n ω => (∑ i, g n ω i ^ 2 * v n i (ω i)) / (n : ℝ)
    (∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real {ω |
      δ < (∑ i, (g n ω i - (c + Real.exp (a n (ω i))))^2) / (n : ℝ)}) atTop (𝓝 0)) ∧
    (∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real {ω |
      δ < |t n ω / Γ n - 1|}) atTop (𝓝 0)) ∧
    (∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real {ω |
      ∃ i, δ * ((n:ℝ) * t n ω) < g n ω i ^ 2 * v n i (ω i)}) atTop (𝓝 0))

-- ---- \ref{lem:variance-equiv-l2} (Both reference conditions and both quadratic dispersions for positive sample sizes) ----
-- > Suppose $0 < \underline{\nu} \le \nu(Z) \le \bar{\nu} < \infty$ on $\operatorname{supp}(\hgamma) \cup \operatorname{supp}(\tilde\gamma_n)$, $\Gamma_n := \P\tilde\gamma_n^2 \nu \ge c > 0$, $\hP(\hgamma - \tilde\gamma_n)^2 \to_p 0$, and $\{\tilde\gamma_n(Z)^2\}$ is uniformly integrable under $\P$ (or more generally $\hP\tilde\gamma_n^2 \nu / \Gamma_n \to_p 1$ and $\max_{i \le n}\tilde\gamma_n(Z_i)^2 / (n\Gamma_n) \to_p 0$). Then conditions~\eqref{cond:an-inf-weights} and~\eqref{cond:variance-equiv} hold: $\hat\Gamma / \Gamma_n \to_p 1$ and $\max_{i \le n}\hgamma(Z_i)^2 \nu(Z_i) / (n\hat\Gamma) \to_p 0$. For quadratic dispersion $\chis(u)=u^2/2$, the divergence is $(b-a)^2/2$. For positive-part quadratic dispersion $\chis(u)=u_+^2/2$,
-- proved by: Bregman.CLT.empirical_l2 from EmpiricalL2
set_option linter.unusedVariables false in
def empirical_transfer : Prop :=
  ∀ {Z : Type*} [MeasurableSpace Z]
    (P : (n : ℕ) → Fin n → Measure Z) [∀ n i, IsProbabilityMeasure (P n i)]
    (g : (n : ℕ) → (Fin n → Z) → Fin n → ℝ)
    (h : ℕ → Z → ℝ) (v : (n : ℕ) → Fin n → Z → ℝ)
    (hm : ∀ n, Measurable (h n)) (vm : ∀ n i, Measurable (v n i))
    {V c : ℝ} (hV : 0 < V) (v0 : ∀ n i x, 0 ≤ v n i x)
    (upper : ∀ n i x, h n x ≠ 0 → v n i x ≤ V)
    (active : ∀ n ω i, g n ω i ≠ 0 → v n i (ω i) ≤ V)
    (Γ : ℕ → ℝ) (hc : 0 < c) (floor : ∀ n, c ≤ Γ n)
    (ref : ∀ n, 0 < n → Γ n = (∑ i, ∫ x, h n x^2 * v n i x ∂P n i)/(n:ℝ))
    (l2 : ∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | δ < (∑ i, (g n ω i - h n (ω i))^2)/(n:ℝ)}) atTop (𝓝 0))
    (either :
      ((∀ n i, Integrable (fun x => h n x^2) (P n i)) ∧
       InferenceToolkit.AvgUI P (fun n _ x => h n x^2)) ∨
      ((∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
        {ω | δ < |(∑ i, h n (ω i)^2*v n i (ω i))/(n:ℝ)/Γ n - 1|}) atTop (𝓝 0)) ∧
       (∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
        {ω | ∃ i, δ*((n:ℝ)*Γ n) < h n (ω i)^2}) atTop (𝓝 0)))),
    (∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | δ < |(∑ i, g n ω i^2*v n i (ω i))/(n:ℝ)/Γ n - 1|}) atTop (𝓝 0)) ∧
    (∀ δ > 0, Tendsto (fun n => (Measure.pi (P n)).real
      {ω | ∃ i, δ*((n:ℝ)*((∑ j, g n ω j^2*v n j (ω j))/(n:ℝ))) < g n ω i^2*v n i (ω i)})
      atTop (𝓝 0)) ∧
    ∀ a b : ℝ, b^2/2-a^2/2-a*(b-a) = (b-a)^2/2 ∧
      let D := (max b 0)^2/2-(max a 0)^2/2-max a 0*(b-a)
      (max b 0-max a 0)^2/2 ≤ D ∧
      (0 ≤ a → 0 ≤ b → D = (b-a)^2/2) ∧
      (a ≤ 0 → b ≤ 0 → D = 0) ∧
      (a < 0 → 0 < b → D = b^2/2) ∧
      (b < 0 → 0 < a → D = a^2/2+a*|b| ∧ (max b 0-max a 0)^2/2 < D)

end Bregman.CLT

namespace Studentized.Reader
open RelativeGram TopologicalSpace
-- ---- \ref{lem:gram} (Real and complex Hilbert spaces, expectation and tail at probability 1/n) ----
-- > Let $B_i$ be independent positive operators of rank at most one on a separable Hilbert space. If $\|B_i\|\le CL$ and $\|n^{-1}\sum_i\E B_i\|\le C$, then $\|n^{-1}\sum_i(B_i-\E B_i)\|=O_p(\sqrt{L\log(2n)/n}+L\log(2n)/n)$.
-- The proof uses operator Bernstein. The average expectation controls the variance.
set_option linter.unusedVariables false in
theorem curvature :
    (∀ {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {B : Fin n → Ω → H →L[ℝ] H} {C L : ℝ}
    (hn : 0 < n) (hc : 0 < C) (hl : 0 ≤ L)
    (hi : letI : MeasurableSpace (H →L[ℝ] H) := borel _
          iIndepFun B μ)
    (hm : ∀ i, AEStronglyMeasurable (B i) μ)
    (hp : ∀ i, ∀ᵐ ω ∂μ, (B i ω).IsPositive)
    (hr : ∀ i, ∀ᵐ ω ∂μ, Module.rank ℝ (LinearMap.range (B i ω).toLinearMap) ≤ 1)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖B i ω‖ ≤ C*L)
    (ha : ‖(n:ℝ)⁻¹ • ∑ i, ∫ ω, B i ω ∂μ‖ ≤ C),
    (∫ ω, error μ B ω ∂μ) ≤ 12*C*rate n L ∧
    μ.real {ω | 8*C*rate n L < error μ B ω} ≤ 1/n) ∧
    (∀ {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [SeparableSpace E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {B : Fin n → Ω → E →L[ℂ] E} {C L : ℝ}
    (hn : 0 < n) (hc : 0 < C) (hl : 0 ≤ L)
    (hi : letI : MeasurableSpace (E →L[ℂ] E) := borel _
          iIndepFun B μ)
    (hm : ∀ i, AEStronglyMeasurable (B i) μ)
    (hp : ∀ i, ∀ᵐ ω ∂μ, (B i ω).IsPositive)
    (hr : ∀ i, ∀ᵐ ω ∂μ, Module.rank ℂ (LinearMap.range (B i ω).toLinearMap) ≤ 1)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖B i ω‖ ≤ C*L)
    (ha : ‖∑ i, ∫ ω, B i ω ∂μ‖ / n ≤ C),
    (∫ ω, ‖∑ i, (B i ω - ∫ w, B i w ∂μ)‖ / n ∂μ) ≤ 12*C*rate n L ∧
    μ.real {ω | 8*C*rate n L < ‖∑ i, (B i ω - ∫ w, B i w ∂μ)‖ / n} ≤ 1/n) :=
  ⟨@RelativeGram.relative_empirical_curvature, @RelativeGram.complex_relative_empirical_curvature⟩

end Studentized.Reader

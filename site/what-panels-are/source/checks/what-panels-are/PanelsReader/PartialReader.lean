module

public import PanelsClosure.AsymptoticAssembly
public import PanelsDiffusion.DiffusionTn

/-!
# Partial Reader Links for Combined Panels Verification (`what-panels-are.tex`)

Separate companion module linking results derived from `PanelsClosure` (QTM job `136272`, with
`r3` scope and rename corrections) and `PanelsDiffusion` (QTM job `136271`, with `r3` docstring
corrections) to narrow parts of `what-panels-are.tex` without modifying
`WhatPanelsAre/MainStatements.lean`, its record, or any existing module.

- `thm_ppq_master_case1_prob` and `thm_entropy_prob` are **finite-sample probability reductions
  under explicit conditions** — no asymptotic closure is claimed.
- `thm_diffusion_tn_case2_horizon` preserves the conditional assumptions of Case 2 and gives
  the extended-real effective horizon bound (retaining exact fits `QΔ2 = 0 ↦ T_n = ⊤`), with
  the penalty-rate assumption placed only on the horizon implication.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace WhatPanelsAre.PanelsReader

open WhatPanelsAre WhatPanelsAre.PanelsClosure PanelsDiffusion

-- ---- \ref{thm:ppq-master} Case 1 finite-sample bound given score identities and auxiliary rate bounds on a good event. Its failure probability and two remainder tails remain open ----
-- > If $V\ge c_V\bar\pi/n$, $\deff=o(\sqrt{nT_n})$ and, in case 1, $P[(1-\pi)|\Delta|^r]\le C_\Delta T_n^{-r/2}$ for some $r\ge4$ with \begin{equation}\label{eq:ppq-master-conds} \sqrt{\frac{n\bar\pi A_n R}{aT_n}}\,(e_n+R)^{\frac{\iota(r-2)}{2r(\iota+2)}}\longrightarrow0, \end{equation} then \begin{equation}\label{eq:linear} \bar D(\hat\tau-\bar\tau)-\mathrm{Bias} =\Pn\alpha S-PS+o_p(\sqrt V). \end{equation}
/-- Finite-sample Case 1 union bound on the linear expansion calling
`ppq_case1_change_mass`, `ppq_case1_R3_rate`, and `linear_expansion_master` (via
`ppq_case1_linear_tail_bound`). Takes a single measure `P` for both sampling and population
integrals, explicit `hV_lo`, `hR3_small`, good-event score equations `hdecomp_cond`, and bare
existentials `(w, u, Δ, I)` in `hR3_dom` carrying the weight-rate, Bregman, change-mass,
`u`-energy, `Δ`-moment, and remainder-domination bounds directly (not tied to `μ - m̃` or an
argmin/estimator; allows `r > 2` where print takes `r ≥ 4`). Leaves `P(G_goodᶜ)`, `P(E_R1)`,
and `P(E_R2)` open; does not claim asymptotic closure, Case 2, `lem:upper-gram`, or
`thm:weierstrass`. -/
theorem thm_ppq_master_case1_prob {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (row : Ω → Fin n → Ω) (α : Ω → Fin n → ℝ)
    (D π Y₀ Y₁ μ m θ θhat : Ω → Ω → ℝ) (A B : Ω → ℝ)
    (G_good : Set Ω)
    {V c_V πbar A_n r_2 D_r e_n R ι r C_u C_Δ C_p C_R ε₁ ε₂ ε₃ : ℝ}
    (hπ : 0 < πbar) (hcV : 0 < c_V) (hε₃ : 0 ≤ ε₃)
    (hA_nn : 0 ≤ A_n) (hr2 : 0 ≤ r_2) (hDr : 0 ≤ D_r)
    (heR : 0 < e_n + R) (hι : 0 < ι) (hr : 2 < r)
    (hCu : 0 ≤ C_u) (hCΔ : 0 ≤ C_Δ) (hCp : 0 ≤ C_p) (hCR : 0 ≤ C_R)
    (hV_lo : c_V * πbar / (n : ℝ) ≤ V)
    (hR3_small :
      (C_u ^ ((1 : ℝ) / 2) * C_Δ ^ (1 / r) * (C_p + 2 * C_R) ^ ((r - 2) / (2 * r))) *
        (Real.sqrt ((n : ℝ) * πbar * A_n) * D_r * r_2 * (e_n + R) ^ (ι * (r - 2) / (2 * r * (ι + 2)))) ≤
      ε₃ * Real.sqrt c_V)
    (hdecomp_cond : ∀ ω ∈ G_good,
      0 < empirical (row ω) (α ω) (D ω) ∧
      Integrable (fun x ↦ (π ω x - (1 - π ω x) * max (θ ω x) 0) * μ ω x) P ∧
      Integrable (fun x ↦ (π ω x - (1 - π ω x) * max (θ ω x) 0) * m ω x) P ∧
      empirical (row ω) (α ω) (fun x ↦ (D ω x - (1 - D ω x) * max (θhat ω x) 0) * m ω x) = A ω ∧
      (∫ x, (π ω x - (1 - π ω x) * max (θ ω x) 0) * m ω x ∂P) = B ω ∧
      (∫ x, (1 - π ω x) * ((if 0 < θ ω x then (1 : ℝ) else 0) * (θhat ω x - θ ω x)) *
        (μ ω x - m ω x) ∂P) = A ω - B ω)
    (hR3_dom : ∀ ω ∈ G_good,
      ∃ (w u Δ I : Fin n → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∀ i, I i = 0 ∨ I i = 1) ∧
        (∀ i, I i ≤ (if θ ω (row ω i) ≤ (e_n + R) ^ (1 / (ι + 2)) then (1 : ℝ) else 0) +
          2 * ppq (θhat ω (row ω i)) (θ ω (row ω i)) / ((e_n + R) ^ (1 / (ι + 2))) ^ 2) ∧
        (∑ i : Fin n, w i * (if θ ω (row ω i) ≤ (e_n + R) ^ (1 / (ι + 2)) then (1 : ℝ) else 0)) ≤
          C_p * ((e_n + R) ^ (1 / (ι + 2))) ^ ι ∧
        (∑ i : Fin n, w i * ppq (θhat ω (row ω i)) (θ ω (row ω i))) ≤ C_R * (e_n + R) ∧
        (∑ i : Fin n, w i * (u i) ^ 2) ≤ C_u * A_n * r_2 ^ 2 ∧
        (∑ i : Fin n, w i * |Δ i| ^ r) ≤ C_Δ * D_r ^ r ∧
        |empirical (row ω) (α ω) (fun x ↦ (1 - D ω x) *
          ((max (θhat ω x) 0 - max (θ ω x) 0) -
            (if 0 < θ ω x then (1 : ℝ) else 0) * (θhat ω x - θ ω x)) * (μ ω x - m ω x))| ≤
          πbar * ∑ i : Fin n, w i * |u i| * |Δ i| * I i) :
    let E_R1 := {ω | ε₁ * Real.sqrt V <
      |empirical (row ω) (α ω) (fun x ↦ (1 - D ω x) *
        (max (θhat ω x) 0 - max (θ ω x) 0) * (Y₀ ω x - μ ω x))|}
    let E_R2 := {ω | ε₂ * Real.sqrt V <
      |empirical (row ω) (α ω) (fun x ↦ (1 - D ω x) *
        ((if 0 < θ ω x then (1 : ℝ) else 0) * (θhat ω x - θ ω x)) * (μ ω x - m ω x)) -
        ∫ x, (1 - π ω x) * ((if 0 < θ ω x then (1 : ℝ) else 0) * (θhat ω x - θ ω x)) *
          (μ ω x - m ω x) ∂P|}
    P.real {ω |
      let E := empirical (row ω) (α ω)
      let J := fun x ↦ D ω x - (1 - D ω x) * max (θ ω x) 0
      let j := fun x ↦ π ω x - (1 - π ω x) * max (θ ω x) 0
      let Δ := fun x ↦ μ ω x - m ω x
      let ε := fun x ↦ Y₀ ω x - μ ω x
      let τhat := (E (fun x ↦ D ω x * Y₁ ω x) - E (fun x ↦ (1 - D ω x) * max (θhat ω x) 0 * Y₀ ω x)) / E (D ω)
      let τ := E (fun x ↦ D ω x * (Y₁ ω x - Y₀ ω x)) / E (D ω)
      (ε₁ + ε₂ + ε₃) * Real.sqrt V <
        |E (D ω) * (τhat - τ) - (∫ x, j x * μ ω x ∂P) -
          (E (fun x ↦ J x * (ε x + Δ x)) - ∫ x, j x * Δ x ∂P)|} ≤
      P.real G_goodᶜ + P.real E_R1 + P.real E_R2 :=
  ppq_case1_linear_tail_bound hn P row α D π Y₀ Y₁ μ m θ θhat A B G_good
    hπ hcV hε₃ hA_nn hr2 hDr heR hι hr hCu hCΔ hCp hCR hV_lo hR3_small hdecomp_cond hR3_dom

-- ---- \ref{thm:entropy} Finite-sample bound using the third dimension condition and auxiliary bounds on a good event. Its failure probability and two remainder tails remain open ----
-- > If $V\ge c_V\bar\pi/n$ and $P[(1-\pi)|\Delta|^r]\le C_\Delta T_n^{-r/2}$ for some $r\ge2$, then \eqref{eq:linear} holds once \[ \Neff(\beta_{\ent})\ll\min\{\sqrt{n\bar\pi},\,\sqrt{nT_n},\, (n\bar\pi T_n/A_n^{2/r})^{\frac{r}{2(r+1)}}\}. \]
/-- Finite-sample union bound on the linear expansion calling `entropy_R3_rate_algebra`,
`entropy_dimension_condition`, and `linear_expansion_master` (via `entropy_linear_tail_bound`).
Takes a single measure `P` for both sampling and population integrals, explicit `hV_lo`,
`hDr_le`, finite-`δ` dimension inequality `hdim`, `hconst_small`, good-event score equations
`hdecomp_cond`, and bare existentials `(w, B_vec, Δ)` in `hR3_dom` carrying the envelope,
Bregman, and `Δ`-moment bounds directly (not tied to `μ - m̃` or an argmin/estimator; allows
`r > 1` where print takes `r ≥ 2`). Leaves `P(G_goodᶜ)`, `P(E_R1)`, and `P(E_R2)` open; does
not claim asymptotic closure, sup-norm bound, dependent-design `def:symm`, `lem:upper-gram`, or
`thm:weierstrass`. -/
theorem thm_entropy_prob {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (row : Ω → Fin n → Ω) (α : Ω → Fin n → ℝ)
    (D π Y₀ Y₁ μ m θ θhat : Ω → Ω → ℝ) (A B : Ω → ℝ)
    (G_good : Set Ω)
    {V c_V πbar T_n A_n d D_r r C_B C_Q C_Δ δ ε₁ ε₂ ε₃ : ℝ}
    (hπ : 0 < πbar) (hT : 0 < T_n) (hA : 0 < A_n) (hd : 0 < d) (hDr_nn : 0 ≤ D_r)
    (hr : 1 < r) (hCB : 0 ≤ C_B) (hCQ : 0 ≤ C_Q) (hCΔ : 0 ≤ C_Δ)
    (hcV : 0 < c_V) (hδ : 0 < δ) (hε₃ : 0 ≤ ε₃)
    (hV_lo : c_V * πbar / (n : ℝ) ≤ V)
    (hDr_le : D_r ≤ 1 / Real.sqrt T_n)
    (hdim : d ≤ δ * ((n : ℝ) * πbar * T_n / A_n ^ (2 / r)) ^ (r / (2 * (r + 1))))
    (hconst_small :
      (C_B ^ (1 / r) * C_Q ^ (1 - 1 / r) * C_Δ ^ (1 / r)) * δ ^ (1 + 1 / r) ≤
        ε₃ * Real.sqrt c_V)
    (hdecomp_cond : ∀ ω ∈ G_good,
      0 < empirical (row ω) (α ω) (D ω) ∧
      Integrable (fun x ↦ (π ω x - (1 - π ω x) * Real.exp (θ ω x)) * μ ω x) P ∧
      Integrable (fun x ↦ (π ω x - (1 - π ω x) * Real.exp (θ ω x)) * m ω x) P ∧
      empirical (row ω) (α ω) (fun x ↦ (D ω x - (1 - D ω x) * Real.exp (θhat ω x)) * m ω x) = A ω ∧
      (∫ x, (π ω x - (1 - π ω x) * Real.exp (θ ω x)) * m ω x ∂P) = B ω ∧
      (∫ x, (1 - π ω x) * (Real.exp (θ ω x) * (θhat ω x - θ ω x)) * (μ ω x - m ω x) ∂P) = A ω - B ω)
    (hR3_dom : ∀ ω ∈ G_good,
      ∃ (w B_vec Δ : Fin n → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ B_vec i) ∧
        (∀ i, B_vec i ≤ C_B * A_n * d * (d / ((n : ℝ) * πbar))) ∧
        (∑ i : Fin n, w i * B_vec i) ≤ C_Q * (d / ((n : ℝ) * πbar)) ∧
        (∑ i : Fin n, w i * |Δ i| ^ r) ≤ C_Δ * D_r ^ r ∧
        |empirical (row ω) (α ω) (fun x ↦ (1 - D ω x) *
          ((Real.exp (θhat ω x) - Real.exp (θ ω x)) -
            Real.exp (θ ω x) * (θhat ω x - θ ω x)) * (μ ω x - m ω x))| ≤
          πbar * ∑ i : Fin n, w i * B_vec i * |Δ i|) :
    let E_R1 := {ω | ε₁ * Real.sqrt V <
      |empirical (row ω) (α ω) (fun x ↦ (1 - D ω x) *
        (Real.exp (θhat ω x) - Real.exp (θ ω x)) * (Y₀ ω x - μ ω x))|}
    let E_R2 := {ω | ε₂ * Real.sqrt V <
      |empirical (row ω) (α ω) (fun x ↦ (1 - D ω x) *
        (Real.exp (θ ω x) * (θhat ω x - θ ω x)) * (μ ω x - m ω x)) -
        ∫ x, (1 - π ω x) * (Real.exp (θ ω x) * (θhat ω x - θ ω x)) * (μ ω x - m ω x) ∂P|}
    P.real {ω |
      let E := empirical (row ω) (α ω)
      let J := fun x ↦ D ω x - (1 - D ω x) * Real.exp (θ ω x)
      let j := fun x ↦ π ω x - (1 - π ω x) * Real.exp (θ ω x)
      let Δ := fun x ↦ μ ω x - m ω x
      let ε := fun x ↦ Y₀ ω x - μ ω x
      let τhat := (E (fun x ↦ D ω x * Y₁ ω x) - E (fun x ↦ (1 - D ω x) * Real.exp (θhat ω x) * Y₀ ω x)) / E (D ω)
      let τ := E (fun x ↦ D ω x * (Y₁ ω x - Y₀ ω x)) / E (D ω)
      (ε₁ + ε₂ + ε₃) * Real.sqrt V <
        |E (D ω) * (τhat - τ) - (∫ x, j x * μ ω x ∂P) -
          (E (fun x ↦ J x * (ε x + Δ x)) - ∫ x, j x * Δ x ∂P)|} ≤
      P.real G_goodᶜ + P.real E_R1 + P.real E_R2 :=
  entropy_linear_tail_bound hn P row α D π Y₀ Y₁ μ m θ θhat A B G_good
    hπ hT hA hd hDr_nn hr hCB hCQ hCΔ hcV hδ hε₃ hV_lo hDr_le hdim hconst_small
    hdecomp_cond hR3_dom

-- ---- \ref{thm:diffusion-tn} Case 2 error and horizon bounds given the margin and pilot rates, donor orthogonality, active-set optimality, Assumption (b) bounds and candidate error ----
-- > Then \[ P[(1-\pi)\Delta^2]+\beta\rho^2(\tilde\mu)\lesssim\tmix/H+\beta. \] Thus $T_n\gtrsim H/\tmix$ if $\beta\lesssim\tmix/H$.
/-- Case 2 asymptotic MSE-plus-penalty bound along filter `l` and extended-real effective horizon
lower bound (retaining exact fits `QΔ2 = 0 ↦ T_n = ⊤` via `PanelsDiffusion.effectiveHorizon`),
preserving all conditional assumptions explicitly (`horth_f`, `horth_v`, `horth_A` from
`PanelsDiffusion.donor_condExp_orth`, active-set optimality `hopt`, `lem:pinning` margin `hm`,
`he_tendsto`, `he_rate`, interpolation bounds `hdom`/`hsup`, and candidate error `hcand`).
No cross-row independence is assumed, and the penalty-rate assumption `η i ≤ Cη * (τ i / H i)`
is required only for the `effectiveHorizon` implication. Does not cover Case 1 (separate
`PanelsDiffusion.diffusion_tn_case1`), `lem:kv` SDE/BDG inputs (`hito`, `hbdg`, `hoffset_bd`),
`M⁻¹` bi-Lipschitz extension, or `PanelsDiffusion.candidate_error_Lr`. -/
theorem thm_diffusion_tn_case2_horizon {ιJ : Type*} {l : Filter ιJ}
    {Ω : ιJ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (Q : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (Q i)]
    {g odds μ μp μtilde fstar : ∀ i, Ω i → ℝ}
    {penalty τ H η ρμtilde ρμp ρv v2 : ιJ → ℝ}
    {τ₀ Cm ι cdon Cinf θ CF Ccand Ce : ℝ}
    (hQ1 : ∀ i, (Q i).real univ ≤ 1)
    (hτ₀ : 0 < τ₀) (hCm : 0 ≤ Cm) (hι : 0 < ι)
    (hcdon : 0 < cdon) (hCinf : 0 < Cinf) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hCF : 0 ≤ CF) (hCcand : 0 ≤ Ccand) (hτ : ∀ i, 0 < τ i) (hH : ∀ i, 0 < H i)
    (hη : ∀ i, 0 < η i) (hCe : 0 ≤ Ce)
    (hg : ∀ i, Measurable (g i)) (ho : ∀ i, Measurable (odds i))
    (hi : ∀ i, Integrable (fun x ↦ WhatPanelsAre.ppq (g i x) (odds i x)) (Q i))
    (hp : ∀ i, 0 ≤ penalty i)
    (hm : ∀ i s, 0 < s → s ≤ τ₀ → (Q i).real {x | odds i x < s} ≤ Cm * s ^ ι)
    (he_tendsto : Tendsto (fun i ↦
      (∫ x, WhatPanelsAre.ppq (g i x) (odds i x) ∂(Q i)) + penalty i) l (𝓝 0))
    (he_rate : ∀ i, (((∫ x, WhatPanelsAre.ppq (g i x) (odds i x) ∂(Q i)) + penalty i) ^
      (ι / (θ * (ι + 2)))) ≤ Ce * (τ i / H i + η i))
    (horth_f : ∀ i, ∫ ω, (μp i ω - fstar i ω) * (μ i ω - μp i ω) ∂(Q i) = 0)
    (horth_v : ∀ i, ∫ ω, (μtilde i ω - μp i ω) * (μ i ω - μp i ω) ∂(Q i) = 0)
    (horth_A : ∀ i, ∫ ω in {x | 0 < g i x}, (μp i ω - μtilde i ω) * (μ i ω - μp i ω) ∂(Q i) = 0)
    (hopt : ∀ i, (∫ ω in {x | 0 < g i x}, (μtilde i ω - μ i ω) ^ 2 ∂(Q i)) + 2 * η i * ρμtilde i ^ 2 ≤
      (∫ ω in {x | 0 < g i x}, (μp i ω - μ i ω) ^ 2 ∂(Q i)) + 2 * η i * ρμp i ^ 2)
    (hμp_int : ∀ i, Integrable (fun ω ↦ (μ i ω - μp i ω) ^ 2) (Q i))
    (hv_int : ∀ i, Integrable (fun ω ↦ (μtilde i ω - μp i ω) ^ 2) (Q i))
    (hpf_int : ∀ i, Integrable (fun ω ↦ (μp i ω - fstar i ω) ^ 2) (Q i))
    (hcf_int : ∀ i, Integrable (fun ω ↦ (μp i ω - fstar i ω) * (μ i ω - μp i ω)) (Q i))
    (hcv_int : ∀ i, Integrable (fun ω ↦ (μtilde i ω - μp i ω) * (μ i ω - μp i ω)) (Q i))
    (hρμp : ∀ i, 0 ≤ ρμp i ∧ ρμp i ≤ CF) (hρμtilde_nn : ∀ i, 0 ≤ ρμtilde i)
    (hρv : ∀ i, 0 ≤ ρv i ∧ ρv i ≤ ρμtilde i + ρμp i)
    (hv2_nn : ∀ i, 0 ≤ v2 i) (hdom : ∀ i, cdon * v2 i ^ 2 ≤ ∫ ω, (μtilde i ω - μp i ω) ^ 2 ∂(Q i))
    (hsup : ∀ i, ∀ᵐ ω ∂(Q i), |μtilde i ω - μp i ω| ≤ Cinf * v2 i ^ (1 - θ) * (v2 i + ρv i) ^ θ)
    (hcand : ∀ i, ∫ ω, (μ i ω - fstar i ω) ^ 2 ∂(Q i) ≤ Ccand * (τ i / H i)) :
    let Cb := max (Cm * (2 : ℝ) ^ ι + 2) ((2 / τ₀) ^ ι)
    let Cint := interpConst cdon Cinf θ
    let Ctot := Ccand + 5 * CF ^ 2 + 8 * Cint * CF ^ 2 * Cb ^ (1 / θ) * Ce
    ∀ᶠ i in l,
      let QΔ2 := ∫ ω, (μ i ω - μtilde i ω) ^ 2 ∂(Q i)
      QΔ2 + η i * ρμtilde i ^ 2 ≤ Ctot * (τ i / H i + η i) ∧
      (∀ {Cη : ℝ}, 0 ≤ Cη → 0 < Ctot → η i ≤ Cη * (τ i / H i) →
        ENNReal.ofReal ((Ctot * (1 + Cη))⁻¹ * (H i / τ i)) ≤ effectiveHorizon QΔ2) := by
  intro Cb Cint Ctot
  have hmain := diffusion_tn_case2_asymp Q hQ1 hτ₀ hCm hι hcdon hCinf hθ0 hθ1 hCF hCcand
    hτ hH hη hCe hg ho hi hp hm he_tendsto he_rate horth_f horth_v horth_A hopt
    hμp_int hv_int hpf_int hcf_int hcv_int hρμp hρμtilde_nn hρv hv2_nn hdom hsup hcand
  filter_upwards [hmain] with i hi_bd
  refine ⟨hi_bd, ?_⟩
  intro Cη hCη hCtot hη_le
  have hQΔ2_le : (∫ ω, (μ i ω - μtilde i ω) ^ 2 ∂(Q i)) ≤ Ctot * (τ i / H i + η i) := by
    have hpen : 0 ≤ η i * ρμtilde i ^ 2 := mul_nonneg (hη i).le (sq_nonneg _)
    linarith
  exact effective_horizon_ennreal_lb hCtot hCη (hτ i) (hH i) hη_le hQΔ2_le

end WhatPanelsAre.PanelsReader

import CPStrictAssembly
import CPOnline

namespace CoupledPhaseBandits.Reader

section SuperDonsker
open MeasureTheory ProbabilityTheory Finset Filter ComplexBilinearNeumann
open scoped BigOperators InnerProductSpace Topology
open CP4Instance CP4Adaptive CP4Bridge CP4NoFlip CP4GuardUnion CP4Trunc CP4TruncReal CP4Full
  CP4NoiseW CP4ResidGrid CP4ResidGridG CP4ResidReturn CP4NoiseGrid CP4NoiseRate2 CP4Rate CP4Part2Full CP4Eta
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- ---- \ref{thm:cp-balance} ----
-- > \begin{theorem}[Propensity-free coupled-phase balancing]
-- > \label{thm:cp-balance}
-- > Suppose the policy, regressions and errors satisfy the assumptions of \Cref{thm:super-donsker}.
-- > Let $L(\eta)\le C_L\eta^{-\alpha}$ for $0<\eta\le1$ and some $0<\alpha<1$.
-- > For some $\kappa_\gamma\in(0,1]$ with $\kappa_\mu+\kappa_\gamma>\alpha$, suppose the function
-- > \[
-- >  x\longmapsto\left\{\sum_{b=1}^{T_n}\frac{\abs{B_b}}n\psi_k(\Theta_{b-1}\Phi(x))\right\}^{-1}
-- > \]
-- > has $[\hh]^{\kappa_\gamma}$ norm at most $C_\gamma$ for every $n$, arm $k$ and tuple with $\max_b\norm{\Theta_{b-1}}_{\mathrm F}\le C_\Theta n^{\nu_\Theta}$.
-- > Let $\eta_n\asymp n^{-a}$ be deterministic and $T_n\le C_T n^\zeta$, where
-- > \[
-- >  \frac{1}{\kappa_\mu+\kappa_\gamma}<a<\frac1\alpha,\qquad
-- >  a(\alpha-\kappa_\gamma)<\frac13,\qquad
-- >  0\le\zeta<\min\left\{\frac{1-a\alpha}{8},a\kappa_\mu\right\}.
-- > \]
-- > Then~\eqref{eq:cp-ar-expansion} holds with $\hat\theta_k^{\mathrm{CP-Bal}}$ in place of $\hat\theta_k^{\mathrm{CP-AR}}$ under \textrm{CP4}.
-- > \end{theorem}
-- class: full. The printed rate conditions suffice for growing batch counts.
-- The proof derives the moment bounds, finite-arm regression bound and initial cutoff.
open Classical in
theorem thm_super_donsker_part2_interp_strict {a c₁ c₂ : ℝ} {η : ℕ → ℝ}
    (hc₁ : 0 < c₁)
    (hηev : ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ (-a) ≤ η n ∧ η n ≤ c₂ * (n : ℝ) ^ (-a)) {ιφ : Type*}
    (P : Measure X) [IsProbabilityMeasure P]
    {Kf : X → H} {κ ε : ℝ}
    (hK_sm : StronglyMeasurable Kf) (hK_bd : ∀ x, ‖Kf x‖ ≤ κ)
    (htot : ∀ f : H, (∀ x, ⟪f, Kf x⟫_ℝ = 0) → f = 0) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (e : H) (he : (e = 0 ∧ ∀ f : H, (∫ x, ⟪Kf x, f⟫_ℝ ∂P) = 0) ∨ (∀ x, ⟪Kf x, e⟫_ℝ = 1))
    {C_L α : ℝ} (hCL : 0 < C_L) (hα : 0 ≤ α)
    (hlev : ∀ (v : ℝ) (hv : 0 < v), v ≤ 1 →
      leverageCap P (feature_memLp_of_bound (P := P) hK_sm hK_bd) hv ≤ C_L * v ^ (-α))
    {nA d : ℕ} {ψ : (Fin nA → ℝ) → Fin nA → ℝ} {Lψ : NNReal} (hψ : LipschitzWith Lψ ψ)
    (hsum : ∀ v, ∑ j, ψ v j = 1) (hfloor : ∀ v j, ε ≤ ψ v j)
    {Φ : X → Fin d → ℝ} (mΦ : Measurable Φ) {BΦ : ℝ} (hB : 0 ≤ BΦ)
    (hΦ : ∀ x j, |Φ x j| ≤ BΦ) {CΘ ν : ℝ} (hC : 0 ≤ CΘ) (hν : 0 ≤ ν)
    (T : ℕ → ℕ) (batch : ∀ n, Fin n → Fin (T n)) {CT ζ : ℝ} (hCT : 0 ≤ CT) (hζ0 : 0 ≤ ζ)
    (hT : ∀ n, 1 ≤ n → (T n : ℝ) ≤ CT * (n : ℝ) ^ ζ)
    (φ : HilbertBasis ιφ ℝ (Lp ℝ 2 P)) (l : ιφ → ℝ) (hl : ∀ i, 0 ≤ l i)
    (heig : ∀ i, rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)
      ((rkhsInclusion P (feature_memLp_of_bound (P := P) hK_sm hK_bd)).adjoint (φ i)) =
      l i • φ i)
    {κγ : ℝ} (hκγ0 : 0 < κγ) (hκγ1 : κγ ≤ 1) {I : ℝ} (hI : 0 < I)
    (hγ_int : ∀ (k : Fin nA) (n : ℕ),
      ∀ Θ ∈ {Θ : Fin (T n) × Fin nA × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν},
      MemInterpSpace φ l κγ ((memLp_retroWeight P hε hsum hfloor hψ mΦ (batch n) Θ k).toLp
        (retroWeight ψ Φ (batch n) Θ k)) ∧
      interpNorm φ l κγ ((memLp_retroWeight P hε hsum hfloor hψ mΦ (batch n) Θ k).toLp
        (retroWeight ψ Φ (batch n) Θ k)) ≤ I)
    {M_μ κμ : ℝ} (μ_fn : Fin nA → X → ℝ) (hμ_m : ∀ k, Measurable (μ_fn k)) (hM0 : 0 ≤ M_μ)
    (hμ_bd : ∀ k x, |μ_fn k x| ≤ M_μ) (hμ_mem : ∀ k, MemLp (μ_fn k) 2 P)
    (hκμ0 : 0 ≤ κμ) (hκμ1 : κμ ≤ 1)
    (hμ_int : ∀ k, MemInterpSpace φ l κμ ((hμ_mem k).toLp (μ_fn k)))
    (Pt : Measure (X × (Fin nA → ℝ))) [IsProbabilityMeasure Pt] (hP : Pt.map Prod.fst = P)
    (Kerr : Fin nA → Kernel X ℝ) [∀ k, IsMarkovKernel (Kerr k)]
    (hk : ∀ k, Pt.map (fun z : X × (Fin nA → ℝ) => (z.1, z.2 k)) = P ⊗ₘ Kerr k)
    {M3 : ℝ} (hM3_0 : 0 ≤ M3)
    (h3 : ∀ k x, Integrable (fun y : ℝ => |y| ^ 3) (Kerr k x))
    (hmean : ∀ k x, ∫ y, y ∂Kerr k x = 0) (hM3 : ∀ k x, ∫ y, |y| ^ 3 ∂Kerr k x ≤ M3)
    (θ : Fin nA → ℝ)
    (ha : 1 / (κμ + κγ) < a) (hd : a * (α - κγ) < 1 / 3)
    (hζ : ζ < min ((1 - a * α) / 8) (a * κμ))
    (Θh : ∀ n, VTTable n (X × (Fin nA → ℝ)) ℝ (Fin 4 → ℝ) → (Fin (T n) × Fin nA × Fin d → ℝ))
    (hbatch : ∀ n, Monotone (batch n))
    (hobs : ∀ n (b : Fin (T n)), obsMeasurable ψ Φ (batch n) θ μ_fn (Θh n) b)
    (hΘ : Tendsto (fun n => (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw
      ComplexPhase.unifS3).real {ω | Θh n ω ∉
        {Θ : Fin (T n) × Fin nA × Fin d → ℝ | ∀ b, frob Θ b ≤ CΘ * (n : ℝ) ^ ν}}) atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 ≤ n →
      (vtTableLaw n Pt (errSlot X (Fin nA → ℝ)) armLaw ComplexPhase.unifS3).real
        {ω | ¬ (∀ (k : Fin nA) (Aω : Fin n → Fin nA),
          (∀ j, ind Aω k j =
            (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k j (ω j).1.1.1.1 (ω j).1.2 : ℂ)) →
          ∀ Y : Fin n → ℝ, (∀ j, Aω j = k → Y j = θ k + μ_fn k (ω j).1.1.1.1 + (ω j).1.1.1.2 k) →
            (∀ c, cpGuard Kf (η n) (1 / 100) (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k)
              (projT ω) Aω k c) ∧
            Real.sqrt n * |thetaBal (kerKf Kf) (fun j => (ω j).1.1.1.1) Aω k (η n)
                (cpGuard Kf (η n) (1 / 100) (realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k)
                  (projT ω) Aω k)
                (fun j c => ComplexPhase.phaseCol c (ω j).2) Y - θ k -
              (n : ℝ)⁻¹ * ∑ t, (μ_fn k (ω t).1.1.1.1 +
                realArm ψ Φ (batch n) (tauHat nA ω) (Θh n ω) k t (ω t).1.1.1.1 (ω t).1.2 *
                  vtInvProp n (fun t x => policyAtTau ψ Φ (batch n) (tauHat nA ω) (Θh n ω) t x k)
                    (ω t).1.1.1.1 *
                  (ω t).1.1.1.2 k)| ≤ s)} ≤ δ := by
  have hPtot := parameters_of_batches nA d hT
  obtain ⟨hint, hPt3, hPtM3, hsq, hvar, hK1P, hKp, hKpP⟩ :=
    third_moment_consequences P Pt Kerr hk hM3_0 h3 hM3
  obtain ⟨τbar, hτn, hτ, hτbar_top⟩ := exists_init_cutoff
  obtain ⟨Iμ, hIμ, hIμ_bd⟩ := finite_arm_bound
    (fun k => interpNorm φ l κμ ((hμ_mem k).toLp (μ_fn k)))
  have hsumκ := add_pos_of_nonneg_of_pos hκμ0 hκγ0
  have ha0 := (one_div_pos.mpr hsumκ).trans ha
  have hbias : 1 < a * (κγ + κμ) := by
    rw [add_comm κγ κμ]
    exact (div_lt_iff₀ hsumκ).mp ha
  exact FixedEpoch.balance_expansion_adaptive_asymp_obs_of_interp_strict hc₁ hηev P hK_sm hK_bd htot
    hε hε1 hκ e he ha0.le hCL hα hlev hψ hsum hfloor mΦ hB hΦ hC hν T batch (by positivity)
    hζ0 hPtot τbar hτn zero_le_one hτ φ l hl heig hκγ0.le hκγ1 hI hγ_int μ_fn hμ_m hM0 hμ_bd
    hμ_mem hκμ0 hκμ1 hμ_int hIμ hIμ_bd Pt hP Kerr hk hM3_0 hint h3 hmean hM3 hPt3 hPtM3
    (Real.sqrt_nonneg _) hsq hvar hK1P hKp hKpP θ (lt_min_iff.mp hζ).1 (mul_pos ha0 hκγ0)
    hd (lt_min_iff.mp hζ).2 hbias Θh hbatch hobs hτbar_top hΘ hs hδ

end SuperDonsker

end CoupledPhaseBandits.Reader

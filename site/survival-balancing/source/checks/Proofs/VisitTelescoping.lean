import DynStatementsVisits

/-!
# `\ref{lem:bellman-telescoping}` at discrete visits: the algebraic parts (M1b)

This file holds the per-record identities behind `\ref{lem:bellman-telescoping}` at visits.

* `psiDR_term_decomp` is Part 1, the exact decomposition, one record at a time.
  `psiDR_decomp` averages it over a sample.
* `imbalance_second_line` is the second line of `\eqref{eq:bellman-imbalance-main}`
  (summation by parts). Part 2 uses it with `γ = γ_{\dot ψ}`, `ω_t = γ_{\dot ψ,t}I_t`.

The measure-theoretic parts (mean zero, the Feynman–Kac adjoint, variance domination) are in
`VisitTelescopingProb`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace SurvivalDynamics

variable {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- The noise term `⟨γ, Λ_O^{noise}⟩` at visits:
`∑_{t<K-1} γ_t I_t(μ_{t+1} - μ_t) + γ_{K-1}I_{K-1}(Y_T - μ_{K-1})`. -/
def noiseTerm (γ μ : VisitFn k d) (r : Obs k d) : ℝ :=
  ∑ t, γ t (r.1 t) * ind (regB r t) * (nextValY μ r t - μ t (r.1 t))

theorem nextVal_sub (μ μhat : VisitFn k d) (r : Obs k d) (t : Fin (k + 1)) :
    nextVal (μ - μhat) r t = nextValY μ r t - nextValY μhat r t := by
  unfold nextVal nextValY
  split_ifs <;> simp

-- ---- \ref{lem:bellman-telescoping} (Part 1, at visits; quoted at `1e6277d`. At `9b90e58` this is the
-- `r ≡ 0` case of `psiDRr_decomp` in `VisitTelescopingR`) ----
--> \emph{(Exact decomposition.)} For every $\hgamma \in \mathcal{A}$, $\hat\mu \in \mathcal{S}$, and sample $\hP$,
--> \hat\psi_{\mathrm{DR}} - \psi
-->   = (\hP - \P)\ell_0(\mu)
-->   + \hP\bigl[\inner{\hgamma}{\Lambda_O^{\mathrm{noise}}}\bigr]
-->   - \ell_{\hgamma,\hP}(\mu - \hat\mu),
--> … and $\sum_{t=0}^{K-2}\hgamma_t I_t(\mu_{t+1} - \mu_t) + \hgamma_{K-1}I_{K-1}(Y_T - \mu_{K-1})$ in discrete time.
/-- Part 1, one record at a time. -/
theorem psiDR_term_decomp (μ μhat γ : VisitFn k d) (r : Obs k d) :
    μhat 0 (r.1 0) + ∑ t, γ t (r.1 t) * ind (regB r t) * (nextValY μhat r t - μhat t (r.1 t)) =
      μ 0 (r.1 0) + noiseTerm γ μ r - imbalanceTerm γ (μ - μhat) r := by
  simp only [noiseTerm, imbalanceTerm, nextVal_sub, Pi.sub_apply]
  have : ∀ t, γ t (r.1 t) * ind (regB r t) * (nextValY μhat r t - μhat t (r.1 t)) =
      γ t (r.1 t) * ind (regB r t) * (nextValY μ r t - μ t (r.1 t)) +
        γ t (r.1 t) * ind (regB r t) * (μ t (r.1 t) - μhat t (r.1 t) -
          (nextValY μ r t - nextValY μhat r t)) := fun t => by ring
  rw [Finset.sum_congr rfl fun t _ => this t, Finset.sum_add_distrib]
  ring

/-- **`\ref{lem:bellman-telescoping}`(1)** at visits, averaged over a sample `o`:
`\hat ψ_{DR} - ψ = (\hP μ₀ - ψ) + \hP[⟨\hat γ, Λ^{noise}⟩] - ℓ_{\hat γ,\hP}(μ - \hat μ)`.
With `ψ = \P μ₀(X₀)` (identification, `VisitTelescopingProb`), the first term is
`(\hP - \P)ℓ₀(μ)`. -/
theorem psiDR_decomp {n : ℕ} (o : Fin n → Obs k d) (μ μhat γ : VisitFn k d) (ψ : ℝ) :
    psiDR o μhat γ - ψ =
      ((sampleAvg o).real (fun r => μ 0 (r.1 0)) - ψ) + (sampleAvg o).real (noiseTerm γ μ) -
        ell (sampleAvg o) γ (μ - μhat) := by
  have h := fun i => psiDR_term_decomp μ μhat γ (o i)
  simp only [psiDR, ell, sampleAvg]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub,
    mul_add]
  ring

/-- `γ_{t-1}(X_{t-1})I_{t-1}`, with `γ_{-1}I_{-1} := 1`. -/
def prevW (γ : VisitFn k d) (r : Obs k d) (t : Fin (k + 1)) : ℝ :=
  if h : t.val = 0 then 1 else
    γ ⟨t.val - 1, by omega⟩ (r.1 ⟨t.val - 1, by omega⟩) * ind (regB r ⟨t.val - 1, by omega⟩)

-- ---- \ref{eq:bellman-imbalance-main} (second line) ----
-->   &= \sum_{t=0}^{K-1}
-->     \hP\bigl[\{\gamma_{t-1}(X_{t-1})\, I_{t-1} - \gamma_t(X_t)\, I_t\}\,
-->       h_t(X_t)\bigr]
-->   \qqtext{with} \gamma_{-1} I_{-1} := 1.
/-- The two lines of `\eqref{eq:bellman-imbalance-main}` agree record by record (summation by parts). -/
theorem imbalance_second_line (γ h : VisitFn k d) (r : Obs k d) :
    imbalanceTerm γ h r = ∑ t, (prevW γ r t - γ t (r.1 t) * ind (regB r t)) * h t (r.1 t) := by
  simp only [imbalanceTerm, mul_sub, Finset.sum_sub_distrib, sub_mul]
  -- `∑_t γ_tI_t h_{t+1}(X_{t+1}) = ∑_{t ≥ 1} γ_{t-1}I_{t-1}h_t(X_t)`
  have hnext : ∑ t, γ t (r.1 t) * ind (regB r t) * nextVal h r t =
      ∑ i : Fin k, γ i.castSucc (r.1 i.castSucc) * ind (regB r i.castSucc) * h i.succ (r.1 i.succ) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : nextVal h r (Fin.last k) = 0 := by simp [nextVal]
    rw [hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold nextVal
    split_ifs with hi
    · have e : (⟨(i.castSucc : Fin (k + 1)).val + 1, hi⟩ : Fin (k + 1)) = i.succ := by ext; simp
      rw [e]
    · exfalso; apply hi; simp
  have hprev : ∑ t, prevW γ r t * h t (r.1 t) =
      h 0 (r.1 0) + ∑ i : Fin k, γ i.castSucc (r.1 i.castSucc) * ind (regB r i.castSucc) *
        h i.succ (r.1 i.succ) := by
    rw [Fin.sum_univ_succ]
    congr 1
    simp [prevW]
  rw [hprev, hnext]
  ring

end SurvivalDynamics

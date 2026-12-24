import Decoupling.Statements

/-!
# The strong-factor bias bound

Proof of `StrongFactorBiasPremise`, the deterministic Proposition
`\ref{proposition:sc-strong-factors-bias}`.
-/

open Matrix
open scoped RealInnerProductSpace

namespace Decoupling

namespace StrongFactor

variable {m k : ℕ} (Ab : Matrix (Fin m) (Fin k) ℝ)

/-- `(Ā a)'(Ā b) = a'(ĀᵀĀ) b`. -/
lemma mulVec_dot_mulVec (a b : Fin k → ℝ) :
    (Ab *ᵥ a) ⬝ᵥ (Ab *ᵥ b) = a ⬝ᵥ ((Abᴴ * Ab) *ᵥ b) := by
  rw [← mulVec_mulVec, dotProduct_mulVec a, conjTranspose_eq_transpose_of_trivial,
    vecMul_transpose]

local notation "hM" => isHermitian_conjTranspose_mul_self Ab

/-- The eigenvectors of `ĀᵀĀ` as plain vectors. -/
noncomputable abbrev u (i : Fin k) : Fin k → ℝ := ⇑((hM).eigenvectorBasis i)

/-- The eigenvalues of `ĀᵀĀ`. -/
noncomputable abbrev lam (i : Fin k) : ℝ := (hM).eigenvalues i

lemma u_dot (i j : Fin k) : u Ab i ⬝ᵥ u Ab j = if i = j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp ((hM).eigenvectorBasis).orthonormal) j i
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [h]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

lemma sum_u (x : Fin k → ℝ) : ∑ i, (u Ab i ⬝ᵥ x) • u Ab i = x := by
  have h := ((hM).eigenvectorBasis).sum_repr' (WithLp.toLp 2 x)
  have h2 := congrArg WithLp.ofLp h
  rw [WithLp.ofLp_sum] at h2
  simp only [WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h2
  simp only [dotProduct_comm x] at h2
  exact h2

lemma mulVec_u_dot (i j : Fin k) :
    (Ab *ᵥ u Ab i) ⬝ᵥ (Ab *ᵥ u Ab j) = if i = j then lam Ab i else 0 := by
  rw [mulVec_dot_mulVec, (hM).mulVec_eigenvectorBasis, dotProduct_smul, u_dot]
  by_cases hij : i = j
  · subst hij; simp; rfl
  · simp [hij]

/-- The coefficients of the projection onto the row space. -/
noncomputable def coef (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  if 0 < lam Ab i then u Ab i ⬝ᵥ x else 0

/-- The projection of `x` onto the row space of `Ā`. -/
noncomputable def proj (x : Fin k → ℝ) : Fin k → ℝ := ∑ i, coef Ab x i • u Ab i

lemma mulVec_proj (x : Fin k → ℝ) : Ab *ᵥ proj Ab x = Ab *ᵥ x := by
  have hzero : ∀ i, lam Ab i ≤ 0 → Ab *ᵥ u Ab i = 0 := by
    intro i hi
    have h0 : lam Ab i = 0 := le_antisymm hi (eigenvalues_conjTranspose_mul_self_nonneg Ab i)
    have := mulVec_u_dot Ab i i
    simp only [eq_self, ite_true, h0] at this
    exact dotProduct_self_eq_zero.mp this
  conv_rhs => rw [← sum_u Ab x]
  rw [proj, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_smul, mulVec_smul, coef]
  split_ifs with h
  · rfl
  · rw [hzero i (not_lt.mp h)]; simp

lemma proj_dot (x : Fin k → ℝ) : proj Ab x ⬝ᵥ proj Ab x = ∑ i, coef Ab x i ^ 2 := by
  simp only [proj, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, u_dot,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_ite_eq']
  ring

lemma mulVec_proj_dot (x : Fin k → ℝ) :
    (Ab *ᵥ proj Ab x) ⬝ᵥ (Ab *ᵥ proj Ab x) = ∑ i, lam Ab i * coef Ab x i ^ 2 := by
  simp only [proj, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, mulVec_u_dot, smul_eq_mul, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_ite_eq']
  ring

/-- On the row space, `‖Āw‖² ≥ t‖w‖²` for any `t` below every positive eigenvalue. -/
lemma lower_bound (x : Fin k → ℝ) (t : ℝ) (ht : ∀ i, 0 < lam Ab i → t ≤ lam Ab i) :
    t * (proj Ab x ⬝ᵥ proj Ab x) ≤ (Ab *ᵥ proj Ab x) ⬝ᵥ (Ab *ᵥ proj Ab x) := by
  rw [proj_dot, mulVec_proj_dot, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : 0 < lam Ab i
  · exact mul_le_mul_of_nonneg_right (ht i h) (sq_nonneg _)
  · simp [coef, h]

/-- `Ā ≠ 0` gives a positive eigenvalue of `ĀᵀĀ`. -/
lemma exists_pos_lam (h : Ab ≠ 0) : ∃ i, 0 < lam Ab i := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  apply h
  have hx : ∀ x, Ab *ᵥ x = 0 := by
    intro x
    rw [← mulVec_proj]
    have : proj Ab x = 0 := by
      simp [proj, coef, fun i ↦ not_lt.mpr (hcon i)]
    rw [this, mulVec_zero]
  ext i j
  have := congrFun (hx (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

/-- The smallest positive eigenvalue `s_min²` of `ĀᵀĀ`. -/
noncomputable abbrev smin2 : ℝ := sInf {s : ℝ | 0 < s ∧ ∃ i, lam Ab i = s}

lemma smin2_pos_le (h : Ab ≠ 0) :
    0 < smin2 Ab ∧ ∀ i, 0 < lam Ab i → smin2 Ab ≤ lam Ab i := by
  set S := {s : ℝ | 0 < s ∧ ∃ i, lam Ab i = s}
  obtain ⟨i₀, hi₀⟩ := exists_pos_lam Ab h
  have hne : S.Nonempty := ⟨lam Ab i₀, hi₀, i₀, rfl⟩
  have hfin : S.Finite := (Set.finite_range (lam Ab)).subset fun s hs ↦ hs.2
  have hbdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.le⟩
  refine ⟨(hne.csInf_mem hfin).1, fun i hi ↦ csInf_le hbdd ⟨hi, i, rfl⟩⟩

end StrongFactor

open StrongFactor

-- ---- \ref{proposition:sc-strong-factors-bias} ----
-- > \begin{proposition}
-- >   \label{proposition:sc-strong-factors-bias}
-- >   In the setting of Section~\ref{sec:sc-setting},
-- >   suppose $\bar A\ne0$, with $\kappa_{\mathrm{sf}},\rho$ as in
-- >   \eqref{eq:strong-factor-parameters}, and
-- >   $\{n_e/(n+n_e)\}(\rho/\kappa_{\mathrm{sf}})^2<1$.
-- >   The oracle estimator's bias satisfies
-- > \begin{equation*}
-- > \begin{aligned}
-- > \abs{\E \tilde\tau - \tau}
-- > &\le \frac{\rho}{\kappa_{\mathrm{sf}}}
-- > \sqrt{\frac{1}{1-\frac{n_e}{n}\left\{(\rho/\kappa_{\mathrm{sf}})^2-1\right\}}}
-- > \,n^{-1/2}\norm{A\tilde\theta-b}.
-- > \end{aligned}
-- > \end{equation*}
-- > Here $\kappa_{\mathrm{sf}}$ measures factor strength and $\rho$ the relative scale
-- > of the post-treatment signal.
-- > The proof is in Appendix~\ref{sec:sc-strong-factors-proof}.
-- > \end{proposition}
theorem strongFactorBias : StrongFactorBiasPremise := by
  intro n p ne D Ab θt hfull _ hAb hc
  obtain ⟨hA, hb, hae, hbe⟩ := hfull
  -- the vector `v = (θ̃, -p_e⁻¹ 1)` and `y = Ā v`
  set v : Fin (p + D.pe) → ℝ := Fin.append (⇑θt) (fun _ ↦ -(D.pe : ℝ)⁻¹) with hv
  set y : Fin (n + ne) → ℝ := Ab *ᵥ v with hy
  have hrow : ∀ i, y i = ∑ j : Fin p, Ab i (Fin.castAdd D.pe j) * θt j -
      (D.pe : ℝ)⁻¹ * ∑ t : Fin D.pe, Ab i (Fin.natAdd p t) := by
    intro i
    simp only [hy, mulVec, dotProduct, Fin.sum_univ_add, hv, Fin.append_left, Fin.append_right]
    simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  have hpre : ∀ i : Fin n, y (Fin.castAdd ne i) = (D.A θt - D.b) i := by
    intro i
    rw [hrow, PiLp.sub_apply, hA, hb]
  have hbias : D.be - ⟪D.ae, θt⟫ = -(ne : ℝ)⁻¹ * ∑ s : Fin ne, y (Fin.natAdd n s) := by
    have e1 : ⟪D.ae, θt⟫ = (ne : ℝ)⁻¹ * ∑ s : Fin ne, ∑ j : Fin p,
        Ab (Fin.natAdd n s) (Fin.castAdd D.pe j) * θt j := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hae,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e1, hbe, mul_inv]
    ring
  -- the quadratic forms
  set Qpre := ∑ i : Fin n, y (Fin.castAdd ne i) ^ 2 with hQpre
  set Qpost := ∑ s : Fin ne, y (Fin.natAdd n s) ^ 2 with hQpost
  have hnorm : ‖D.A θt - D.b‖ ^ 2 = Qpre := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, hpre]
  have hQ : y ⬝ᵥ y = Qpre + Qpost := by
    simp only [dotProduct, Fin.sum_univ_add, hQpre, hQpost, sq]
  -- the projection onto the row space
  set w := proj Ab v with hw
  have hyw : Ab *ᵥ w = y := mulVec_proj Ab v
  set Fpost := ∑ s : Fin ne, ∑ j, Ab (Fin.natAdd n s) j ^ 2 with hFpost
  have hFpost0 : 0 ≤ Fpost := by positivity
  have hpost_le : Qpost ≤ Fpost * (w ⬝ᵥ w) := by
    have hww : w ⬝ᵥ w = ∑ j, w j ^ 2 := by simp [dotProduct, sq]
    rw [hww, hFpost, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← hyw]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Ab (Fin.natAdd n s) j) w
  obtain ⟨hs_pos, hs_le⟩ := smin2_pos_le Ab hAb
  have hlow : smin2 Ab * (w ⬝ᵥ w) ≤ y ⬝ᵥ y := by
    rw [← hyw]; exact lower_bound Ab v _ hs_le
  set c := Fpost / smin2 Ab with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hpost_c : Qpost ≤ c * (Qpre + Qpost) := by
    rw [hcdef, div_mul_eq_mul_div, le_div_iff₀ hs_pos, ← hQ]
    calc Qpost * smin2 Ab ≤ Fpost * (w ⬝ᵥ w) * smin2 Ab :=
          mul_le_mul_of_nonneg_right hpost_le hs_pos.le
      _ = Fpost * (smin2 Ab * (w ⬝ᵥ w)) := by ring
      _ ≤ Fpost * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_left hlow hFpost0
  -- Jensen
  have hjensen : (D.be - ⟪D.ae, θt⟫) ^ 2 ≤ (ne : ℝ)⁻¹ * Qpost := by
    rw [hbias]
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s : Fin ne ↦ y (Fin.natAdd n s))
    simp only [Finset.card_univ, Fintype.card_fin] at hsq
    rcases Nat.eq_zero_or_pos ne with h0 | hpos
    · subst h0; simp
    · have hne' : (0 : ℝ) < ne := by exact_mod_cast hpos
      calc (-(ne : ℝ)⁻¹ * ∑ s : Fin ne, y (Fin.natAdd n s)) ^ 2
          = ((ne : ℝ)⁻¹) ^ 2 * (∑ s : Fin ne, y (Fin.natAdd n s)) ^ 2 := by ring
        _ ≤ ((ne : ℝ)⁻¹) ^ 2 * (ne * Qpost) := by gcongr
        _ = (ne : ℝ)⁻¹ * Qpost := by field_simp
  -- right-hand side is nonnegative
  set R := relPostSizeSq Ab / factorStrengthSq Ab with hRdef
  have hRHS0 : 0 ≤ Real.sqrt R * Real.sqrt (1 / (1 - (ne / n : ℝ) * (R - 1))) *
      (Real.sqrt n)⁻¹ * ‖D.A θt - D.b‖ := by positivity
  rcases Nat.eq_zero_or_pos ne with hne0 | hnepos
  · -- no post-treatment periods: the bias is `0`
    have : D.be - ⟪D.ae, θt⟫ = 0 := by subst hne0; rw [hbias]; simp
    rw [this, abs_zero]; exact hRHS0
  have hne' : (0 : ℝ) < ne := by exact_mod_cast hnepos
  -- identify `R = ((n + n_e)/n_e) c`
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, Ab i j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hAb (Matrix.ext hcon)
  have hk : (0 : ℝ) < ((p + D.pe : ℕ) : ℝ) := by
    have := j₀.pos; exact_mod_cast this
  have hm : (0 : ℝ) < (n : ℝ) + ne := by positivity
  have hF : 0 < ∑ i, ∑ j, Ab i j ^ 2 := by
    have h1 : Ab i₀ j₀ ^ 2 ≤ ∑ j, Ab i₀ j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ Ab i₀ j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
    have h2 : ∑ j, Ab i₀ j ^ 2 ≤ ∑ i, ∑ j, Ab i j ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, Ab i j ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ _)
    have h0 : 0 < Ab i₀ j₀ ^ 2 := by positivity
    linarith
  have hR : R = ((n + ne) / ne : ℝ) * c := by
    rw [hRdef, hcdef, relPostSizeSq, factorStrengthSq, hFpost]
    field_simp
  have hc1 : c < 1 := by
    have : (ne / (n + ne) : ℝ) * R = c := by rw [hR]; field_simp
    linarith
  have h1c : 0 < 1 - c := by linarith
  have hQle : Qpre + Qpost ≤ Qpre / (1 - c) := by
    rw [le_div_iff₀ h1c]; nlinarith
  have hbias2 : (D.be - ⟪D.ae, θt⟫) ^ 2 ≤ (ne : ℝ)⁻¹ * c * (Qpre / (1 - c)) := by
    calc _ ≤ (ne : ℝ)⁻¹ * Qpost := hjensen
      _ ≤ (ne : ℝ)⁻¹ * (c * (Qpre + Qpost)) := by gcongr
      _ = (ne : ℝ)⁻¹ * c * (Qpre + Qpost) := by ring
      _ ≤ (ne : ℝ)⁻¹ * c * (Qpre / (1 - c)) := by gcongr
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · -- no pre-treatment periods: `Qpre = 0` forces the bias to vanish
    have hQ0 : Qpre = 0 := by rw [hQpre]; subst hn0; simp
    have : (D.be - ⟪D.ae, θt⟫) ^ 2 ≤ 0 := by simpa [hQ0] using hbias2
    have : D.be - ⟪D.ae, θt⟫ = 0 := by nlinarith [sq_nonneg (D.be - ⟪D.ae, θt⟫)]
    rw [this, abs_zero]; exact hRHS0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hD : 1 - (ne / n : ℝ) * (R - 1) = (n + ne) * (1 - c) / n := by
    rw [hR]; field_simp; ring
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  apply abs_le_of_sq_le_sq _ hRHS0
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hR0, Real.sq_sqrt (by rw [hD]; positivity),
    inv_pow, Real.sq_sqrt hn'.le, hnorm, hD]
  calc _ ≤ (ne : ℝ)⁻¹ * c * (Qpre / (1 - c)) := hbias2
    _ = _ := by rw [hR]; field_simp

end Decoupling

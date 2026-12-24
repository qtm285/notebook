import MixSobCoverC

/-!
# Part 3 of `\ref{lem:mixed-sobolev-properties}`: the `L_∞` covering numbers

`cover_exists` proves the paper's dyadic covering argument. It cites the published dual Sudakov
minoration (`DualSudakov`, Ledoux–Talagrand eq. (3.15)) as a premise. Fix `u ∈ (0,1)` and `J` with
`2^{-sJ} ≤ u`. Then:

* each block `D_𝐣` with `|𝐣|_1 = r ≤ J` gets a coefficient-grid net at scale
  `ε_𝐣 = c₁ 2^{-sJ}(J+1)^{-D}`;
* each block with `r > J` gets a Sudakov net at scale `ε_𝐣 = c₁ 2^{-sJ} θ^{r-J} 2^{D-1}/(r+1)^{D-1}`,
  with `θ² = √2·2^{-s} < 1`;
* the blocks outside a finite set `Φ` are dropped. Their total sup norm, bounded through the
  product majorant `∏_ℓ a(j_ℓ)`, is below `u/2`.

The product net has `log|T| ≤ ∑_{𝐣 ∈ Φ} log|T_𝐣| ≲ 2^J (J+1)^{3D-2} ≲ u^{-1/s}(1 + log(1/u))^{3D-2}`.

Differences from the printed proof, none of which changes the statement:
* for `r ≤ J`, a coefficient grid replaces the Euclidean volume comparison. The extra `log N_𝐣`
  inside the logarithm is `≲ J`;
* `E‖G_𝐣‖_∞ ≲ √(N_𝐣(1+r))` is proved by a grid-plus-Lipschitz discretization instead of
  Bernstein's inequality;
* `ε_𝐣` for `r ≤ J` is taken uniform (`(J+1)^{-D}`) instead of `(J-r+1)^{-2}(J+1)^{-(D-1)}`;
* the dropped tail is controlled by summability, not by `ρ_𝐣 √N_𝐣 ≤ ε_𝐣`.
-/

open MeasureTheory Filter Topology Set Real Classical
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)]

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> Moreover, its unit ball $B_{s,D}$ satisfies, for all $u \in (0, 1)$,
--> \log N\bigl(u, B_{s,D}, L_\infty([0,1]^D)\bigr)
-->   \lesssim_{D,s} u^{-1/s}\bigl(1 + \log(1/u)\bigr)^{3D - 2}.
/-- `N(u, B_{s,D}, L_∞([0,1]^D))`: the least size of a finite set `T` of functions such that every
`g` with `‖g‖ ≤ 1` is within `u` of some `t ∈ T` uniformly on `[0,1]^D`. -/
def coverNum (D : ℕ) (u : ℝ) : ℕ :=
  sInf {n | ∃ T : Finset ((Fin D → ℝ) → ℝ), T.card = n ∧
    ∀ g : Hmix s D, ‖g‖ ≤ 1 → ∃ t ∈ T, ∀ x ∈ cube D, |evalH s g x - t x| ≤ u}

theorem q_lt_one : Real.sqrt 2 * (2 : ℝ) ^ (-s) < 1 := by
  have h1 : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
  rw [h1, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hs.out])

set_option maxHeartbeats 4000000 in
/-- Part 3, covering numbers (existence form): under the cited dual Sudakov premise there is `C`
such that for every `u ∈ (0,1)` some `u`-net `T` of the unit ball in `L_∞([0,1]^D)` has
`log|T| ≤ C u^{-1/s}(1 + log(1/u))^{3D-2}`. -/
theorem cover_exists (hDS : DualSudakov) {D : ℕ} (hD : 1 ≤ D) : ∃ C : ℝ, 0 < C ∧
    ∀ u : ℝ, 0 < u → u < 1 → ∃ T : Finset ((Fin D → ℝ) → ℝ),
      Real.log T.card ≤ C * u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ (3 * D - 2) ∧
      ∀ g : Hmix s D, ‖g‖ ≤ 1 → ∃ t ∈ T, ∀ x ∈ cube D, |evalH s g x - t x| ≤ u := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have hs0 : 0 < s := by linarith [hs.out]
  obtain ⟨Cs, hCs, hsud⟩ := sudakov_net hDS (D := D' + 1)
  set β : ℝ := (2 : ℝ) ^ (-s) with hβ
  set γ : ℝ := (2 : ℝ) ^ s with hγ
  have hβ0 : 0 < β := by positivity
  have hγ0 : 0 < γ := by positivity
  have hβ1 : β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  set q : ℝ := Real.sqrt 2 * β with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := q_lt_one s
  set θ : ℝ := Real.sqrt q with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.mpr hq0
  have hθ1 : θ < 1 := by
    rw [hθ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hq0.le hq1
  have hθ2 : θ ^ 2 = Real.sqrt 2 * β := Real.sq_sqrt hq0.le
  have h1θ : 0 < 1 - θ := by linarith
  set c₁ : ℝ := 1 / (2 * (1 + 2 ^ D' / (1 - θ))) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set Λ : ℝ := Real.log (4 * γ ^ (D' + 1) * 2 ^ (D' + 1 + 1) / c₁ + 3) +
    Real.log (2 ^ (D' + 1 + 1) * γ) with hΛ
  have hγ1 : 1 ≤ γ := Real.one_le_rpow (by norm_num) hs0.le
  have hΛ0 : 0 ≤ Λ := by
    have h1 : 0 ≤ Real.log (4 * γ ^ (D' + 1) * 2 ^ (D' + 1 + 1) / c₁ + 3) :=
      Real.log_nonneg (by have : 0 ≤ 4 * γ ^ (D' + 1) * 2 ^ (D' + 1 + 1) / c₁ := by positivity
                          linarith)
    have h2 : 0 ≤ Real.log (2 ^ (D' + 1 + 1) * γ) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ 2 ^ (D' + 1 + 1) := one_le_pow₀ (by norm_num)
                          nlinarith)
    linarith
  set a := 3 * D' + 1 with ha
  set K2 : ℝ := Cs * γ ^ (2 * (D' + 1)) * 2 ^ (D' + 2) * (c₁ ^ 2 * ((2 : ℝ) ^ D') ^ 2)⁻¹ with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have hSp : Summable fun m : ℕ => ((m : ℝ) + 1) ^ a * q ^ m := summable_poly_geom a hq0.le hq1
  set Sp : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ a * q ^ m with hSpdef
  have hSp0 : 0 ≤ Sp := tsum_nonneg fun m => by positivity
  set cJ : ℝ := 1 / (s * Real.log 2) + 3 with hcJ
  have hcJ0 : 0 ≤ cJ := by have := Real.log_pos one_lt_two; positivity
  set Cf : ℝ := 2 ^ (D' + 1 + 2) * Λ + K2 * Sp with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨Cf * 4 * cJ ^ a + 1, by positivity, fun u hu0 hu1 => ?_⟩
  obtain ⟨J, hJ1, hβJ, h2J, hJu⟩ := choose_J s hu0 hu1
  set τ : ℝ := β ^ J with hτ
  have hτ0 : 0 < τ := by positivity
  set e1 : ℝ := c₁ * τ / ((J : ℝ) + 1) ^ (D' + 1) with he1
  set e2 : ℕ → ℝ := fun r => c₁ * τ * θ ^ (r - J) * 2 ^ D' / ((r : ℝ) + 1) ^ D' with he2
  have he10 : 0 < e1 := by positivity
  have he20 : ∀ r, 0 < e2 r := fun r => by simp only [he2]; positivity
  set h : ℕ → ℝ := fun r => if r ≤ J then e1 else e2 r with hh
  have hh0 : ∀ r, 0 < h r := fun r => by simp only [hh]; split_ifs <;> [exact he10; exact he20 r]
  -- the tail
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Finset (Fin (D' + 1) → ℕ),
      ∑' j : {j // j ∉ Φ}, tailMaj s (j : Fin (D' + 1) → ℕ) < u / 2 :=
    ((tendsto_tsum_compl_atTop_zero (tailMaj s (D := D' + 1))).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < u / 2))).exists
  -- the per-level log bound
  set ρr : ℕ → ℝ := fun r => γ ^ (D' + 1) * β ^ r with hρr
  set Lb : ℕ → ℝ := fun r =>
    if r ≤ J then 2 ^ (r + (D' + 1) + 1) * (Λ * ((J : ℝ) + 1))
    else Cs * ρr r ^ 2 * (((2 : ℝ) ^ (r + (D' + 1))) + 1) * ((r : ℝ) + 1) / e2 r ^ 2 with hLb
  have hLb0 : ∀ r, 0 ≤ Lb r := fun r => by
    simp only [hLb]; split_ifs
    · positivity
    · have := he20 r; positivity
  -- block nets
  have hnet : ∀ j : Fin (D' + 1) → ℕ, ∃ T : Finset ((Fin (D' + 1) → ℝ) → ℝ),
      Real.log T.card ≤ Lb (jsum j) ∧
      ∀ g : Hmix s (D' + 1), ‖g‖ ≤ 1 →
        ∃ t ∈ T, ∀ x ∈ cube (D' + 1), |blockFun s g j x - t x| ≤ h (jsum j) := by
    intro j
    have hρ := rhoJ_eq s j
    have hN := card_Dset_le j
    by_cases hj : jsum j ≤ J
    · obtain ⟨T, hTc, hTcov⟩ := grid_net (Dset j) (rhoJ_pos s j).le he10
      refine ⟨T, ?_, fun g hg => ?_⟩
      · simp only [hLb, ite_eq_left hj]
        have hX : 0 < 4 * rhoJ s j * ((Dset j).card + 1) / e1 + 3 := by
          have := rhoJ_pos s j; positivity
        have hlog : Real.log T.card ≤ 2 * ((Dset j).card : ℝ) *
            Real.log (4 * rhoJ s j * ((Dset j).card + 1) / e1 + 3) := by
          rcases Nat.eq_zero_or_pos T.card with h0 | h0
          · rw [h0, Nat.cast_zero, Real.log_zero]
            exact mul_nonneg (by positivity) (Real.log_nonneg (by
              have : 0 ≤ 4 * rhoJ s j * ((Dset j).card + 1) / e1 := by
                have := rhoJ_pos s j; positivity
              linarith))
          · refine (Real.log_le_log (by exact_mod_cast h0) hTc).trans (le_of_eq ?_)
            rw [Real.log_pow]; push_cast; ring
        refine hlog.trans ?_
        have hρle : rhoJ s j ≤ γ ^ (D' + 1) := by
          rw [hρ]
          calc γ ^ (D' + 1) * β ^ jsum j ≤ γ ^ (D' + 1) * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ hβ0.le hβ1) (by positivity)
            _ = γ ^ (D' + 1) := mul_one _
        have := grid_level_bound s (D := D' + 1) (J := J) (r := jsum j) (N := (Dset j).card)
          hc₁0 hj hN (rhoJ_pos s j).le hρle hs0.le
        simpa only [he1, hτ, hβ, hγ, hΛ, mul_assoc] using this
      · obtain ⟨t, ht, htc⟩ := hTcov (bcoef s g) fun k hk => norm_bcoef_le_rhoJ s g hg hk
        refine ⟨t, ht, fun x _ => ?_⟩
        simp only [hh, ite_eq_left hj]
        rw [blockFun_eq_trig]; exact htc x
    · push Not at hj
      obtain ⟨T, hTlog, hTcov⟩ := hsud j (rhoJ s j) (e2 (jsum j)) (rhoJ_pos s j) (he20 _)
      refine ⟨T, ?_, fun g hg => ?_⟩
      · simp only [hLb, ite_eq_right (not_le.mpr hj)]
        have he := he20 (jsum j)
        rw [le_div_iff₀ (pow_pos he 2), mul_comm]
        refine hTlog.trans ?_
        rw [hρ]
        have : ((Dset j).card : ℝ) + 1 ≤ (2 : ℝ) ^ (jsum j + (D' + 1)) + 1 := by linarith
        simp only [hρr]
        gcongr
      · obtain ⟨t, ht, htc⟩ := hTcov (bcoef s g) (sum_sq_bcoef_le s g hg j)
        refine ⟨t, ht, fun x hx => ?_⟩
        simp only [hh, ite_eq_right (not_le.mpr hj)]
        rw [blockFun_eq_trig]; exact htc x hx
  choose T hTlog hTcov using hnet
  have hTne : ∀ j, 0 < (T j).card := fun j => by
    obtain ⟨t, ht, -⟩ := hTcov j 0 (by simp)
    exact Finset.card_pos.mpr ⟨t, ht⟩
  set R := Φ.sup jsum with hR
  have hRle : ∀ j ∈ Φ, jsum j ≤ R := fun j hj => Finset.le_sup (f := jsum) hj
  refine ⟨(Φ.pi T).image (fun τf x => ∑ j ∈ Φ.attach, τf j.1 j.2 x), ?_, ?_⟩
  · -- the size bound
    have hcard : Real.log ((Φ.pi T).image (fun τf x => ∑ j ∈ Φ.attach, τf j.1 j.2 x)).card ≤
        ∑ j ∈ Φ, Real.log (T j).card := by
      rw [← Real.log_prod (fun j _ => by exact_mod_cast (hTne j).ne')]
      rcases Nat.eq_zero_or_pos ((Φ.pi T).image (fun τf x => ∑ j ∈ Φ.attach, τf j.1 j.2 x)).card
        with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by
          have : ∀ j ∈ Φ, (1 : ℝ) ≤ (T j).card := fun j _ => by exact_mod_cast hTne j
          exact Finset.one_le_prod₀ this)
      · refine Real.log_le_log (by exact_mod_cast h0) ?_
        have := Finset.card_image_le (s := Φ.pi T) (f := fun τf x => ∑ j ∈ Φ.attach, τf j.1 j.2 x)
        rw [Finset.card_pi] at this
        exact_mod_cast this
    refine hcard.trans ?_
    have hlev := sum_le_levels Φ (fun j => Real.log (T j).card) Lb hLb0 (fun j _ => hTlog j) hRle
    refine hlev.trans ?_
    -- split the level sum at `J`
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (R + 1)) (· ≤ J)]
    have hlow : ∑ r ∈ (Finset.range (R + 1)).filter (· ≤ J), ((r : ℝ) + 1) ^ D' * Lb r ≤
        2 ^ (D' + 1 + 2) * Λ * (2 ^ J * ((J : ℝ) + 1) ^ a) := by
      have hsub : (Finset.range (R + 1)).filter (· ≤ J) ⊆ Finset.range (J + 1) := by
        intro r hr; rw [Finset.mem_filter] at hr; exact Finset.mem_range.mpr (by omega)
      calc ∑ r ∈ (Finset.range (R + 1)).filter (· ≤ J), ((r : ℝ) + 1) ^ D' * Lb r
          ≤ ∑ r ∈ (Finset.range (R + 1)).filter (· ≤ J),
              ((J : ℝ) + 1) ^ D' * (2 ^ (D' + 1 + 1) * (Λ * ((J : ℝ) + 1)) * 2 ^ r) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [Finset.mem_filter] at hr
            simp only [hLb, ite_eq_left hr.2]
            have hrJ : ((r : ℝ) + 1) ^ D' ≤ ((J : ℝ) + 1) ^ D' :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hr.2 1) D'
            have e : (2 : ℝ) ^ (r + (D' + 1) + 1) = 2 ^ (D' + 1 + 1) * 2 ^ r := by
              rw [← pow_add]; ring_nf
            rw [e]
            have : 0 ≤ 2 ^ (D' + 1 + 1) * (Λ * ((J : ℝ) + 1)) * (2 : ℝ) ^ r := by positivity
            calc ((r : ℝ) + 1) ^ D' * (2 ^ (D' + 1 + 1) * 2 ^ r * (Λ * ((J : ℝ) + 1)))
                = ((r : ℝ) + 1) ^ D' * (2 ^ (D' + 1 + 1) * (Λ * ((J : ℝ) + 1)) * 2 ^ r) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hrJ this
        _ ≤ ∑ r ∈ Finset.range (J + 1),
              ((J : ℝ) + 1) ^ D' * (2 ^ (D' + 1 + 1) * (Λ * ((J : ℝ) + 1)) * 2 ^ r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity
        _ = ((J : ℝ) + 1) ^ (D' + 1) * 2 ^ (D' + 1 + 1) * Λ * ∑ r ∈ Finset.range (J + 1), (2 : ℝ) ^ r := by
            rw [Finset.mul_sum]; congr 1; ext r; ring
        _ ≤ ((J : ℝ) + 1) ^ (D' + 1) * 2 ^ (D' + 1 + 1) * Λ * 2 ^ (J + 1) := by
            gcongr
            have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (J + 1)
            rw [this]; norm_num
        _ ≤ 2 ^ (D' + 1 + 2) * Λ * (2 ^ J * ((J : ℝ) + 1) ^ a) := by
            have hJa : ((J : ℝ) + 1) ^ (D' + 1) ≤ ((J : ℝ) + 1) ^ a :=
              pow_le_pow_right₀ (by linarith) (by omega)
            have e : (2 : ℝ) ^ (D' + 1 + 1) * 2 ^ (J + 1) = 2 ^ (D' + 1 + 2) * 2 ^ J := by
              rw [← pow_add, ← pow_add]; ring_nf
            calc ((J : ℝ) + 1) ^ (D' + 1) * 2 ^ (D' + 1 + 1) * Λ * 2 ^ (J + 1)
                = ((J : ℝ) + 1) ^ (D' + 1) * (2 ^ (D' + 1 + 2) * 2 ^ J) * Λ := by rw [← e]; ring
              _ ≤ ((J : ℝ) + 1) ^ a * (2 ^ (D' + 1 + 2) * 2 ^ J) * Λ := by gcongr
              _ = _ := by ring
    have hhigh : ∑ r ∈ (Finset.range (R + 1)).filter (fun r => ¬ r ≤ J),
        ((r : ℝ) + 1) ^ D' * Lb r ≤ K2 * 2 ^ J * ((J : ℝ) + 1) ^ a * Sp := by
      rw [Finset.sum_filter]
      have hterm : ∀ r ∈ Finset.range (R + 1), (if ¬ r ≤ J then ((r : ℝ) + 1) ^ D' * Lb r else 0) ≤
          (if J < r then K2 * 2 ^ J * ((J : ℝ) + 1) ^ a *
            ((((r - J : ℕ) : ℝ) + 1) ^ a * q ^ (r - J)) else 0) := by
        intro r _
        by_cases hr : J < r
        · rw [ite_eq_left (not_le.mpr hr), ite_eq_left hr]
          simp only [hLb, ite_eq_right (not_le.mpr hr)]
          obtain ⟨m, rfl⟩ : ∃ m, r = J + m := ⟨r - J, by omega⟩
          have hm : J + m - J = m := by omega
          simp only [he2, hρr, hm]
          have hNr : (((2 : ℝ) ^ (J + m + (D' + 1))) : ℝ) ≤ 2 ^ (J + m + (D' + 1)) := le_rfl
          have := sudakov_level_bound (D' := D') (J := J) (m := m)
            (N := 2 ^ (J + m + (D' + 1))) (Cs := Cs) (c₁ := c₁) hβ0 hγ0 hθ0 hθ2 hc₁0 hCs.le
            (by push_cast; exact le_rfl)
          rw [Nat.cast_pow, Nat.cast_ofNat] at this
          refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
          · rfl
          · rw [hK2, ha, hq]
        · rw [ite_eq_right (fun h' => hr (not_le.mp h')), ite_eq_right hr]
      refine (Finset.sum_le_sum hterm).trans ?_
      have := sum_shift_le_tsum (fun m => K2 * 2 ^ J * ((J : ℝ) + 1) ^ a *
        (((m : ℝ) + 1) ^ a * q ^ m)) (fun m => by positivity) (hSp.mul_left _) J R
      refine this.trans (le_of_eq ?_)
      rw [tsum_mul_left]
    have hJa : ((J : ℝ) + 1) ^ a ≤ cJ ^ a * (1 + Real.log (1 / u)) ^ a := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hJu a
    have hexp : 3 * (D' + 1) - 2 = a := by omega
    rw [hexp]
    have hupos : 0 < u ^ (-(1 / s)) := Real.rpow_pos_of_pos hu0 _
    have hL0 : 0 ≤ 1 + Real.log (1 / u) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 / u by rw [le_div_iff₀ hu0]; linarith); linarith
    calc ∑ r ∈ (Finset.range (R + 1)).filter (· ≤ J), ((r : ℝ) + 1) ^ D' * Lb r +
          ∑ r ∈ (Finset.range (R + 1)).filter (fun r => ¬ r ≤ J), ((r : ℝ) + 1) ^ D' * Lb r
        ≤ 2 ^ (D' + 1 + 2) * Λ * (2 ^ J * ((J : ℝ) + 1) ^ a) +
            K2 * 2 ^ J * ((J : ℝ) + 1) ^ a * Sp := add_le_add hlow hhigh
      _ = Cf * (2 ^ J * ((J : ℝ) + 1) ^ a) := by rw [hCf]; ring
      _ ≤ Cf * (4 * u ^ (-(1 / s)) * (cJ ^ a * (1 + Real.log (1 / u)) ^ a)) := by gcongr
      _ = Cf * 4 * cJ ^ a * u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ a := by ring
      _ ≤ (Cf * 4 * cJ ^ a + 1) * u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ a := by
          have : 0 ≤ u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ a := by positivity
          calc Cf * 4 * cJ ^ a * u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ a
              = (Cf * 4 * cJ ^ a) * (u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ a) := by ring
            _ ≤ (Cf * 4 * cJ ^ a + 1) * (u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ a) :=
                mul_le_mul_of_nonneg_right (by linarith) this
            _ = _ := by ring
  · -- the covering property
    intro g hg
    have hex : ∀ j, ∃ t ∈ T j, ∀ x ∈ cube (D' + 1), |blockFun s g j x - t x| ≤ h (jsum j) :=
      fun j => hTcov j g hg
    choose t htT ht using hex
    refine ⟨fun x => ∑ j ∈ Φ.attach, t j.1 x, Finset.mem_image.mpr ⟨fun j _ => t j,
      Finset.mem_pi.mpr fun j _ => htT j, rfl⟩, fun x hx => ?_⟩
    have hsum := hasSum_blockFun s g x
    have hsplit := hsum.summable.sum_add_tsum_compl (s := Φ)
    rw [hsum.tsum_eq] at hsplit
    have hatt : ∑ j ∈ Φ.attach, t j.1 x = ∑ j ∈ Φ, t j x :=
      Finset.sum_attach Φ (fun j => t j x)
    simp only []
    rw [hatt, ← hsplit]
    -- the block part
    have hblock : |∑ j ∈ Φ, blockFun s g j x - ∑ j ∈ Φ, t j x| ≤ u / 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => ht j x hx).trans ?_
      have hlev := sum_le_levels Φ (fun j => h (jsum j)) h (fun r => (hh0 r).le)
        (fun j _ => le_rfl) hRle
      refine hlev.trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (R + 1)) (· ≤ J)]
      have hlow : ∑ r ∈ (Finset.range (R + 1)).filter (· ≤ J), ((r : ℝ) + 1) ^ D' * h r ≤ c₁ * τ := by
        have hsub : (Finset.range (R + 1)).filter (· ≤ J) ⊆ Finset.range (J + 1) := by
          intro r hr; rw [Finset.mem_filter] at hr; exact Finset.mem_range.mpr (by omega)
        calc ∑ r ∈ (Finset.range (R + 1)).filter (· ≤ J), ((r : ℝ) + 1) ^ D' * h r
            ≤ ∑ r ∈ (Finset.range (R + 1)).filter (· ≤ J), ((J : ℝ) + 1) ^ D' * e1 := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [Finset.mem_filter] at hr
              simp only [hh, ite_eq_left hr.2]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hr.2 1) D') he10.le
          _ ≤ ∑ r ∈ Finset.range (J + 1), ((J : ℝ) + 1) ^ D' * e1 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity
          _ = c₁ * τ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, he1]
              push_cast
              field_simp
              ring
      have hhigh : ∑ r ∈ (Finset.range (R + 1)).filter (fun r => ¬ r ≤ J),
          ((r : ℝ) + 1) ^ D' * h r ≤ c₁ * τ * 2 ^ D' * (1 / (1 - θ)) := by
        rw [Finset.sum_filter]
        have hterm : ∀ r ∈ Finset.range (R + 1),
            (if ¬ r ≤ J then ((r : ℝ) + 1) ^ D' * h r else 0) ≤
              (if J < r then c₁ * τ * 2 ^ D' * θ ^ (r - J) else 0) := by
          intro r _
          by_cases hr : J < r
          · rw [ite_eq_left (not_le.mpr hr), ite_eq_left hr]
            simp only [hh, ite_eq_right (not_le.mpr hr), he2]
            refine le_of_eq ?_
            field_simp
          · rw [ite_eq_right (fun h' => hr (not_le.mp h')), ite_eq_right hr]
        refine (Finset.sum_le_sum hterm).trans ?_
        have hgeo : Summable fun m : ℕ => θ ^ m := summable_geometric_of_lt_one hθ0.le hθ1
        have := sum_shift_le_tsum (fun m => c₁ * τ * 2 ^ D' * θ ^ m) (fun m => by positivity)
          (hgeo.mul_left _) J R
        refine this.trans (le_of_eq ?_)
        rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0.le hθ1, one_div]
      have hbudget : c₁ * τ + c₁ * τ * 2 ^ D' * (1 / (1 - θ)) = τ / 2 := by
        rw [hc₁]; field_simp
      linarith
    -- the tail
    have htail : |∑' j : ↑((Φ : Set (Fin (D' + 1) → ℕ))ᶜ), blockFun s g j x| ≤ u / 2 := by
      have hmaj : Summable fun j : ↑((Φ : Set (Fin (D' + 1) → ℕ))ᶜ) => tailMaj s (j : Fin (D' + 1) → ℕ) :=
        (summable_tailMaj s (D' + 1)).subtype _
      have hb : ∀ j : ↑((Φ : Set (Fin (D' + 1) → ℕ))ᶜ),
          ‖blockFun s g j x‖ ≤ tailMaj s (j : Fin (D' + 1) → ℕ) := fun j => by
        rw [Real.norm_eq_abs]; exact abs_blockFun_le_tail s g hg j x
      have hns : Summable fun j : ↑((Φ : Set (Fin (D' + 1) → ℕ))ᶜ) => ‖blockFun s g j x‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hmaj
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hb hmaj).trans ?_)
      exact hΦ.le
    calc |∑ j ∈ Φ, blockFun s g j x + ∑' j : ↑((Φ : Set (Fin (D' + 1) → ℕ))ᶜ), blockFun s g j x -
          ∑ j ∈ Φ, t j x|
        = |(∑ j ∈ Φ, blockFun s g j x - ∑ j ∈ Φ, t j x) +
            ∑' j : ↑((Φ : Set (Fin (D' + 1) → ℕ))ᶜ), blockFun s g j x| := by ring_nf
      _ ≤ |∑ j ∈ Φ, blockFun s g j x - ∑ j ∈ Φ, t j x| +
            |∑' j : ↑((Φ : Set (Fin (D' + 1) → ℕ))ᶜ), blockFun s g j x| := abs_add_le _ _
      _ ≤ u / 2 + u / 2 := add_le_add hblock htail
      _ = u := by ring

/-- Part 3, covering numbers: `log N(u, B_{s,D}, L_∞([0,1]^D)) ≤ C u^{-1/s}(1 + log(1/u))^{3D-2}`
for every `u ∈ (0,1)`, under the cited dual Sudakov premise. -/
theorem log_coverNum_le (hDS : DualSudakov) {D : ℕ} (hD : 1 ≤ D) : ∃ C : ℝ, 0 < C ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      Real.log (coverNum s D u) ≤ C * u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ (3 * D - 2) := by
  obtain ⟨C, hC, hcov⟩ := cover_exists s hDS hD
  refine ⟨C, hC, fun u hu0 hu1 => ?_⟩
  obtain ⟨T, hT, hTc⟩ := hcov u hu0 hu1
  have hmem : T.card ∈ {n | ∃ T : Finset ((Fin D → ℝ) → ℝ), T.card = n ∧
      ∀ g : Hmix s D, ‖g‖ ≤ 1 → ∃ t ∈ T, ∀ x ∈ cube D, |evalH s g x - t x| ≤ u} := ⟨T, rfl, hTc⟩
  have hle : coverNum s D u ≤ T.card := Nat.sInf_le hmem
  rcases Nat.eq_zero_or_pos (coverNum s D u) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have : 0 ≤ Real.log T.card := Real.log_natCast_nonneg _
    exact this.trans hT
  · exact (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)).trans hT

end MixSob
end SurvivalDynamics

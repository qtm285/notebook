import VisitZnAE
import MixSobCover

/-!
# E4b2a: the entropy of `\{H_h : ‖h‖ ≤ K\}` on cube samples

The print (L5106) covers each block `M_{\mathcal H}B_{U_{s,t}}` in `L_∞([0,1]^{d_t})` by
`\ref{lem:mixed-sobolev-properties}`(3) and takes the product net across `t`.

* `metricEntropy_le_log_card`: an explicit `ε`-net bounds the metric entropy.
* `abs_evalH_le_global`: `|g(x)| ≤ \sqrt{∑_k w_k^{-1}}‖g‖` for every `x ∈ ℝ^D` (`norm_psi_sq`), so the envelope
  is global.
* `slot_net`: for every `D` there are `C`, `m` with `L_∞([0,1]^D)`-nets `T` of the unit ball at every
  `u ∈ (0,1)` with `\log|T| ≤ Cu^{-1/s}(1 + \log(1/u))^m`. For `D ≥ 1` this is MixSob Part 3b
  `cover_exists` under the cited `DualSudakov`; for `D = 0` the cube is one point and a grid of
  constants suffices.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics

theorem metricEntropy_le_log_card {A : Type*} [PseudoMetricSpace A] {t : Finset A} {ε : ℝ}
    {S : Set A} (h : IsENet t ε S) (ht : t.Nonempty) : metricEntropy ε S ≤ Real.log t.card := by
  have hc := coveringNumber_le_card h
  have h1 : (1 : ℝ) ≤ t.card := by exact_mod_cast ht.card_pos
  unfold metricEntropy
  split
  · exact Real.log_nonneg h1
  · rename_i m hm
    rw [hm] at hc
    have hmt : m ≤ t.card := WithTop.coe_le_coe.mp hc
    unfold metricEntropyOfNat
    split_ifs with hm1
    · exact Real.log_nonneg h1
    · exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmt)

namespace MixSob

variable (s : ℝ) [hs : Fact (1 / 2 < s)]

/-- **The global envelope**: `|g(x)| ≤ \sqrt{∑_k w_k^{-1}}‖g‖` for every `x`. -/
theorem abs_evalH_le_global {D : ℕ} (g : Hmix s D) (x : Fin D → ℝ) :
    |evalH s g x| ≤ Real.sqrt (∑' k : Fin D → ℤ, (mixWeight s k)⁻¹) * ‖g‖ := by
  unfold evalH
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [Submodule.norm_coe, norm_toPerp, ← norm_psi_sq s x,
    Real.sqrt_sq (norm_nonneg _)]

/-- **Nets of the unit ball** in `L_∞([0,1]^D)`, every `D`. -/
theorem slot_net (hDS : DualSudakov) (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ,
    ∀ u : ℝ, 0 < u → u < 1 → ∃ T : Finset ((Fin D → ℝ) → ℝ), T.Nonempty ∧
      Real.log T.card ≤ C * u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ m ∧
      ∀ g : Hmix s D, ‖g‖ ≤ 1 → ∃ t ∈ T, ∀ x ∈ cube D, |evalH s g x - t x| ≤ u := by
  have hs0 : 0 < s := by linarith [hs.out]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · -- one point: a grid of constants `-κ + ju`, `j ≤ N = ⌈2κ/u⌉`
    set κ := Real.sqrt (∑' k : Fin 0 → ℤ, (mixWeight s k)⁻¹)
    have hκ : 0 ≤ κ := Real.sqrt_nonneg _
    refine ⟨s * (2 * κ + 2) ^ (1 / s), by positivity, 0, fun u hu0 hu1 => ?_⟩
    set N := ⌈2 * κ / u⌉₊
    set T : Finset ((Fin 0 → ℝ) → ℝ) := (Finset.range (N + 1)).image fun (j : ℕ) => fun (_ : Fin 0 → ℝ) => -κ + (j : ℝ) * u
    refine ⟨T, ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos N))⟩, ?_, ?_⟩
    · have hcard : (T.card : ℝ) ≤ N + 1 := by
        exact_mod_cast (Finset.card_image_le).trans (by simp)
      have hN : (N : ℝ) ≤ 2 * κ / u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hpos : (0 : ℝ) < T.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _
          (Finset.mem_range.mpr (Nat.succ_pos N))⟩
      have hb : (T.card : ℝ) ≤ (2 * κ + 2) / u := by
        rw [le_div_iff₀ hu0]
        calc (T.card : ℝ) * u ≤ (N + 1) * u := mul_le_mul_of_nonneg_right hcard hu0.le
          _ ≤ (2 * κ / u + 2) * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
          _ = 2 * κ + 2 * u := by field_simp
          _ ≤ 2 * κ + 2 := by linarith
      calc Real.log T.card ≤ Real.log ((2 * κ + 2) / u) := Real.log_le_log hpos hb
        _ ≤ ((2 * κ + 2) / u) ^ (1 / s) / (1 / s) :=
            Real.log_le_rpow_div (by positivity) (by positivity)
        _ = s * (2 * κ + 2) ^ (1 / s) * u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ 0 := by
            rw [Real.div_rpow (by positivity) hu0.le, Real.rpow_neg hu0.le, pow_zero, mul_one]
            field_simp
    · intro g hg
      have hgx : |evalH s g (fun i => i.elim0)| ≤ κ :=
        (abs_evalH_le_global s g _).trans (by
          have := mul_le_mul_of_nonneg_left hg hκ; rw [mul_one] at this; exact this)
      set y := evalH s g (fun i => i.elim0)
      set j := ⌊(y + κ) / u⌋₊
      have hy0 : 0 ≤ (y + κ) / u := div_nonneg (by linarith [neg_abs_le y]) hu0.le
      have hj : (j : ℝ) ≤ (y + κ) / u := Nat.floor_le hy0
      have hj' : (y + κ) / u < j + 1 := Nat.lt_floor_add_one _
      have hjN : j < N + 1 := by
        have : (y + κ) / u ≤ 2 * κ / u :=
          div_le_div_of_nonneg_right (by linarith [le_abs_self y]) hu0.le
        have : (j : ℝ) ≤ N := hj.trans (this.trans (Nat.le_ceil _))
        exact Nat.lt_succ_of_le (by exact_mod_cast this)
      refine ⟨fun _ => -κ + j * u, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjN),
        fun x _ => ?_⟩
      have hx : x = fun i => i.elim0 := funext fun i => i.elim0
      rw [hx, abs_le]
      rw [le_div_iff₀ hu0] at hj
      rw [div_lt_iff₀ hu0] at hj'
      constructor <;> nlinarith
  · obtain ⟨C, hC, hcov⟩ := cover_exists s hDS hD
    refine ⟨C, hC, 3 * D - 2, fun u hu0 hu1 => ?_⟩
    obtain ⟨T, hT, hTc⟩ := hcov u hu0 hu1
    obtain ⟨t, ht, -⟩ := hTc 0 (by simp)
    exact ⟨T, ⟨t, ht⟩, hT, hTc⟩

/-- **Absorbing the logarithm**: for `p₀ < q` and any `m`, there is `K` with
`x^{-p₀}(1 + \log(1/x))^m ≤ Kx^{-q}` on `(0,1)`. -/
theorem log_absorb {p₀ q : ℝ} (hq : p₀ < q) (m : ℕ) :
    ∃ K > 0, ∀ x : ℝ, 0 < x → x < 1 → x ^ (-p₀) * (1 + Real.log (1 / x)) ^ m ≤ K * x ^ (-q) := by
  set δ := (q - p₀) / ((m : ℝ) + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  refine ⟨(1 + 1 / δ) ^ m, by positivity, fun x hx hx1 => ?_⟩
  have hx1' : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
  have hinv : (1 / x) ^ δ = x ^ (-δ) := by
    rw [one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  have hlog : 1 + Real.log (1 / x) ≤ (1 + 1 / δ) * x ^ (-δ) := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 1 / x) hδ
    have h2 : 1 ≤ (1 / x) ^ δ := Real.one_le_rpow hx1' hδ.le
    rw [hinv] at h1 h2
    have : x ^ (-δ) / δ = 1 / δ * x ^ (-δ) := by ring
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log (1 / x) := by have := Real.log_nonneg hx1'; linarith
  have hpow : (1 + Real.log (1 / x)) ^ m ≤ (1 + 1 / δ) ^ m * x ^ (-(δ * m)) := by
    calc (1 + Real.log (1 / x)) ^ m ≤ ((1 + 1 / δ) * x ^ (-δ)) ^ m := pow_le_pow_left₀ hlog0 hlog m
      _ = (1 + 1 / δ) ^ m * x ^ (-(δ * m)) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (-δ)), ← Real.rpow_mul hx.le]; ring_nf
  have hexp : x ^ (-p₀) * x ^ (-(δ * m)) ≤ x ^ (-q) := by
    rw [← Real.rpow_add hx]
    refine Real.rpow_le_rpow_of_exponent_ge hx hx1.le ?_
    have : δ * m ≤ q - p₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [(by positivity : (0:ℝ) ≤ m)]
    linarith
  calc x ^ (-p₀) * (1 + Real.log (1 / x)) ^ m ≤ x ^ (-p₀) * ((1 + 1 / δ) ^ m * x ^ (-(δ * m))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (1 + 1 / δ) ^ m * (x ^ (-p₀) * x ^ (-(δ * m))) := by ring
    _ ≤ (1 + 1 / δ) ^ m * x ^ (-q) := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Nets with polynomial size**: for `q > 1/s`, `L_∞([0,1]^D)`-nets of the unit ball with
`\log|T| ≤ Cu^{-q}` at every `u ∈ (0,1)`. -/
theorem slot_net_rpow (hDS : DualSudakov) (D : ℕ) {q : ℝ} (hq : 1 / s < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → u < 1 → ∃ T : Finset ((Fin D → ℝ) → ℝ), T.Nonempty ∧
      Real.log T.card ≤ C * u ^ (-q) ∧
      ∀ g : Hmix s D, ‖g‖ ≤ 1 → ∃ t ∈ T, ∀ x ∈ cube D, |evalH s g x - t x| ≤ u := by
  have hs0 : 0 < s := by linarith [hs.out]
  obtain ⟨C, hC, m, hnet⟩ := slot_net s hDS D
  obtain ⟨K, hK, habs⟩ := log_absorb hq m
  refine ⟨C * K, by positivity, fun u hu0 hu1 => ?_⟩
  obtain ⟨T, hTne, hT, hTc⟩ := hnet u hu0 hu1
  refine ⟨T, hTne, hT.trans ?_, hTc⟩
  calc C * u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ m
      = C * (u ^ (-(1 / s)) * (1 + Real.log (1 / u)) ^ m) := by ring
    _ ≤ C * (K * u ^ (-q)) := mul_le_mul_of_nonneg_left (habs u hu0 hu1) hC.le
    _ = C * K * u ^ (-q) := by ring

end MixSob
namespace VisitHilbert

open MixSob Chevet

variable (s : ℝ) [Fact (1 / 2 < s)] {k : ℕ} {d : Fin (k + 1) → ℕ}

/-- `κ_* = ∑_t \sqrt{∑_k w_k^{-1}}` over the slots. -/
def kapStar (d : Fin (k + 1) → ℕ) : ℝ :=
  ∑ t, Real.sqrt (∑' j : Fin (d t) → ℤ, (mixWeight s j)⁻¹)

theorem abs_iota_le_global (h : GammaV s d) (t : Fin (k + 1)) (x : Fin (d t) → ℝ) :
    |iota s h t x| ≤ kapStar s d * ‖h‖ := by
  refine (abs_evalH_le_global s (h.ofLp t) x).trans ?_
  refine mul_le_mul (Finset.single_le_sum (f := fun t => Real.sqrt (∑' j : Fin (d t) → ℤ,
    (mixWeight s j)⁻¹)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ t))
    (PiLp.norm_apply_le h t) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)

/-- **The global envelope of `H_h`**: `|H_h(z)| ≤ 2(k+1)κ_*‖h‖`. -/
theorem abs_HfZ_le (h : GammaV s d) (z : Obs k d × Fin (k + 1)) :
    |HfZ s h z| ≤ 2 * ((k : ℝ) + 1) * kapStar s d * ‖h‖ := by
  unfold HfZ
  have h1 := abs_iota_le_global s h z.2 (z.1.1 z.2)
  have h2 : |nextVal (iota s h) z.1 z.2| ≤ kapStar s d * ‖h‖ := by
    unfold nextVal; split_ifs
    · exact abs_iota_le_global s h _ _
    · rw [abs_zero]; exact mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (norm_nonneg _)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have := abs_sub (iota s h z.2 (z.1.1 z.2)) (nextVal (iota s h) z.1 z.2)
  nlinarith [abs_nonneg (iota s h z.2 (z.1.1 z.2) - nextVal (iota s h) z.1 z.2)]

/-- The center for a tuple of slot net points. -/
def netC (Kh : ℝ) (τ : ∀ t : Fin (k + 1), (Fin (d t) → ℝ) → ℝ) (z : Obs k d × Fin (k + 1)) : ℝ :=
  ((k : ℝ) + 1) * (Kh * τ z.2 (z.1.1 z.2) -
    (if ht : z.2.val + 1 < k + 1 then Kh * τ ⟨z.2.val + 1, ht⟩ (z.1.1 ⟨z.2.val + 1, ht⟩) else 0))

-- ---- \ref{prop:bellman-visits} proof, covering numbers ----
--> Covering each block $M_{\mathcal{H}} B_{U_{s,t}}$ in $L_\infty([0,1]^{d_t})$ by \cref{lem:mixed-sobolev-properties}(3) and taking the product net across $t = 0, \dots, K-1$ yields, for every probability measure $P'$ and every $u \in (0, 1)$,
/-- **Uniform empirical entropy of `\{H_h : ‖h‖ ≤ K_h\}` on cube samples**: for every
`α > 1/(2s)` there is `A` with `\log N(ε, \{H_{h_j}\}, L_2(P')) ≤ Aε^{-2α}` for every countable family
in the `K_h`-ball, every cube sample and every `P'` on it. -/
theorem hent_V (hDS : DualSudakov) {Kh : ℝ} (hKh : 0 < Kh) {α : ℝ} (hα : 1 / (2 * s) < α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (hs : ℕ → GammaV s d), (∀ j, ‖hs j‖ ≤ Kh) →
      ∀ {n : ℕ} (z : Fin n → Obs k d × Fin (k + 1)), (∀ i, InCube (z i).1) →
      ∀ (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∀ ε > 0,
        metricEntropy ε (wImageN (fun j => HfZ s (hs j)) z p) ≤ A * ε ^ (-(2 * α)) := by
  have hs0 : 0 < s := by linarith [(Fact.out : 1 / 2 < s)]
  have hq : 1 / s < 2 * α := by
    have : 1 / s = 2 * (1 / (2 * s)) := by field_simp
    linarith
  choose C hC hnet using fun t : Fin (k + 1) => slot_net_rpow s hDS (d t) hq
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hκ : 0 ≤ kapStar s d := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  set M := 2 * ((k : ℝ) + 1) * kapStar s d * Kh
  set c := max (2 * ((k : ℝ) + 1) * Kh) (2 * M + 1)
  have hc0 : 0 < c := lt_max_of_lt_left (by positivity)
  set Csum := ∑ t, C t
  have hCs : 0 ≤ Csum := Finset.sum_nonneg fun t _ => (hC t).le
  refine ⟨Csum * c ^ (2 * α), by positivity, fun hs hb n z hz p hp hp1 ε hε => ?_⟩
  set S := wImageN (fun j => HfZ s (hs j)) z p
  have hHb : ∀ j y, |HfZ s (hs j) y| ≤ M := fun j y =>
    (abs_HfZ_le s (hs j) y).trans (mul_le_mul_of_nonneg_left (hb j) (by positivity))
  have hrhs : 0 ≤ Csum * c ^ (2 * α) * ε ^ (-(2 * α)) := by positivity
  by_cases hεM : M ≤ ε
  · -- one center
    have hball := wImageN_subset_ball (fun j => HfZ s (hs j)) (by positivity) hHb z hp hp1
    have hnet0 : IsENet ({0} : Finset (EuclideanSpace ℝ (Fin n))) ε S := fun y hy => by
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact Metric.closedBall_subset_closedBall hεM (hball hy)
    refine (metricEntropy_le_log_card hnet0 (Finset.singleton_nonempty _)).trans ?_
    simpa using hrhs
  · push Not at hεM
    set u := min (ε / (2 * ((k : ℝ) + 1) * Kh)) (1 / 2)
    have hu0 : 0 < u := lt_min (by positivity) (by norm_num)
    have hu1 : u < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have huε : u ≤ ε / (2 * ((k : ℝ) + 1) * Kh) := min_le_left _ _
    have hεc : ε / c ≤ u := le_min
      (div_le_div_of_nonneg_left hε.le (by positivity) (le_max_left _ _))
      (by rw [div_le_iff₀ hc0]; have := le_max_right (2 * ((k : ℝ) + 1) * Kh) (2 * M + 1); linarith)
    choose T hTne hTlog hTc using fun t => hnet t u hu0 hu1
    -- the net
    set ctr : (∀ t : Fin (k + 1), (Fin (d t) → ℝ) → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun τ => WithLp.toLp 2 fun i => Real.sqrt (p i) * netC Kh τ (z i)
    set N := (Fintype.piFinset T).image ctr
    have hNne : N.Nonempty := (Fintype.piFinset_nonempty.mpr fun t => hTne t).image _
    have hnetN : IsENet N ε S := by
      rintro _ ⟨j, rfl⟩
      -- slotwise approximants of `h_j/K_h`
      have hg : ∀ t, ‖Kh⁻¹ • (hs j).ofLp t‖ ≤ 1 := fun t => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKh), inv_mul_le_iff₀ hKh, mul_one]
        exact (PiLp.norm_apply_le _ t).trans (hb j)
      choose τ hτT hτ using fun t => hTc t _ (hg t)
      have happ : ∀ t, ∀ x ∈ cube (d t), |iota s (hs j) t x - Kh * τ t x| ≤ Kh * u := fun t x hx => by
        have h1 := hτ t x hx
        rw [evalH_smul] at h1
        have e : iota s (hs j) t x - Kh * τ t x = Kh * (Kh⁻¹ * evalH s ((hs j).ofLp t) x - τ t x) := by
          simp only [iota]; field_simp
        rw [e, abs_mul, abs_of_pos hKh]
        exact mul_le_mul_of_nonneg_left h1 hKh.le
      refine mem_iUnion₂.mpr ⟨ctr τ, Finset.mem_image_of_mem _
        (Fintype.mem_piFinset.mpr hτT), ?_⟩
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
      simp only [ctr, Real.dist_eq, sq_abs]
      have hdiff : ∀ i, |HfZ s (hs j) (z i) - netC Kh τ (z i)| ≤ ε := fun i => by
        have hzi := hz i
        rcases hzeq : z i with ⟨o, t⟩
        have hzo : InCube o := by rw [hzeq] at hzi; exact hzi
        have h1 := happ t (o.1 t) (hzo t)
        have h2 : |nextVal (iota s (hs j)) o t -
            (if ht : t.val + 1 < k + 1 then Kh * τ ⟨t.val + 1, ht⟩ (o.1 ⟨t.val + 1, ht⟩) else 0)| ≤
            Kh * u := by
          unfold nextVal; split_ifs with ht
          · exact happ _ _ (hzo _)
          · rw [sub_self, abs_zero]; positivity
        simp only [HfZ, netC]
        rw [← mul_sub, abs_mul, abs_of_pos hk1]
        have h3 : |iota s (hs j) t (o.1 t) - nextVal (iota s (hs j)) o t -
            (Kh * τ t (o.1 t) - (if ht : t.val + 1 < k + 1 then
              Kh * τ ⟨t.val + 1, ht⟩ (o.1 ⟨t.val + 1, ht⟩) else 0))| ≤ 2 * (Kh * u) := by
          have := abs_sub (iota s (hs j) t (o.1 t) - Kh * τ t (o.1 t))
            (nextVal (iota s (hs j)) o t -
              (if ht : t.val + 1 < k + 1 then Kh * τ ⟨t.val + 1, ht⟩ (o.1 ⟨t.val + 1, ht⟩) else 0))
          have e : iota s (hs j) t (o.1 t) - nextVal (iota s (hs j)) o t -
              (Kh * τ t (o.1 t) - (if ht : t.val + 1 < k + 1 then
                Kh * τ ⟨t.val + 1, ht⟩ (o.1 ⟨t.val + 1, ht⟩) else 0)) =
              (iota s (hs j) t (o.1 t) - Kh * τ t (o.1 t)) -
              (nextVal (iota s (hs j)) o t - (if ht : t.val + 1 < k + 1 then
                Kh * τ ⟨t.val + 1, ht⟩ (o.1 ⟨t.val + 1, ht⟩) else 0)) := by ring
          rw [e]; linarith
        have h4 : ((k : ℝ) + 1) * (2 * (Kh * u)) ≤ ε := by
          have := mul_le_mul_of_nonneg_left huε (by positivity : (0:ℝ) ≤ 2 * ((k : ℝ) + 1) * Kh)
          rw [mul_div_cancel₀ _ (by positivity)] at this
          linarith
        exact (mul_le_mul_of_nonneg_left h3 hk1.le).trans h4
      calc Real.sqrt (∑ i, (Real.sqrt (p i) * HfZ s (hs j) (z i) -
            Real.sqrt (p i) * netC Kh τ (z i)) ^ 2)
          ≤ Real.sqrt (∑ i, p i * ε ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
            rw [← mul_sub, mul_pow, Real.sq_sqrt (hp i)]
            exact mul_le_mul_of_nonneg_left
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff i) 2) (hp i)
        _ = ε := by rw [← Finset.sum_mul, hp1, one_mul, Real.sqrt_sq hε.le]
    refine (metricEntropy_le_log_card hnetN hNne).trans ?_
    have hcard : (N.card : ℝ) ≤ ∏ t, ((T t).card : ℝ) := by
      have := (Finset.card_image_le : N.card ≤ (Fintype.piFinset T).card)
      rw [Fintype.card_piFinset] at this
      exact_mod_cast this
    have hpos : ∀ t, (0 : ℝ) < (T t).card := fun t => by exact_mod_cast (hTne t).card_pos
    calc Real.log N.card ≤ Real.log (∏ t, ((T t).card : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hNne.card_pos) hcard
      _ = ∑ t, Real.log ((T t).card : ℝ) := Real.log_prod (fun t _ => (hpos t).ne')
      _ ≤ ∑ t, C t * u ^ (-(2 * α)) := Finset.sum_le_sum fun t _ => hTlog t
      _ = Csum * u ^ (-(2 * α)) := by rw [← Finset.sum_mul]
      _ ≤ Csum * (ε / c) ^ (-(2 * α)) := by
          have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
          refine mul_le_mul_of_nonneg_left ?_ hCs
          rw [Real.rpow_neg hu0.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hεc (by positivity))
      _ = Csum * c ^ (2 * α) * ε ^ (-(2 * α)) := by
          rw [Real.div_rpow hε.le hc0.le, Real.rpow_neg hc0.le]; field_simp

end VisitHilbert
end SurvivalDynamics

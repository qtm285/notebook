import CoreRKHS

/-!
# Quadratic lower bound on the Bregman divergence of `χ` (balancing (3), `L_2(m)` clause)

At `9b90e58` the proof of `\ref{thm:bellman-balancing}`(3) reads: "take `δ > 0` with the
`δ`-neighborhood of the range of `γ_{\dotψ}` inside `U_0`. For `b` in that range and `a ∈ \mathcal I`,
`D_χ(a, b) ≥ \frac{c_χ}{2}(a-b)²` if `|a-b| ≤ δ`, and convexity of `D_χ(·, b)` along the segment from
`b` to `a` gives `D_χ(a, b) ≥ \frac{c_χδ}{2}|a-b|` if `|a-b| > δ`."

* `bregman_lower_of_deriv2`: `f'' ≥ m` on `[b-δ, b+δ]` gives `D_f(a,b) ≥ \frac m2(a-b)²` there.
* `chi_real_convex`: the chord inequality for `χ` where it is finite.
* `bregman_chi_quad`: both regimes together. If `|a - b| ≤ D` with `δ ≤ D`, then
  `D_χ(a, b) ≥ \frac{c_χδ}{2D}(a-b)²`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace SurvivalDynamics

/-- **Near regime.** If `f'' ≥ m` on the open `U ⊇ [b-δ, b+δ]`, then
`f(a) - f(b) - f'(b)(a-b) ≥ \frac m2(a-b)²` for `a ∈ [b-δ, b+δ]`. -/
theorem bregman_lower_of_deriv2 {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {b δ m : ℝ}
    (hsub : Icc (b - δ) (b + δ) ⊆ U) (hf : DifferentiableOn ℝ f U)
    (hf' : DifferentiableOn ℝ (deriv f) U) (hm : ∀ x ∈ U, m ≤ deriv (deriv f) x) {a : ℝ}
    (ha : a ∈ Icc (b - δ) (b + δ)) (hb : b ∈ Icc (b - δ) (b + δ)) :
    m / 2 * (a - b) ^ 2 ≤ f a - f b - deriv f b * (a - b) := by
  set D := Icc (b - δ) (b + δ)
  have hD : Convex ℝ D := convex_Icc _ _
  have hint : interior D ⊆ U := interior_subset.trans hsub
  have hdiffAt : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx =>
    (hf x hx).differentiableAt (hU.mem_nhds hx)
  have hdiffAt' : ∀ x ∈ U, DifferentiableAt ℝ (deriv f) x := fun x hx =>
    (hf' x hx).differentiableAt (hU.mem_nhds hx)
  have hderiv : ∀ x ∈ U, deriv (fun x => f x - m / 2 * x ^ 2) x = deriv f x - m * x := by
    intro x hx
    have h2 : HasDerivAt (fun x : ℝ => m / 2 * x ^ 2) (m * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (m / 2)
      convert this using 1; push_cast; ring
    exact ((hdiffAt x hx).hasDerivAt.sub h2).deriv
  have hconv : ConvexOn ℝ D (fun x => f x - m / 2 * x ^ 2) := by
    refine convexOn_of_deriv2_nonneg hD ?_ ?_ ?_ ?_
    · exact (hf.continuousOn.mono hsub).sub
        (by fun_prop : Continuous fun x : ℝ => m / 2 * x ^ 2).continuousOn
    · intro x hx
      exact ((hdiffAt x (hint hx)).sub (by fun_prop)).differentiableWithinAt
    · intro x hx
      have hxU := hint hx
      have hev : deriv (fun x => f x - m / 2 * x ^ 2) =ᶠ[𝓝 x] fun x => deriv f x - m * x :=
        Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => hderiv y hy
      exact (((hdiffAt' x hxU).sub (by fun_prop)).congr_of_eventuallyEq hev).differentiableWithinAt
    · intro x hx
      have hxU := hint hx
      have hev : deriv (fun x => f x - m / 2 * x ^ 2) =ᶠ[𝓝 x] fun x => deriv f x - m * x :=
        Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => hderiv y hy
      rw [show deriv^[2] (fun x => f x - m / 2 * x ^ 2) x =
        deriv (deriv (fun x => f x - m / 2 * x ^ 2)) x from rfl, hev.deriv_eq]
      have h2 : HasDerivAt (fun x : ℝ => m * x) m x := by
        simpa using (hasDerivAt_id x).const_mul m
      have h3 : HasDerivAt (fun x => deriv f x - m * x) (deriv (deriv f) x - m) x :=
        (hdiffAt' x hxU).hasDerivAt.sub h2
      rw [h3.deriv]
      linarith [hm x hxU]
  have hbU : b ∈ U := hsub hb
  have hdb : DifferentiableAt ℝ (fun x => f x - m / 2 * x ^ 2) b := (hdiffAt b hbU).sub (by fun_prop)
  have h := tangent_le_of_convexOn hconv ha hb hdb
  rw [hderiv b hbU] at h
  nlinarith

/-- The chord inequality for `χ` where it is finite: `χ(ta + (1-t)b) ≤ tχ(a) + (1-t)χ(b)`. -/
theorem chi_real_convex (χ : Dispersion) {a b t : ℝ} (ha : χ.χ a ≠ ⊤) (hb : χ.χ b ≠ ⊤)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    χ.real (t * a + (1 - t) * b) ≤ t * χ.real a + (1 - t) * χ.real b := by
  have h := χ.convex a b t ht0 ht1
  have hr : ENNReal.ofReal t * χ.χ a + ENNReal.ofReal (1 - t) * χ.χ b ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb⟩
  have := ENNReal.toReal_mono hr h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)] at this
  exact this

-- ---- \ref{thm:bellman-balancing} (proof of (3), at 9b90e58) ----
--> For $b$ in that range and $a \in \mathcal{I}$, $D_\chi(a, b) \ge \frac{c_\chi}{2}(a - b)^2$ if $|a - b| \le \delta$, and convexity of $D_\chi(\cdot, b)$ along the segment from $b$ to $a$ gives $D_\chi(a, b) \ge \frac{c_\chi\delta}{2}|a - b|$ if $|a - b| > \delta$.
/-- **Both regimes.** If `[b-δ, b+δ] ⊆ U₀`, `χ(a) < ∞` and `|a-b| ≤ D` with `0 < δ ≤ D`, then
`D_χ(a,b) ≥ \frac{c_χδ}{2D}(a-b)²`. -/
theorem bregman_chi_quad {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ) {a b δ D : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D)
    (hU : Icc (b - δ) (b + δ) ⊆ U₀) (ha : χ.χ a ≠ ⊤) (hab : |a - b| ≤ D) :
    cχ * δ / (2 * D) * (a - b) ^ 2 ≤ χ.real a - χ.real b - deriv χ.real b * (a - b) := by
  have hc := hχ.cpos
  have hD : 0 < D := lt_of_lt_of_le hδ hδD
  have hbI : b ∈ Icc (b - δ) (b + δ) := ⟨by linarith, by linarith⟩
  have near : ∀ x ∈ Icc (b - δ) (b + δ),
      cχ / 2 * (x - b) ^ 2 ≤ χ.real x - χ.real b - deriv χ.real b * (x - b) := fun x hx =>
    bregman_lower_of_deriv2 hχ.isOpen hU hχ.diff hχ.diff' hχ.lower hx hbI
  have hcoef : cχ * δ / (2 * D) ≤ cχ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rcases le_or_gt |a - b| δ with hn | hfar
  · have hx : a ∈ Icc (b - δ) (b + δ) := by
      rw [abs_le] at hn; constructor <;> linarith
    have := near a hx
    nlinarith [sq_nonneg (a - b)]
  · -- far regime: the chord through `p = b + t(a - b)`, `t = δ/|a - b|`
    have hd0 : 0 < |a - b| := lt_trans hδ hfar
    set t := δ / |a - b| with ht
    have ht0 : 0 < t := div_pos hδ hd0
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hd0]; exact hfar.le
    set p := t * a + (1 - t) * b with hp
    have hpb : p - b = t * (a - b) := by rw [hp]; ring
    have hpI : p ∈ Icc (b - δ) (b + δ) := by
      have : |p - b| = δ := by
        rw [hpb, abs_mul, abs_of_pos ht0, ht, div_mul_cancel₀ _ hd0.ne']
      rw [abs_eq hδ.le] at this
      rcases this with h | h <;> constructor <;> linarith
    have hbfin : χ.χ b ≠ ⊤ := hχ.finite b (hU hbI)
    have hchord := chi_real_convex χ ha hbfin ht0.le ht1
    have hnp := near p hpI
    -- `D(a,b) ≥ D(p,b)/t`
    have key : t * (χ.real a - χ.real b - deriv χ.real b * (a - b)) ≥
        χ.real p - χ.real b - deriv χ.real b * (p - b) := by
      rw [hpb]; nlinarith
    have hDp : cχ / 2 * δ ^ 2 ≤ χ.real p - χ.real b - deriv χ.real b * (p - b) := by
      have : (p - b) ^ 2 = δ ^ 2 := by
        have hab2 : (a - b) ^ 2 ≠ 0 := by rw [← sq_abs]; exact (pow_pos hd0 2).ne'
        rw [hpb, mul_pow, ht, div_pow, sq_abs, div_mul_cancel₀ _ hab2]
      rw [← this]; exact hnp
    -- `D(a,b) ≥ \frac{c_χ δ}{2}|a-b| ≥ \frac{c_χ δ}{2D}(a-b)²`
    have hlin : cχ * δ / 2 * |a - b| ≤ χ.real a - χ.real b - deriv χ.real b * (a - b) := by
      have h1 : cχ / 2 * δ ^ 2 ≤ t * (χ.real a - χ.real b - deriv χ.real b * (a - b)) := by linarith
      set X := χ.real a - χ.real b - deriv χ.real b * (a - b)
      rw [ht, show δ / |a - b| * X = δ * X / |a - b| by ring, le_div_iff₀ hd0] at h1
      have h2 : δ * (cχ * δ / 2 * |a - b|) ≤ δ * X := by
        calc δ * (cχ * δ / 2 * |a - b|) = cχ / 2 * δ ^ 2 * |a - b| := by ring
          _ ≤ δ * X := h1
      exact le_of_mul_le_mul_left h2 hδ
    have hsq : (a - b) ^ 2 ≤ D * |a - b| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (a - b)]
    calc cχ * δ / (2 * D) * (a - b) ^ 2 ≤ cχ * δ / (2 * D) * (D * |a - b|) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = cχ * δ / 2 * |a - b| := by field_simp
      _ ≤ _ := hlin

/-- If `x ≤ y + Mt` for all small `t > 0`, then `x ≤ y`. -/
theorem le_of_forall_small {x y M t0 : ℝ} (ht0 : 0 < t0)
    (h : ∀ t, 0 < t → t ≤ t0 → x ≤ y + M * t) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  set d := x - y
  have hd : 0 < d := by simp only [d]; linarith
  set t := min t0 (d / (2 * (|M| + 1)))
  have ht : 0 < t := lt_min ht0 (by positivity)
  have ht1 : t ≤ t0 := min_le_left _ _
  have ht2 : t ≤ d / (2 * (|M| + 1)) := min_le_right _ _
  have hMt : M * t ≤ |M| * t := mul_le_mul_of_nonneg_right (le_abs_self M) ht.le
  have h2 : |M| * t < d := by
    have : |M| * t ≤ |M| * (d / (2 * (|M| + 1))) := mul_le_mul_of_nonneg_left ht2 (abs_nonneg M)
    have h3 : |M| * (d / (2 * (|M| + 1))) < d := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg M]
    linarith
  have := h t ht ht1
  simp only [d] at h2
  linarith

open MeasureTheory in
/-- **The subgradient of `F` at `γ_{\dotψ}` is the pointwise gradient**:
`⟪g, δ⟫ = ∫\dotχ(γ_{\dotψ}(z))δ(z)\,dμ(z)` when `γ_{\dotψ}` has a `δ₀`-tube inside `U₀`. -/
theorem subgrad_eq_integral {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ) {γψ g : 𝒜} {δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hreg : ∀ z x, |x - K.ev γψ z| ≤ δ₀ → x ∈ U₀) (hg : IsSubgrad (dispF K χ μ) γψ g) (δ : 𝒜) :
    inner ℝ g δ = ∫ z, deriv χ.real (K.ev γψ z) * K.ev δ z ∂μ := by
  set ε := δ₀ / 2 with hε_def
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ₀ := by simp only [ε]; linarith
  set I := ∫ z, deriv χ.real (K.ev γψ z) * K.ev δ z ∂μ
  set B := K.κ * ‖δ‖ with hB_def
  have hB0 : 0 ≤ B := mul_nonneg K.kappa_pos.le (norm_nonneg _)
  set t0 := ε / (B + 1) with ht0_def
  have ht0 : 0 < t0 := by positivity
  have hdelta : ∀ z, |K.ev δ z| ≤ B := fun z => K.abs_ev_le δ z
  have hsmall : ∀ t, |t| ≤ t0 → ∀ z, |K.ev (γψ + t • δ) z - K.ev γψ z| ≤ |t| * B := by
    intro t _ z
    rw [K.ev_add, K.ev_smul, add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_left (hdelta z) (abs_nonneg t)
  have htB : ∀ t, |t| ≤ t0 → |t| * B ≤ ε := by
    intro t ht
    calc |t| * B ≤ t0 * B := mul_le_mul_of_nonneg_right ht hB0
      _ ≤ ε := by
        rw [ht0_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  -- the gradient term is integrable
  obtain ⟨B', hB'⟩ := cont_bounded K hχ.diff'.continuousOn le_rfl hδ0 hreg
  have hgm : Measurable fun z => deriv χ.real (K.ev γψ z) * K.ev δ z :=
    ((measurable_deriv χ.real).comp (K.meas γψ)).mul (K.meas δ)
  have hgi : Integrable (fun z => deriv χ.real (K.ev γψ z) * K.ev δ z) μ :=
    Integrable.of_bound hgm.aestronglyMeasurable (B' * B) (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB' z (K.ev γψ z) (by simp)) (hdelta z) (abs_nonneg _)
        ((abs_nonneg _).trans (hB' z (K.ev γψ z) (by simp))))
  set C := (|Cχ| + Lχ * ε) / 2 with hC_def
  have hC : 0 ≤ C := by
    have := hχ.Lnonneg; simp only [hC_def]; positivity
  -- pointwise Taylor: `|D_χ(a_z, b_z)| ≤ C(a_z - b_z)²`
  have hpt : ∀ t, |t| ≤ t0 → ∀ z,
      |χ.real (K.ev (γψ + t • δ) z) - χ.real (K.ev γψ z) -
        deriv χ.real (K.ev γψ z) * (K.ev (γψ + t • δ) z - K.ev γψ z)| ≤ C * (t * B) ^ 2 := by
    intro t ht z
    have ha : |K.ev (γψ + t • δ) z - K.ev γψ z| ≤ ε := (hsmall t ht z).trans (htB t ht)
    have hb : |K.ev γψ z - K.ev γψ z| ≤ ε := by simp; exact hε.le
    obtain ⟨hlo, hhi⟩ := chi_taylor K hχ hε.le hεδ.le hreg z ha hb
    have hbU : K.ev γψ z ∈ U₀ := hreg z _ (by simp; exact hδ0.le)
    have hc1 := hχ.lower _ hbU
    have hc2 := hχ.upper _ hbU
    have hd2 : (K.ev (γψ + t • δ) z - K.ev γψ z) ^ 2 ≤ (t * B) ^ 2 := by
      rw [← sq_abs, mul_pow, ← sq_abs t]
      have := hsmall t ht z
      calc |K.ev (γψ + t • δ) z - K.ev γψ z| ^ 2 ≤ (|t| * B) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = |t| ^ 2 * B ^ 2 := by ring
    have hsq0 : 0 ≤ (K.ev (γψ + t • δ) z - K.ev γψ z) ^ 2 := sq_nonneg _
    have hL := hχ.Lnonneg
    have hCa : Cχ ≤ |Cχ| := le_abs_self _
    rw [abs_le]; constructor
    · nlinarith [hχ.cpos]
    · nlinarith
  -- integrated: `|F(γψ + tδ) - F(γψ) - tI| ≤ C(tB)²μ(Z)`
  set mZ := (μ Set.univ).toReal
  have key : ∀ t, |t| ≤ t0 →
      (dispF K χ μ (γψ + t • δ)).toReal - (dispF K χ μ γψ).toReal - t * I ≤ C * (t * B) ^ 2 * mZ := by
    intro t ht
    obtain ⟨-, hi1, e1⟩ := dispF_tube (μ := μ) K hχ (r := ε) hε.le hεδ hreg (γ := γψ + t • δ)
      (fun z => (hsmall t ht z).trans (htB t ht))
    obtain ⟨-, hi0, e0⟩ := dispF_tube (μ := μ) K hχ (r := 0) le_rfl hδ0 hreg (γ := γψ) (fun z => by simp)
    have hi10 : Integrable (fun z => χ.real (K.ev (γψ + t • δ) z) - χ.real (K.ev γψ z)) μ :=
      hi1.sub hi0
    rw [e1, e0, ← integral_const_mul, ← integral_sub hi1 hi0, ← integral_sub hi10
      (hgi.const_mul t)]
    have hfun : (fun z => χ.real (K.ev (γψ + t • δ) z) - χ.real (K.ev γψ z) -
        t * (deriv χ.real (K.ev γψ z) * K.ev δ z)) = fun z =>
        χ.real (K.ev (γψ + t • δ) z) - χ.real (K.ev γψ z) -
          deriv χ.real (K.ev γψ z) * (K.ev (γψ + t • δ) z - K.ev γψ z) := by
      funext z; rw [K.ev_add, K.ev_smul]; ring
    rw [hfun]
    calc _ ≤ ‖∫ z, (χ.real (K.ev (γψ + t • δ) z) - χ.real (K.ev γψ z) -
            deriv χ.real (K.ev γψ z) * (K.ev (γψ + t • δ) z - K.ev γψ z)) ∂μ‖ := le_abs_self _
      _ ≤ C * (t * B) ^ 2 * mZ :=
          norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs]; exact hpt t ht z)
  -- the subgradient inequality along `γψ + tδ`
  have hsg : ∀ t, |t| ≤ t0 →
      t * inner ℝ g δ ≤ (dispF K χ μ (γψ + t • δ)).toReal - (dispF K χ μ γψ).toReal := by
    intro t ht
    have hfin := (dispF_tube (μ := μ) K hχ (r := ε) hε.le hεδ hreg (γ := γψ + t • δ)
      (fun z => (hsmall t ht z).trans (htB t ht))).1
    have := hg.2 _ hfin
    rw [add_sub_cancel_left, inner_smul_right] at this
    linarith
  set M := C * B ^ 2 * mZ
  have hM : ∀ t, C * (t * B) ^ 2 * mZ = M * t ^ 2 := fun t => by simp only [M]; ring
  apply le_antisymm
  · refine le_of_forall_small (M := M) ht0 fun t ht ht1 => ?_
    have habs : |t| ≤ t0 := by rw [abs_of_pos ht]; exact ht1
    have h1 := hsg t habs
    have h2 := key t habs
    rw [hM] at h2
    have : t * inner ℝ g δ ≤ t * (I + M * t) := by nlinarith
    exact le_of_mul_le_mul_left this ht
  · refine le_of_forall_small (M := M) ht0 fun t ht ht1 => ?_
    have habs : |-t| ≤ t0 := by rw [abs_neg, abs_of_pos ht]; exact ht1
    have h1 := hsg (-t) habs
    have h2 := key (-t) habs
    rw [hM] at h2
    have : t * I ≤ t * (inner ℝ g δ + M * t) := by nlinarith
    exact le_of_mul_le_mul_left this ht

open MeasureTheory in
/-- `F(γ) = ∫χ(γ(z))\,dμ` is finite and integrable when `γ` takes values in a compact
`S ⊆ U₀`. -/
theorem dispF_of_compact {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ) {S : Set ℝ} (hS : IsCompact S) (hSU : S ⊆ U₀) {γ : 𝒜}
    (hγ : ∀ᵐ z ∂μ, K.ev γ z ∈ S) :
    dispF K χ μ γ ≠ ⊤ ∧ Integrable (fun z => χ.real (K.ev γ z)) μ ∧
      (dispF K χ μ γ).toReal = ∫ z, χ.real (K.ev γ z) ∂μ := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hχ.diff.continuousOn.mono hSU)
  have hfin : ∀ᵐ z ∂μ, χ.χ (K.ev γ z) ≠ ⊤ := hγ.mono fun z hz => hχ.finite _ (hSU hz)
  have hmeas : Measurable fun z => χ.χ (K.ev γ z) := χ.closed.measurable.comp (K.meas γ)
  have hbd : ∀ᵐ z ∂μ, χ.χ (K.ev γ z) ≤ ENNReal.ofReal B := hγ.mono fun z hz => by
    rw [← ENNReal.ofReal_toReal (hχ.finite _ (hSU hz))]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
      have := hB _ hz; rwa [Real.norm_eq_abs] at this))
  have hle : dispF K χ μ γ ≤ ENNReal.ofReal B * μ univ :=
    calc dispF K χ μ γ ≤ ∫⁻ _, ENNReal.ofReal B ∂μ := lintegral_mono_ae hbd
      _ = ENNReal.ofReal B * μ univ := lintegral_const _
  have hlt : dispF K χ μ γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)) hle
  have hrm : Measurable fun z => χ.real (K.ev γ z) := hmeas.ennreal_toReal
  have hint : Integrable (fun z => χ.real (K.ev γ z)) μ :=
    Integrable.of_bound hrm.aestronglyMeasurable B (hγ.mono fun z hz => hB _ hz)
  refine ⟨hlt, hint, ?_⟩
  rw [dispF, ← integral_toReal hmeas.aemeasurable (hfin.mono fun z h => h.lt_top)]
  rfl

open MeasureTheory in
/-- `(γ_a − γ_b)²` is `μ`-integrable (bounded by `(κ(‖a‖ + ‖b‖))²`). -/
theorem ev_sub_sq_integrable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) (a b : 𝒜) : Integrable (fun z => (K.ev a z - K.ev b z) ^ 2) μ :=
  Integrable.of_bound (((K.meas a).sub (K.meas b)).pow_const 2).aestronglyMeasurable
    ((K.κ * (‖a‖ + ‖b‖)) ^ 2) (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |K.ev a z - K.ev b z| ≤ |K.ev a z| + |K.ev b z| := abs_sub _ _
        _ ≤ K.κ * ‖a‖ + K.κ * ‖b‖ := add_le_add (K.abs_ev_le a z) (K.abs_ev_le b z)
        _ = K.κ * (‖a‖ + ‖b‖) := by ring)

open MeasureTheory in
-- ---- \ref{thm:bellman-balancing} (proof of (3), at 9b90e58) ----
--> Since $\tilde\gamma$ and $\griesz$ are uniformly bounded on $\operatorname{supp}(m)$, $\|\tilde\gamma - \griesz\|_{L_2(m)}^2 \lesssim D_F(\tilde\gamma, \griesz) \to 0$ by \cref{lem:bellman-offset}(3), whose last clause gives the sup-norm claim under precompactness.
/-- **`‖γ - γ_{\dotψ}‖²_{L_2(μ)} ≲ D_F(γ, γ_{\dotψ})`.** `μ` is the on-risk measure of `dispF`, so
the bound is in `L_2(m)` with no further weight. The constant is `c' = c_χδ₀/(2D)` with
`D = \max(δ₀, κ(‖γ‖ + ‖γ_{\dotψ}‖))`. -/
theorem sq_L2_le_bregmanF_fin {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ) {γψ g γ : 𝒜} {δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hreg : ∀ z x, |x - K.ev γψ z| ≤ δ₀ → x ∈ U₀) (hg : IsSubgrad (dispF K χ μ) γψ g)
    (hF : dispF K χ μ γ ≠ ⊤) :
    let D := max δ₀ (K.κ * (‖γ‖ + ‖γψ‖))
    cχ * δ₀ / (2 * D) * ∫ z, (K.ev γ z - K.ev γψ z) ^ 2 ∂μ ≤
      bregman (fun γ => (dispF K χ μ γ).toReal) g γ γψ := by
  intro D
  have hD : δ₀ ≤ D := le_max_left _ _
  have hmγ : Measurable fun z => χ.χ (K.ev γ z) := χ.closed.measurable.comp (K.meas γ)
  have hfinγ : ∀ᵐ z ∂μ, χ.χ (K.ev γ z) < ⊤ := ae_lt_top hmγ hF
  have hiγ : Integrable (fun z => χ.real (K.ev γ z)) μ :=
    integrable_toReal_of_lintegral_ne_top hmγ.aemeasurable hF
  have eγ : (dispF K χ μ γ).toReal = ∫ z, χ.real (K.ev γ z) ∂μ := by
    rw [dispF, ← integral_toReal hmγ.aemeasurable hfinγ]; rfl
  obtain ⟨-, hiψ, eψ⟩ := dispF_tube (μ := μ) K hχ (r := 0) le_rfl hδ0 hreg (γ := γψ) (fun z => by simp)
  have hgrad := subgrad_eq_integral (μ := μ) K hχ hδ0 hreg hg (γ - γψ)
  -- the gradient term is integrable
  obtain ⟨B', hB'⟩ := cont_bounded K hχ.diff'.continuousOn le_rfl hδ0 hreg
  have hgm : Measurable fun z => deriv χ.real (K.ev γψ z) * K.ev (γ - γψ) z :=
    ((measurable_deriv χ.real).comp (K.meas γψ)).mul (K.meas (γ - γψ))
  have hgi : Integrable (fun z => deriv χ.real (K.ev γψ z) * K.ev (γ - γψ) z) μ :=
    Integrable.of_bound hgm.aestronglyMeasurable (B' * (K.κ * ‖γ - γψ‖))
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB' z (K.ev γψ z) (by simp)) (K.abs_ev_le _ z) (abs_nonneg _)
          ((abs_nonneg _).trans (hB' z (K.ev γψ z) (by simp))))
  -- `D_F = ∫D_χ(γ(z), γψ(z))dμ`
  have hDF : bregman (fun γ => (dispF K χ μ γ).toReal) g γ γψ =
      ∫ z, (χ.real (K.ev γ z) - χ.real (K.ev γψ z) -
        deriv χ.real (K.ev γψ z) * (K.ev γ z - K.ev γψ z)) ∂μ := by
    have hi10 : Integrable (fun z => χ.real (K.ev γ z) - χ.real (K.ev γψ z)) μ := hiγ.sub hiψ
    simp only [bregman]
    rw [eγ, eψ, hgrad, ← integral_sub hiγ hiψ, ← integral_sub hi10 hgi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [K.ev_sub]
  -- pointwise `D_χ ≥ c'(a - b)²`
  have hpt : ∀ᵐ z ∂μ, cχ * δ₀ / (2 * D) * (K.ev γ z - K.ev γψ z) ^ 2 ≤
      χ.real (K.ev γ z) - χ.real (K.ev γψ z) - deriv χ.real (K.ev γψ z) * (K.ev γ z - K.ev γψ z) := by
    filter_upwards [hfinγ] with z hz
    have hU : Icc (K.ev γψ z - δ₀) (K.ev γψ z + δ₀) ⊆ U₀ := fun x hx =>
      hreg z x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    have hab : |K.ev γ z - K.ev γψ z| ≤ D := by
      calc |K.ev γ z - K.ev γψ z| ≤ |K.ev γ z| + |K.ev γψ z| := abs_sub _ _
        _ ≤ K.κ * ‖γ‖ + K.κ * ‖γψ‖ := add_le_add (K.abs_ev_le γ z) (K.abs_ev_le γψ z)
        _ = K.κ * (‖γ‖ + ‖γψ‖) := by ring
        _ ≤ D := le_max_right _ _
    exact bregman_chi_quad hχ hδ0 hD hU hz.ne hab
  have hsqi : Integrable (fun z => (K.ev γ z - K.ev γψ z) ^ 2) μ := ev_sub_sq_integrable K γ γψ
  rw [hDF, ← integral_const_mul]
  exact integral_mono_ae (hsqi.const_mul _) ((hiγ.sub hiψ).sub
    (hgi.congr (Filter.Eventually.of_forall fun z => by simp only [K.ev_sub]))) hpt

open MeasureTheory in
/-- **`‖γ - γ_{\dotψ}‖²_{L_2(μ)} ≲ D_F(γ, γ_{\dotψ})`.** `μ` is the on-risk measure of `dispF`, so
the bound is in `L_2(m)` with no further weight. The constant is `c' = c_χδ₀/(2D)` with
`D = \max(δ₀, κ(‖γ‖ + ‖γ_{\dotψ}‖))`. -/
theorem sq_L2_le_bregmanF {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ) {γψ g γ : 𝒜} {δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hreg : ∀ z x, |x - K.ev γψ z| ≤ δ₀ → x ∈ U₀) (hg : IsSubgrad (dispF K χ μ) γψ g)
    {S : Set ℝ} (hS : IsCompact S) (hSU : S ⊆ U₀) (hγ : ∀ᵐ z ∂μ, K.ev γ z ∈ S) :
    let D := max δ₀ (K.κ * (‖γ‖ + ‖γψ‖))
    cχ * δ₀ / (2 * D) * ∫ z, (K.ev γ z - K.ev γψ z) ^ 2 ∂μ ≤
      bregman (fun γ => (dispF K χ μ γ).toReal) g γ γψ := by
  exact sq_L2_le_bregmanF_fin (μ := μ) K hχ hδ0 hreg hg
    (dispF_of_compact (μ := μ) K hχ hS hSU hγ).1

open MeasureTheory in
/-- **The deterministic core of the `L_2(m)` clause of `\ref{thm:bellman-balancing}`(3)**:
`∫(\hatγ - γ_{\dotψ})²dm ≤ 2κ²m(Z)‖\hatγ - \tildeγ‖² + \frac{2}{c'}D_F(\tildeγ, γ_{\dotψ})`, with
`c' = c_χδ₀/(2D)` and `D = \max(δ₀, κ(‖\tildeγ‖ + ‖γ_{\dotψ}‖))`. -/
theorem sq_L2_hat_le {𝒜 : Type*} [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜]
    [CompleteSpace 𝒜] {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (K : FeatureMap 𝒜 Z) {χ : Dispersion} {U₀ : Set ℝ} {cχ Cχ Lχ : ℝ}
    (hχ : ChiNear χ U₀ cχ Cχ Lχ) {γψ g γt γhat : 𝒜} {δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hreg : ∀ z x, |x - K.ev γψ z| ≤ δ₀ → x ∈ U₀) (hg : IsSubgrad (dispF K χ μ) γψ g)
    {S : Set ℝ} (hS : IsCompact S) (hSU : S ⊆ U₀) (hγt : ∀ᵐ z ∂μ, K.ev γt z ∈ S) :
    let D := max δ₀ (K.κ * (‖γt‖ + ‖γψ‖))
    ∫ z, (K.ev γhat z - K.ev γψ z) ^ 2 ∂μ ≤
      2 * K.κ ^ 2 * (μ Set.univ).toReal * ‖γhat - γt‖ ^ 2 +
        2 / (cχ * δ₀ / (2 * D)) * bregman (fun γ => (dispF K χ μ γ).toReal) g γt γψ := by
  intro D
  have hD0 : 0 < D := lt_of_lt_of_le hδ0 (le_max_left _ _)
  have hc' : 0 < cχ * δ₀ / (2 * D) := by have := hχ.cpos; positivity
  have hmain := sq_L2_le_bregmanF (μ := μ) K hχ hδ0 hreg hg hS hSU hγt
  -- integrability of the squares
  have hsq : ∀ a b : 𝒜, Integrable (fun z => (K.ev a z - K.ev b z) ^ 2) μ := fun a b =>
    ev_sub_sq_integrable K a b
  -- pointwise `(a + b)² ≤ 2a² + 2b²`
  have hpt : ∀ z, (K.ev γhat z - K.ev γψ z) ^ 2 ≤
      2 * (K.ev γhat z - K.ev γt z) ^ 2 + 2 * (K.ev γt z - K.ev γψ z) ^ 2 := fun z => by
    nlinarith [sq_nonneg (K.ev γhat z - K.ev γt z - (K.ev γt z - K.ev γψ z))]
  have h1 : ∫ z, (K.ev γhat z - K.ev γt z) ^ 2 ∂μ ≤ K.κ ^ 2 * ‖γhat - γt‖ ^ 2 * (μ Set.univ).toReal := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := K.κ ^ 2 * ‖γhat - γt‖ ^ 2)
      (f := fun z => (K.ev γhat z - K.ev γt z) ^ 2) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← K.ev_sub, ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (K.abs_ev_le _ z) 2)
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)
  have h2 : ∫ z, (K.ev γt z - K.ev γψ z) ^ 2 ∂μ ≤
      1 / (cχ * δ₀ / (2 * D)) * bregman (fun γ => (dispF K χ μ γ).toReal) g γt γψ := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc', mul_comm]; exact hmain
  calc ∫ z, (K.ev γhat z - K.ev γψ z) ^ 2 ∂μ
      ≤ ∫ z, (2 * (K.ev γhat z - K.ev γt z) ^ 2 + 2 * (K.ev γt z - K.ev γψ z) ^ 2) ∂μ :=
        integral_mono (hsq _ _) (((hsq _ _).const_mul 2).add ((hsq _ _).const_mul 2)) hpt
    _ = 2 * ∫ z, (K.ev γhat z - K.ev γt z) ^ 2 ∂μ + 2 * ∫ z, (K.ev γt z - K.ev γψ z) ^ 2 ∂μ := by
        rw [integral_add ((hsq _ _).const_mul 2) ((hsq _ _).const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by
        have e : 2 / (cχ * δ₀ / (2 * D)) = 2 * (1 / (cχ * δ₀ / (2 * D))) := by ring
        rw [e]; nlinarith [h1, h2]

end SurvivalDynamics

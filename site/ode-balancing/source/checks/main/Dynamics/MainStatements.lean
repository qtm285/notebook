import Dynamics.Adjoints
import Dynamics.Bands
import Dynamics.Boxcar
import Dynamics.FixedReading
import Dynamics.Gain
import Dynamics.Grid
import Dynamics.Implementation
import Dynamics.Likelihood
import Dynamics.Order
import Dynamics.Quantiles
import Dynamics.Records
import Dynamics.Regime
import Dynamics.Resolution
import Dynamics.Taper
import Dynamics.Volterra

import Dynamics.AdjointMean
import Dynamics.Extended
import Dynamics.Innovation
import Dynamics.Oracle
import Dynamics.Process
import Dynamics.Projection
import Dynamics.RegimeDerivative
import Dynamics.Separation
import Dynamics.Targeting
import Dynamics.Window

/-! Each block identifies the part of the printed result it checks.
The accompanying README explains the reductions used in the hypotheses. -/

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace RealInnerProductSpace
open Dynamics InferenceToolkit
open scoped ENNReal
namespace OdeReader

-- ---- \ref{lem:regime-diff} Both conclusions under the density law on an arbitrary feasible segment ----
-- > D\E_{i,j,\vartheta}\bigl[f_{i,\vartheta}\bigr][u]
-- > = \E_{i,j,\vartheta}\bigl\{\dot f_{i,\vartheta}[u] + f_{i,\vartheta}\,\ell_{i,\vartheta}^j[u]\bigr\}
-- > \Bigl|\E_{i,j,\vartheta+u}\bigl[f_{i,\vartheta+u}\bigr]
-- > - \E_{i,j,\vartheta}\bigl[f_{i,\vartheta}\bigr]
-- > - D\E_{i,j,\vartheta}\bigl[f_{i,\vartheta}\bigr][u]\Bigr|
-- > \le \frac{3 + M_f}{2}\,C_1\,\norm{u}_\Theta^2.
-- proved by: Dynamics.regime_derivative
def regime_derivative : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f df ddf L S ddL : ℝ → Ω → ℝ) (U A B : Ω → ℝ)
    {M C r : ℝ} (_hm : 0 ≤ M) (_hc : 0 ≤ C)
    (_meas : ∀ t ∈ Icc (0:ℝ) 1, Measurable (L t) ∧ Measurable (f t) ∧
      Measurable (df t) ∧ Measurable (S t))
    (_density : ∀ t ∈ Icc (0:ℝ) 1, Integrable (L t) P ∧ ∀ᵐ ω ∂P, 0 < L t ω)
    (_first : ∀ t ∈ Icc (0:ℝ) 1,
      let X := fun ω => (df t ω)^2 + (S t ω)^2
      Integrable X (law P (L t)) ∧ (∫ ω, X ω ∂law P (L t)) ≤ C*r^2)
    (_second : ∀ t ∈ Icc (0:ℝ) 1,
      let Y := fun ω => |ddf t ω| + |ddL t ω| / L t ω
      Integrable Y (law P (L t)) ∧ (∫ ω, Y ω ∂law P (L t)) ≤ C*r^2)
    (_env : Integrable (fun ω => U ω * A ω + M * B ω) P)
    (_path : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => f s ω) (df t ω) (Icc 0 1) t ∧
      HasDerivWithinAt (fun s => df s ω) (ddf t ω) (Icc 0 1) t ∧
      HasDerivWithinAt (fun s => L s ω) (L t ω * S t ω) (Icc 0 1) t ∧
      HasDerivWithinAt (fun s => L s ω * S s ω) (ddL t ω) (Icc 0 1) t ∧
      |f t ω| ≤ M ∧ 0 ≤ L t ω ∧ L t ω ≤ U ω ∧ |ddL t ω| ≤ B ω ∧
      |df t ω| + M*|S t ω| + |ddf t ω| + 2*|df t ω * S t ω| ≤ A ω),
    let g := fun t => ∫ ω, f t ω ∂law P (L t)
    let D := ∫ ω, df 0 ω + f 0 ω * S 0 ω ∂law P (L 0)
    HasDerivWithinAt g D (Icc 0 1) 0 ∧ |g 1 - g 0 - D| ≤ (3+M)/2*C*r^2

-- ---- \ref{lem:regime-diff} Derivative and half-factor remainder given the density moments, integrability and envelope ----
-- > and satisfies the uniform quadratic Taylor remainder bound
-- > \le \frac{3 + M_f}{2}\,C_1\,\norm{u}_\Theta^2.
-- proved by: Dynamics.fixed_record
def fixed_record : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f df ddf L S ddL : ℝ → Ω → ℝ) (H : Ω → ℝ) {M C : ℝ} (_hm : 0 ≤ M) (_hc : 0 ≤ C)
    (_pay : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ ω ∂P, |f t ω| ≤ M)
    (_pos : ∀ t ∈ Icc (0:ℝ) 1, ∀ᵐ ω ∂P, 0 < L t ω)
    (_iF : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun ω => f t ω * L t ω) P)
    (_iD : ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun ω => df t ω * L t ω + f t ω * (L t ω * S t ω)) P)
    (_ia : ∀ t ∈ Icc (0:ℝ) 1,
      Integrable (fun ω => L t ω * ((df t ω)^2+(S t ω)^2)) P)
    (_ib : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun ω => L t ω * |ddf t ω| + |ddL t ω|) P)
    (_ha : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, L t ω * ((df t ω)^2+(S t ω)^2) ∂P) ≤ C)
    (_hb : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, L t ω * |ddf t ω| + |ddL t ω| ∂P) ≤ C)
    (_iH : Integrable H P)
    (_path : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => f s ω) (df t ω) (Icc 0 1) t ∧
      HasDerivWithinAt (fun s => df s ω) (ddf t ω) (Icc 0 1) t ∧
      HasDerivWithinAt (fun s => L s ω) (L t ω * S t ω) (Icc 0 1) t ∧
      HasDerivWithinAt (fun s => L s ω * S s ω) (ddL t ω) (Icc 0 1) t ∧
      |df t ω * L t ω + f t ω * (L t ω * S t ω)| ≤ H ω ∧
      |L t ω * ddf t ω + 2 * df t ω * (L t ω * S t ω) + f t ω * ddL t ω| ≤ H ω),
    let g := fun s => ∫ ω, f s ω * L s ω ∂P
    let derivative := ∫ ω, (df 0 ω + f 0 ω * S 0 ω) * L 0 ω ∂P
    HasDerivWithinAt g derivative (Icc 0 1) 0 ∧
      |g 1 - g 0 - derivative| ≤ (3 + M)/2*C

-- ---- \ref{lem:regime-diff} Product derivatives on a closed segment with the density score identity ----
-- > &= \E_{P_{i,\mathrm{ref}}}\bigl[\dot f_{i,\vartheta_s}[u] L_{i,\vartheta_s}^j + f_{i,\vartheta_s}\dot L_{i,\vartheta_s}^j[u]\bigr]
-- > &= \E_{i,j,\vartheta_s}\!\left\{\ddot f_{i,\vartheta_s}[u, u] + 2\dot f_{i,\vartheta_s}[u] \ell_{i,\vartheta_s}^j[u] + f_{i,\vartheta_s}\frac{\ddot L_{i,\vartheta_s}^j[u, u]}{L_{i,\vartheta_s}^j}\right\}.
-- proved by: Dynamics.fixed_product
def fixed_product : Prop :=
  ∀ (f df ddf L S ddL : ℝ → ℝ) (s : ℝ)
    (_hf : HasDerivWithinAt f (df s) (Icc 0 1) s)
    (_hf' : HasDerivWithinAt df (ddf s) (Icc 0 1) s)
    (_hl : HasDerivWithinAt L (L s * S s) (Icc 0 1) s)
    (_hl' : HasDerivWithinAt (fun t => L t * S t) (ddL s) (Icc 0 1) s),
    HasDerivWithinAt (fun t => f t * L t) (df s * L s + f s * (L s * S s)) (Icc 0 1) s ∧
    HasDerivWithinAt (fun t => df t * L t + f t * (L t * S t))
      (L s * ddf s + 2 * df s * (L s * S s) + f s * ddL s) (Icc 0 1) s

-- ---- \ref{lem:regime-diff} Pointwise bound on the second derivative of the density-weighted payoff ----
-- > By Cauchy--Schwarz and Young's inequality, $2\E_{i,j,\vartheta_s}|\dot f_{i,\vartheta_s}[u] \ell_{i,\vartheta_s}^j[u]| \le \E_{i,j,\vartheta_s}[\dot f_{i,\vartheta_s}[u]^2] + \E_{i,j,\vartheta_s}[\ell_{i,\vartheta_s}^j[u]^2] \le 2 C_1\,\norm{u}_\Theta^2$.
-- proved by: Dynamics.pointwise_second
def pointwise_second : Prop :=
  ∀ {f df ddf L S ddL M : ℝ} (_hl : 0 ≤ L) (_hf : |f| ≤ M),
    |L * ddf + 2 * df * (L * S) + f * ddL| ≤
    L * (df^2 + S^2) + (1+M)*(L * |ddf| + |ddL|)

-- ---- \ref{lem:regime-diff} Integrated second derivative bound given both density-weighted moment bounds ----
-- > Combining this bound with $|f_{i,\vartheta_s}| \le M_f$ and the second-derivative moment bounds yields $|g''_i(s)| \le (3 + M_f) C_1\,\norm{u}_\Theta^2$ for all $s \in [0, 1]$.
-- proved by: Dynamics.mean_second
def mean_second : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f df ddf L S ddL : Ω → ℝ) {M C : ℝ} (_hm : 0 ≤ M) (_hc : 0 ≤ C)
    (_pos : ∀ᵐ ω ∂P, 0 ≤ L ω) (_pay : ∀ᵐ ω ∂P, |f ω| ≤ M)
    (_ia : Integrable (fun ω => L ω * ((df ω)^2+(S ω)^2)) P)
    (_ib : Integrable (fun ω => L ω * |ddf ω| + |ddL ω|) P)
    (_ha : (∫ ω, L ω * ((df ω)^2+(S ω)^2) ∂P) ≤ C)
    (_hb : (∫ ω, L ω * |ddf ω| + |ddL ω| ∂P) ≤ C),
    |∫ ω, L ω * ddf ω + 2 * df ω * (L ω * S ω) + f ω * ddL ω ∂P| ≤ (3+M)*C

-- ---- \ref{lem:regime-diff} Differentiation under the integral with a common integrable envelope ----
-- > The envelope lets us apply dominated convergence twice to obtain
-- proved by: Dynamics.segment_integral
def segment_integral : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F D : ℝ → Ω → ℝ) (H : Ω → ℝ)
    (_iF : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) P)
    (_iH : Integrable H P)
    (_path : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => F s ω) (D t ω) (Icc 0 1) t ∧ ‖D t ω‖ ≤ H ω)
    (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 1),
    HasDerivWithinAt (fun s => ∫ ω, F s ω ∂P) (∫ ω, D t ω ∂P) (Icc 0 1) t

-- ---- \ref{lem:regime-diff} Half-factor Taylor bound from a bounded second derivative on the segment ----
-- > Integrating $g_i(1) - g_i(0) - g'_i(0) = \int_0^1 (1 - s) g''_i(s)\dd s$ gives \eqref{eq:regime-rem}.
-- proved by: Dynamics.segment_remainder
def segment_remainder : Prop :=
  ∀ (g d e : ℝ → ℝ) (C : ℝ)
    (_first : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (d s) (Icc 0 1) s)
    (_second : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt d (e s) (Icc 0 1) s)
    (_bound : ∀ s ∈ Icc (0:ℝ) 1, |e s| ≤ C),
    |g 1 - g 0 - d 0| ≤ C / 2

-- ---- \ref{lem:regime-diff} Integrated Taylor bound given both derivative envelopes and the mean curvature bound ----
-- > then $\vartheta\mapsto\E_{i,j,\vartheta}[f_{i,\vartheta}]$ has directional derivative
-- > and satisfies the uniform quadratic Taylor remainder bound
-- > \le \frac{3 + M_f}{2}\,C_1\,\norm{u}_\Theta^2.
-- proved by: Dynamics.record_expansion
def record_expansion : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F D E : ℝ → Ω → ℝ) (H : Ω → ℝ) (C : ℝ)
    (_iF : ∀ s ∈ Icc (0:ℝ) 1, Integrable (F s) P)
    (_iD : ∀ s ∈ Icc (0:ℝ) 1, Integrable (D s) P) (_iH : Integrable H P)
    (_path : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => F s ω) (D t ω) (Icc 0 1) t ∧
      HasDerivWithinAt (fun s => D s ω) (E t ω) (Icc 0 1) t ∧
      ‖D t ω‖ ≤ H ω ∧ ‖E t ω‖ ≤ H ω)
    (_bound : ∀ t ∈ Icc (0:ℝ) 1, |∫ ω, E t ω ∂P| ≤ C),
    HasDerivWithinAt (fun s => ∫ ω, F s ω ∂P) (∫ ω, D 0 ω ∂P) (Icc 0 1) 0 ∧
    |(∫ ω, F 1 ω ∂P) - (∫ ω, F 0 ω ∂P) - (∫ ω, D 0 ω ∂P)| ≤ C/2

-- ---- \ref{thm:adjoint} Pathwise filter identity for given solutions with gains held fixed ----
-- > \sum_{k=1}^K \gamma_{i,k}^\top (\mathcal{A}_{i,\vartheta} u)_k
-- > = p_{i,0+}^\top D_\theta \hat X_{i,0}(\vartheta)[u]
-- > + \sum_{k=1}^K \tilde\gamma_{i,k}^\top D_{i,k}(\vartheta)[u]
-- > + \int_0^T p_{i,t}^\top B_{i,\vartheta}(t)[u]\dd t.
-- proved by: Dynamics.filter_pairing
def filter_pairing : Prop :=
  ∀ {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (N : ℕ) (t : ℕ → ℝ) (P Z : ℕ → E)
    (p z B : ℕ → ℝ → E) (A : ℕ → ℝ → E →L[ℝ] E)
    (C : ℕ → E →L[ℝ] Y) (K : ℕ → Y →L[ℝ] E) (γ D d : ℕ → Y)
    (_terminal : P N = 0)
    (_ac : ∀ k < N, AbsolutelyContinuousOnInterval (p k) (t k) (t (k+1)) ∧
      AbsolutelyContinuousOnInterval (z k) (t k) (t (k+1)))
    (_ode : ∀ k < N, ∀ᵐ s, s ∈ uIoc (t k) (t (k+1)) →
      HasDerivAt (p k) (-(A k s).adjoint (p k s)) s ∧
      HasDerivAt (z k) (A k s (z k s) + B k s) s)
    (_start : ∀ k < N, p k (t k) = P k ∧ z k (t k) = Z k)
    (_readout : ∀ k < N, d k = C k (z k (t (k+1))) + D k)
    (_feedback : ∀ k < N, Z (k+1) = z k (t (k+1)) - K k (d k))
    (_jump : ∀ k < N, p k (t (k+1)) =
      P (k+1) + (C k).adjoint (γ k - (K k).adjoint (P (k+1)))),
    ∑ k ∈ Finset.range N, ⟪γ k,d k⟫_ℝ = ⟪P 0,Z 0⟫_ℝ +
      (∑ k ∈ Finset.range N, ⟪γ k - (K k).adjoint (P (k+1)),D k⟫_ℝ) +
      ∑ k ∈ Finset.range N, ∫ s in t k..t (k+1), ⟪p k s,B k s⟫_ℝ

-- ---- \ref{thm:adjoint} Backward transition at a reading given the homogeneous flow ----
-- > Equivalently, writing $\Phi_{i,k} \in \R^{d \times d}$ for the fundamental transition matrix of $\dot z = A_{i,\vartheta}(t) z$ across $[t_{k-1}, t_k]$, $p_{i,t_{k-1}+} = \Phi_{i,k}^\top\bigl(I_d - C_{i,k}(\vartheta)^\top K_{i,k}(\vartheta)^\top\bigr) p_{i,t_k+} + \Phi_{i,k}^\top C_{i,k}(\vartheta)^\top \gamma_{i,k}$.
-- proved by: Dynamics.backward_step
def backward_step : Prop :=
  ∀ {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (a b : ℝ) (p : ℝ → E) (z : E → ℝ → E) (A : ℝ → E →L[ℝ] E)
    (C : E →L[ℝ] Y) (K : Y →L[ℝ] E) (Φ : E →L[ℝ] E) (post : E) (γ : Y)
    (_hp : AbsolutelyContinuousOnInterval p a b)
    (_hz : ∀ x, AbsolutelyContinuousOnInterval (z x) a b)
    (_ode : ∀ x, ∀ᵐ s, s ∈ uIoc a b → HasDerivAt p (-(A s).adjoint (p s)) s ∧
      HasDerivAt (z x) (A s (z x s)) s)
    (_start : ∀ x, z x a = x) (_finish : ∀ x, z x b = Φ x)
    (_jump : p b = post + C.adjoint (γ - K.adjoint post)),
    p a = Φ.adjoint (post - C.adjoint (K.adjoint post)) + Φ.adjoint (C.adjoint γ)

-- ---- \ref{thm:adjoint} Pairing on one interval given absolutely continuous solutions of the two ODEs ----
-- > p_{i,t_k-}^\top z_{i,t_k-} - p_{i,t_{k-1}+}^\top z_{i,t_{k-1}+}
-- > = \int_{t_{k-1}}^{t_k} p_{i,t}^\top B_{i,\vartheta}(t)[u]\dd t.
-- proved by: Dynamics.interval_pairing
def interval_pairing : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (p z B : ℝ → E) (A : ℝ → E →L[ℝ] E)
    (_hp : AbsolutelyContinuousOnInterval p a b) (_hz : AbsolutelyContinuousOnInterval z a b)
    (_ode : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt p (-(A t).adjoint (p t)) t ∧ HasDerivAt z (A t (z t) + B t) t),
    ⟪p b,z b⟫_ℝ - ⟪p a,z a⟫_ℝ = ∫ t in a..b, ⟪p t,B t⟫_ℝ

-- ---- \ref{thm:adjoint} One reading with fixed gain and a direct measurement effect ----
-- > &= -\gamma_{i,k}^\top\dot m_{i,k}[u] + \tilde\gamma_{i,k}^\top D_{i,k}[u],\label{eq:ibp-jump}
-- proved by: Dynamics.reset
def reset : Prop :=
  ∀ {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (C : E →L[ℝ] Y) (K : Y →L[ℝ] E) (p z : E) (γ D : Y),
    ⟪γ,C z + D⟫_ℝ =
      ⟪p + C.adjoint (γ - K.adjoint p),z⟫_ℝ -
      ⟪p,z - K (C z + D)⟫_ℝ + ⟪γ - K.adjoint p,D⟫_ℝ

-- ---- \ref{thm:adjoint} Summation of the one-step pairing identities ----
-- > Summing \eqref{eq:ibp-interval} and \eqref{eq:ibp-jump} over $k=1,\ldots,K$ leaves
-- > p_{i,t_K+}^\top z_{i,t_K+}-p_{i,0+}^\top z_{i,0+}
-- proved by: Dynamics.telescope
def telescope : Prop :=
  ∀ (N : ℕ) (a b v : ℕ → ℝ)
    (_step : ∀ k < N, a k = v k - v (k+1) + b k),
    ∑ k ∈ Finset.range N, a k =
      v 0 - v N + ∑ k ∈ Finset.range N, b k

-- ---- \ref{sec:adjoint} Refitted gain at one reading adds the gain derivative times the innovation ----
-- > If we vary the gain along the path, \eqref{eq:fwd-filter-reset} acquires the additional term $(D_\theta K_{i,k}(\vartheta)[u])e_{i,k}(\vartheta)$.
-- proved by: Dynamics.gain_derivative
def gain_derivative : Prop :=
  ∀ {E Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Y]
    [NormedSpace ℝ E] [NormedSpace ℝ Y]
    (X : ℝ → E) (K : ℝ → Y →L[ℝ] E) (m : ℝ → Y) (obs : Y)
    {s : ℝ} {z : E} {K' : Y →L[ℝ] E} {d : Y}
    (_hx : HasDerivAt X z s) (_hk : HasDerivAt K K' s) (_hm : HasDerivAt m d s),
    HasDerivAt (fun t => X t + K t (obs - m t))
      (z - K s d + K' (obs - m s)) s

-- ---- \ref{sec:adjoint} Extra pairing with the post-reading adjoint for a perturbed reset ----
-- > If we vary the gain along the path, \eqref{eq:fwd-filter-reset} acquires the additional term $(D_\theta K_{i,k}(\vartheta)[u])e_{i,k}(\vartheta)$.
-- proved by: Dynamics.updated_reset
def updated_reset : Prop :=
  ∀ {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (C : E →L[ℝ] Y) (K : Y →L[ℝ] E) (p z δ : E) (γ D : Y),
    ⟪γ,C z + D⟫_ℝ =
      ⟪p + C.adjoint (γ - K.adjoint p),z⟫_ℝ -
      ⟪p,z - K (C z + D) + δ⟫_ℝ + ⟪γ - K.adjoint p,D⟫_ℝ + ⟪p,δ⟫_ℝ

-- ---- \ref{thm:adjoint} Mean identity given the score derivative and pathwise integral equations ----
-- > D\E_{i,j,\vartheta}[f_{i,\vartheta}][u]
-- > =\E_{i,j,\vartheta}\!\left\{q_{i,0-}^\top y_{i,0}+\Lambda_{i,\mathrm{dir}}[u]
-- > +\int_0^T q_{i,t}^\top \tilde B_{i,t}[u]\dd t\right\}.
-- proved by: Dynamics.regime_adjoint
def regime_adjoint : Prop :=
  ∀ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω)
    (g : ℝ → ℝ) (pay score direct : Ω → ℝ) (dt : Measure ℝ) (μ : Ω → Measure ℝ) [SFinite dt] [∀ ω, SFinite (μ ω)]
    (A : Ω → ℝ → E →L[ℝ] E) (B y f q a b : Ω → ℝ → E) (y₀ q₀ : Ω → E)
    (_der : HasDerivWithinAt g (∫ ω, pay ω + score ω ∂P) (Icc 0 1) 0)
    (_paths : ∀ᵐ ω ∂P,
      pay ω + score ω = (∫ t, ⟪a ω t,y ω t⟫_ℝ ∂μ ω) + direct ω ∧
      (∀ s, f ω s = A ω s (y ω s) + B ω s) ∧
      (∀ s, b ω s = (A ω s).adjoint (q ω s)) ∧
      (∀ t, y ω t = y₀ ω + ∫ s, (if s ≤ t then f ω s else 0) ∂dt) ∧
      (∀ᵐ s ∂dt, q ω s = tailMass (μ ω) (a ω) s + tailMass dt (b ω) s) ∧
      q₀ ω = (∫ t, a ω t ∂μ ω) + (∫ t, b ω t ∂dt) ∧
      Integrable (a ω) (μ ω) ∧ Integrable (b ω) dt ∧ Integrable (f ω) dt ∧
      Integrable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ⟪a ω p.1,f ω p.2⟫_ℝ else 0) ((μ ω).prod dt) ∧
      Integrable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ⟪b ω p.1,f ω p.2⟫_ℝ else 0) (dt.prod dt) ∧
      Integrable (fun s => ⟪tailMass (μ ω) (a ω) s,f ω s⟫_ℝ) dt ∧
      Integrable (fun s => ⟪tailMass dt (b ω) s,f ω s⟫_ℝ) dt ∧
      Integrable (fun s => ⟪b ω s,y ω s⟫_ℝ) dt ∧ Integrable (fun s => ⟪q ω s,B ω s⟫_ℝ) dt),
    HasDerivWithinAt g (∫ ω, ⟪q₀ ω,y₀ ω⟫_ℝ + direct ω +
      (∫ s, ⟪q ω s,B ω s⟫_ℝ ∂dt) ∂P) (Icc 0 1) 0

-- ---- \ref{thm:adjoint} Pathwise regime identity given the integral equations and Fubini bounds ----
-- > \dd(q_{i,t}^\top y_{i,t})
-- > =q_{i,t}^\top\tilde B_{i,t}[u]\dd t-y_{i,t}^\top\dd\mu_{i,x}(t)
-- > Integration including endpoint atoms gives the continuous identity.
-- proved by: Dynamics.ordinary_regime
def ordinary_regime : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (dt μ : Measure ℝ) [SFinite dt] [SFinite μ]
    (A : ℝ → E →L[ℝ] E) (B y f q a b : ℝ → E) (y₀ q₀ : E) (direct : ℝ)
    (_dy : ∀ s, f s = A s (y s) + B s)
    (_dq : ∀ s, b s = (A s).adjoint (q s))
    (_hy : ∀ t, y t = y₀ + ∫ s, (if s ≤ t then f s else 0) ∂dt)
    (_hq : ∀ᵐ s ∂dt, q s = Dynamics.tailMass μ a s + Dynamics.tailMass dt b s)
    (_init : q₀ = (∫ t, a t ∂μ) + ∫ t, b t ∂dt)
    (_ia : Integrable a μ) (_ib : Integrable b dt) (_iF : Integrable f dt)
    (_ka : Integrable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ⟪a p.1,f p.2⟫_ℝ else 0) (μ.prod dt))
    (_kb : Integrable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ⟪b p.1,f p.2⟫_ℝ else 0) (dt.prod dt))
    (_ta : Integrable (fun s => ⟪Dynamics.tailMass μ a s,f s⟫_ℝ) dt)
    (_tb : Integrable (fun s => ⟪Dynamics.tailMass dt b s,f s⟫_ℝ) dt)
    (_iby : Integrable (fun s => ⟪b s,y s⟫_ℝ) dt) (_iqB : Integrable (fun s => ⟪q s,B s⟫_ℝ) dt),
    (∫ t, ⟪a t,y t⟫_ℝ ∂μ) + direct = ⟪q₀,y₀⟫_ℝ + direct + ∫ s, ⟪q s,B s⟫_ℝ ∂dt

-- ---- \ref{thm:adjoint} Fubini identity for a vector density including endpoint atoms ----
-- > =\int_{[0,T]} y_{i,t}^\top\dd\mu_{i,x}(t)+\Lambda_{i,\mathrm{dir}}[u]
-- > Integration including endpoint atoms gives the continuous identity.
-- proved by: Dynamics.triangle_pairing
def triangle_pairing : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (dt μ : Measure ℝ) [SFinite dt] [SFinite μ]
    (y f a : ℝ → E) (y₀ : E)
    (_hy : ∀ t, y t = y₀ + ∫ s, (if s ≤ t then f s else 0) ∂dt)
    (_ia : Integrable a μ) (_iF : Integrable f dt)
    (_ik : Integrable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ⟪a p.1,f p.2⟫_ℝ else 0) (μ.prod dt)),
    (∫ t, ⟪a t,y t⟫_ℝ ∂μ) =
      ⟪∫ t, a t ∂μ,y₀⟫_ℝ + ∫ s, ⟪Dynamics.tailMass μ a s,f s⟫_ℝ ∂dt

-- ---- \ref{thm:adjoint} Pathwise recursion with the given step Jacobians and all endpoint masses ----
-- > \sum_{m=0}^N \mu_{i,x,m}^\top y_{i,m} = q_{i,0}^\top y_{i,0} + \sum_{m=0}^{N-1} q_{i,m+1}^\top J_{i,\theta,m}[u].
-- proved by: Dynamics.discrete_regime
def discrete_regime : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (N : ℕ) (J : ℕ → E →L[ℝ] E) (B y q μ : ℕ → E)
    (direct : ℝ) (_initial : q N = μ N)
    (_fwd : ∀ m < N, y (m+1) = J m (y m) + B m)
    (_bwd : ∀ m < N, q m = (J m).adjoint (q (m+1)) + μ m),
    (∑ m ∈ Finset.range (N+1), ⟪μ m,y m⟫_ℝ) + direct =
      ⟪q 0,y 0⟫_ℝ + direct + ∑ m ∈ Finset.range N, ⟪q (m+1),B m⟫_ℝ

-- ---- \ref{thm:adjoint} Derivative of a finite average given the step Jacobians and payoff derivatives ----
-- > For a finite average over fixed driving draws, the discrete identity also holds for differentiable state feedback included in the recursion, with $\ell_{i,\vartheta}^j[u]=0$.
-- proved by: Dynamics.draw_adjoint
def draw_adjoint : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {M : ℕ} (N : ℕ) (F : Fin M → ℝ → ℝ)
    (J : Fin M → ℕ → E →L[ℝ] E) (B y q μ : Fin M → ℕ → E) (direct : Fin M → ℝ)
    (_der : ∀ i, HasDerivAt (F i)
      ((∑ m ∈ Finset.range (N+1), ⟪μ i m,y i m⟫_ℝ) + direct i) 0)
    (_terminal : ∀ i, q i N = μ i N)
    (_fwd : ∀ i m, m < N → y i (m+1) = J i m (y i m) + B i m)
    (_bwd : ∀ i m, m < N → q i m = (J i m).adjoint (q i (m+1)) + μ i m),
    HasDerivAt (fun s => (∑ i, F i s) / (M:ℝ))
      ((∑ i, (⟪q i 0,y i 0⟫_ℝ + direct i +
        ∑ m ∈ Finset.range N, ⟪q i (m+1),B i m⟫_ℝ)) / (M:ℝ)) 0

-- ---- \ref{prop:projection} Strict Bregman gap for integrable dispersions in the source direction ----
-- > F_{\barP}(\gamma) - F_{\barP}(\gamma^\circ)
-- > = \frac{1}{n}\sum_{i=1}^n \E_{P_i}\!\left[\sum_{k=1}^K D_{\chi_{i,k}}\bigl(\gamma_{i,k},\, \gamma^\circ_{i,k}\bigr)\right] \ge 0,
-- > with strict inequality whenever $\gamma \ne \gamma^\circ$ on a set of positive $\barP$-measure.
-- proved by: Dynamics.projection_gap
def projection_gap : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (χ : Ω → ℝ → ℝ) (I : Ω → Set ℝ) (g b d : Ω → ℝ)
    (_conv : ∀ᵐ ω ∂P, StrictConvexOn ℝ (I ω) (χ ω) ∧
      g ω ∈ I ω ∧ b ω ∈ I ω ∧ HasDerivAt (χ ω) (d ω) (b ω))
    (_ig : Integrable (fun ω => χ ω (g ω)) P) (_ib : Integrable (fun ω => χ ω (b ω)) P)
    (_jg : Integrable (g * d) P) (_jb : Integrable (b * d) P)
    (_balance : ∫ ω, g ω * d ω ∂P = ∫ ω, b ω * d ω ∂P),
    let D := fun ω => χ ω (g ω) - χ ω (b ω) - d ω * (g ω - b ω)
    let gap := (∫ ω, χ ω (g ω) ∂P) - ∫ ω, χ ω (b ω) ∂P
    gap = (∫ ω, D ω ∂P) ∧ 0 ≤ gap ∧ (0 < gap ↔ ¬ g =ᵐ[P] b)

-- ---- \ref{prop:projection} Strict Bregman comparison including infinite competitor dispersion ----
-- > F_{\barP}(\gamma) - F_{\barP}(\gamma^\circ)
-- > = \frac{1}{n}\sum_{i=1}^n \E_{P_i}\!\left[\sum_{k=1}^K D_{\chi_{i,k}}\bigl(\gamma_{i,k},\, \gamma^\circ_{i,k}\bigr)\right] \ge 0,
-- > with strict inequality whenever $\gamma \ne \gamma^\circ$ on a set of positive $\barP$-measure.
-- proved by: Dynamics.extended_gap
def extended_gap : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (χ : Ω → ℝ → ℝ≥0∞) (g b d : Ω → ℝ)
    (_conv : ∀ᵐ ω ∂P, StrictConvexOn ℝ {x | χ ω x ≠ ⊤} (fun x => (χ ω x).toReal) ∧
      χ ω (b ω) ≠ ⊤ ∧ HasDerivAt (fun x => (χ ω x).toReal) (d ω) (b ω))
    (_mg : AEMeasurable (fun ω => χ ω (g ω)) P) (_mb : AEMeasurable (fun ω => χ ω (b ω)) P)
    (_fin : (∫⁻ ω, χ ω (b ω) ∂P) ≠ ⊤)
    (_ip : Integrable (fun ω => d ω * (g ω - b ω)) P)
    (_balance : ∫ ω, d ω * (g ω - b ω) ∂P = 0),
    let p := fun ω => d ω * (g ω - b ω)
    let D := fun ω => χ ω (g ω) + ENNReal.ofReal (-p ω) - (χ ω (b ω) + ENNReal.ofReal (p ω))
    (∫⁻ ω, χ ω (g ω) ∂P) = (∫⁻ ω, χ ω (b ω) ∂P) + ∫⁻ ω, D ω ∂P ∧
      (¬ g =ᵐ[P] b → (∫⁻ ω, χ ω (b ω) ∂P) < ∫⁻ ω, χ ω (g ω) ∂P)

-- ---- \ref{prop:projection} Martingale pairing with a predictable baseline under the pooled law ----
-- > By (M3) the baseline signal is orthogonal to the innovation sums and terms from different epochs are orthogonal.
-- proved by: Dynamics.innovation_pairing
def innovation_pairing : Prop :=
  ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (H : Fin K → MeasurableSpace Ω)
    (_le : ∀ k, H k ≤ mΩ) (z : Ω → ℝ) (b d e V : Fin K → Ω → ℝ)
    (_mz : ∀ k, StronglyMeasurable[H k] z) (_iz : MemLp z 2 P)
    (_mb : ∀ k, StronglyMeasurable[H k] (b k))
    (_md : ∀ k, StronglyMeasurable[H k] (d k))
    (_mono : Monotone H) (_past : ∀ i j, i < j → StronglyMeasurable[H j] (e i))
    (_ie : ∀ k, MemLp (e k) 2 P) (_ib : ∀ k, MemLp (b k * e k) 2 P)
    (_id : ∀ k, MemLp (d k * e k) 2 P)
    (_he : ∀ k, P[e k | H k] =ᵐ[P] 0) (_hv : ∀ k, P[(e k) ^ 2 | H k] =ᵐ[P] V k),
    (∫ ω, (z ω + ∑ i, b i ω * e i ω) * (∑ j, d j ω * e j ω) ∂P) =
      ∑ i, ∫ ω, V i ω * b i ω * d i ω ∂P

-- ---- \ref{prop:projection} Orthogonality and variance reduction given source balance and square-integrable increments ----
-- > Then $\phi_{i,\mathrm{CAR}}-\psi_{i,\mathrm{IF}}$ is orthogonal to $\psi_{i,\mathrm{IF}}$ under $\barP$, and
-- > \frac{1}{n}\sum_{i=1}^n \Var_{P_i}\bigl(\psi_{i,\mathrm{IF}}\bigr)
-- > = \frac{1}{n}\sum_{i=1}^n \Var_{P_i}\bigl(\phi_{i,\mathrm{CAR}}\bigr)
-- > - \frac{1}{n}\sum_{i=1}^n \E_{P_i}\!\left[\sum_{k=1}^K V_{i,k}\bigl(\gamma_{\dot\psi,i,k} - \gamma^\circ_{i,k}\bigr)^2\right],
-- proved by: Dynamics.variance_drop
def variance_drop : Prop :=
  ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ}
    (laws : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (laws i)]
    (H : Fin n → Fin K → MeasurableSpace Ω) (_le : ∀ i k, H i k ≤ mΩ)
    (z : Fin n → Ω → ℝ) (b d e V : Fin n → Fin K → Ω → ℝ)
    (_mz : ∀ i k, StronglyMeasurable[H i k] (z i)) (_iz : ∀ i, MemLp (z i) 2 (laws i))
    (_mb : ∀ i k, StronglyMeasurable[H i k] (b i k))
    (_md : ∀ i k, StronglyMeasurable[H i k] (d i k))
    (_mono : ∀ i, Monotone (H i))
    (_past : ∀ i k j, k < j → StronglyMeasurable[H i j] (e i k))
    (_ie : ∀ i k, MemLp (e i k) 2 (laws i)) (_ib : ∀ i k, MemLp (b i k * e i k) 2 (laws i))
    (_id : ∀ i k, MemLp (d i k * e i k) 2 (laws i))
    (_he : ∀ i k, (laws i)[e i k | H i k] =ᵐ[laws i] 0)
    (_hv : ∀ i k, (laws i)[(e i k) ^ 2 | H i k] =ᵐ[laws i] V i k)
    (_balance : (∑ i, ∑ k, ∫ ω, V i k ω * b i k ω * d i k ω ∂laws i) = 0),
    let X := fun i ω => z i ω + ∑ k, b i k ω * e i k ω
    let D := fun i ω => ∑ k, d i k ω * e i k ω
    (∑ i, ∫ ω, X i ω * D i ω ∂laws i) / (n:ℝ) = 0 ∧
      (∑ i, Var[X i; laws i]) / (n:ℝ) = (∑ i, Var[X i + D i; laws i]) / (n:ℝ) -
        (∑ i, ∑ k, ∫ ω, V i k ω * (d i k ω)^2 ∂laws i) / (n:ℝ)

-- ---- \ref{prop:projection} Conditional variance lower bound and strictness at each reading ----
-- > where the subtracted term is bounded below by $n^{-1}\sum_{i=1}^n \E_{P_i}\bigl[\sum_{k=1}^K V_{i,k}\Var_{P_i}(\gamma_{\dot\psi,i,k} \mid \mathcal{G}_{i,k})\bigr] \ge 0$ and is strictly positive if $\Var_{P_i}(\gamma_{\dot\psi,i,k}\mid\mathcal{G}_{i,k})>0$ on a set of positive probability with $V_{i,k}>0$ for some $i,k$.
-- proved by: Dynamics.conditional_gap
def conditional_gap : Prop :=
  ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (_le : G ≤ mΩ)
    (g b V : Ω → ℝ) (_mg : MemLp g 2 P)
    (_mb : StronglyMeasurable[G] b) (_mv : StronglyMeasurable[G] V)
    (_nv : 0 ≤ᵐ[P] V) (_ig : Integrable (V * g^2) P) (_ib : Integrable (V * b^2) P),
    let L := V * Var[g; P | G]
    let W := V * (g-b)^2
    0 ≤ (∫ ω, L ω ∂P) ∧ (∫ ω, L ω ∂P) ≤ (∫ ω, W ω ∂P) ∧
      (¬ L =ᵐ[P] 0 → 0 < ∫ ω, W ω ∂P)

-- ---- \ref{thm:main-asymp} Attained maximum imbalance from optimality of the penalized empirical dual ----
-- > \ell(\hat u)=\eta\rho_U(\hat u)^2,\qquad
-- > |\ell(w)|\le\eta\rho_U(\hat u)\rho_U(w).
-- > Thus $b(\hgamma)=\eta\rho_U(\hat u)$.
-- proved by: Dynamics.imbalance_max
def imbalance_max : Prop :=
  ∀ {U E : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : U →ₗ[ℝ] E) (D ℓ : U → ℝ) (u : U) {η : ℝ} (_he : 0 < η)
    (_opt : ∀ v, D u + η/2 * ‖K u‖^2 ≤ D v + η/2 * ‖K v‖^2)
    (_diff : ∀ w, HasDerivAt (fun t : ℝ => D (u + t • w)) (-ℓ w) 0),
    ℓ u = η * ‖K u‖^2 ∧ (∀ w, |ℓ w| ≤ η * ‖K u‖ * ‖K w‖) ∧
      IsGreatest (ℓ '' {w | ‖K w‖ ≤ 1}) (η * ‖K u‖)

-- ---- \ref{thm:main-asymp} Both rates on the event of local curvature, fluctuation control and stationarity ----
-- > On each fold, uniformly in $z$, the imbalance is $O_P(\eta)$ and
-- > $\norm{\hgamma_z^{(f)}-\gamma^\circ_{f,\theta_0,z}}_{L_2(\barP_f)}=O_P(\sqrt\eta+r_n)$, evaluating the fitted link at a fresh record.
-- proved by: Dynamics.weight_rates
def weight_rates : Prop :=
  ∀ {c η u v M r noise b err L pilot : ℝ}
    (_hc : 0 < c) (_he : 0 < η) (_hl : 0 ≤ L) (_hv : |v| ≤ M)
    (_dual : c*r^2 - noise + η/2*(u^2-v^2) ≤ 0)
    (_fluctuation : noise ≤ c/2*r^2 + η/2)
    (_stationary : b ≤ η*u) (_link : err ≤ L * r + pilot),
    b ≤ η * Real.sqrt (M^2+1) ∧
    err ≤ L * Real.sqrt ((M^2+1)/c) * Real.sqrt η + pilot

-- ---- \ref{thm:main-asymp} Unique continuous root on the event of uniform control of slopes and residuals ----
-- > then \eqref{eq:tmle-root} admits a unique continuous root $z \mapsto \hat\epsilon_{f,z} \in [-b_n, b_n]$ with probability tending to one
-- proved by: Dynamics.continuous_root
def continuous_root : Prop :=
  ∀ {Z : Type*} [TopologicalSpace Z]
    (Q dQ : Z → ℝ → ℝ) {r a : ℝ} (_hr : 0 < r) (_ha : 0 < a)
    (_joint : Continuous (fun p : Z × Icc (-r) r => Q p.1 p.2))
    (_diff : ∀ z t, t ∈ Icc (-r) r → HasDerivAt (Q z) (dQ z t) t)
    (_slope : ∀ z, dQ z 0 ≤ -2*a)
    (_variation : ∀ z t, t ∈ Icc (-r) r → |dQ z t - dQ z 0| ≤ a)
    (_small : ∀ z, |Q z 0| ≤ a*r),
    ∃ ε : Z → ℝ, Continuous ε ∧ ∀ z, ε z ∈ Icc (-r) r ∧ Q z (ε z) = 0 ∧
      |ε z| ≤ |Q z 0|/a ∧ ∀ t ∈ Icc (-r) r, Q z t = 0 → t = ε z

-- ---- \ref{thm:main-asymp} Fold update compared with the one-step correction at the fitted root ----
-- > \psi_{f,z}(\hat\theta^\star_{f,z})-\hat\psi_z^{(f)}
-- > =\hat\epsilon_{f,z}\{\ell(k_{f,z})
-- > +(\dot\psi_{f,\vartheta,z}-\dot\psi_{\vartheta,z})(k_{f,z})\}+O_P(r_n^2).
-- proved by: Dynamics.update_error
def update_error : Prop :=
  ∀ (F dF Q dQ : ℝ → ℝ) {ε l score b ρ β B : ℝ} (_hb : 0 ≤ B)
    (_root : Q ε = 0) (_mismatch : |l - score| ≤ b*ρ + β)
    (_diff : ∀ t ∈ uIcc 0 ε, HasDerivAt F (dF t) t ∧ HasDerivAt Q (dQ t) t)
    (_lip : ∀ t ∈ uIcc 0 ε, |dF t + dQ t - (l - score)| ≤ B*|t|),
    |F ε - (F 0 + Q 0)| ≤ (b*ρ + β)*|ε| + B*ε^2

-- ---- \ref{thm:main-asymp} Oracle process convergence from projected limits and second-moment tails ----
-- > Finite-dimensional orthogonal projections in $\mathcal W$ obey the Lyapunov central limit theorem by (iv). For increasing finite-rank projections tending strongly to the identity, the expected squared norm of the omitted part of the normalized sum is the corresponding covariance tail trace, uniformly small for large $n$ by trace-norm convergence. Approximating bounded Lipschitz tests by these projections gives convergence in $\mathcal W$ and hence in $C(\Z)$.
-- proved by: Dynamics.projected_limit
def projected_limit : Prop :=
  ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (embed : E →L[ℝ] C(Z,ℝ)) (X : ∀ n, Ω n → E) (G : Ω' → E)
    (_mom : ∀ n, MemLp (X n) 2 (P n)) (_mg : MemLp G 2 Q)
    (proj : ℕ → E →L[ℝ] E) (_contract : ∀ j, ‖proj j‖ ≤ 1)
    (_approx : ∀ x, Tendsto (fun j => proj j x) atTop (𝓝 x))
    (_finite : ∀ j, TendstoInDistribution (fun n => proj j ∘ X n) atTop (proj j ∘ G) P Q)
    (_tails : ∀ δ > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      (∫ ω, ‖X n ω - proj j (X n ω)‖^2 ∂P n) ≤ δ^2),
    TendstoInDistribution (fun n => embed ∘ X n) atTop (embed ∘ G) P Q

-- ---- \ref{thm:main-asymp} Uniform expansions and weak limits given the oracle limit and fold error bounds ----
-- > &\sup_z\left|\sqrt n(\hat\psi_{\mathrm{OS},z}-\psi_z)
-- > -n^{-1/2}\sum_i\psi_{i,\mathrm{IF},z}\right|=o_P(1),\\
-- > &\sqrt n(\hat\psi_{\mathrm{OS},\cdot}-\psi_\cdot)\Longrightarrow G,
-- > $\sup_{z \in \Z}\sqrt{n}|\hat\psi_z - \hat\psi_{\mathrm{OS},z}| = o_P(1)$, so $\hat\psi_z$ in \eqref{eq:tmle-est} satisfies \eqref{eq:gp-conv}.
-- proved by: Dynamics.process_limit
def process_limit : Prop :=
  ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [SecondCountableTopology C(Z,ℝ)]
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (G : Ω' → C(Z,ℝ)) (X one updated : ∀ n, Ω n → C(Z,ℝ)) (truth : ℕ → C(Z,ℝ))
    (w η r : ℕ → ℝ) (bad : ∀ n, Set (Ω n)) (a u v : ∀ n, Ω n → ℝ)
    (R S : ∀ n, Ω n → C(Z,ℝ))
    (_clt : TendstoInDistribution X atTop G P Q)
    (_meas : ∀ n, AEMeasurable (one n) (P n) ∧ AEMeasurable (updated n) (P n))
    (_rare : Tendsto (fun n => (P n).real (bad n)) atTop (𝓝 0))
    (_tight : ∀ ε > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ n in atTop, (P n).real {ω | A < |a n ω|} < ε)
    (_noise : VanishesInProbability P atTop u ∧ VanishesInProbability P atTop v)
    (_reg : Tendsto (fun (n : ℕ) => Real.sqrt n * η n) atTop (𝓝 0))
    (_pilot : Tendsto (fun (n : ℕ) => Real.sqrt n * r n ^ 2) atTop (𝓝 0))
    (_consistent : Tendsto r atTop (𝓝 0))
    (_weights : ∀ n, w n ∈ Set.Icc (0:ℝ) 1)
    (_folds : ∀ n ω, ω ∉ bad n →
      let rate := Real.sqrt n * η n + Real.sqrt n * r n ^ 2 + r n
      Real.sqrt n • (one n ω - truth n) - X n ω = w n • R n ω + (1-w n) • S n ω ∧
      ‖R n ω‖ ≤ |u n ω| + |a n ω| * |rate| ∧
      ‖S n ω‖ ≤ |v n ω| + |a n ω| * |rate| ∧
      ‖Real.sqrt n • (updated n ω - one n ω)‖ ≤ |a n ω| * |rate|),
    let Y := fun (n : ℕ) (ω : Ω n) => Real.sqrt n • (one n ω - truth n)
    let T := fun (n : ℕ) (ω : Ω n) => Real.sqrt n • (updated n ω - truth n)
    VanishesInProbability P atTop (fun n ω => Y n ω - X n ω) ∧
    TendstoInDistribution Y atTop G P Q ∧
    VanishesInProbability P atTop (fun n ω => T n ω - Y n ω) ∧
    VanishesInProbability P atTop (fun n ω => T n ω - X n ω) ∧
    TendstoInDistribution T atTop G P Q

-- ---- \ref{thm:main-asymp} Fixed-family coverage given the studentized and conditional distribution limits ----
-- > \lim_{n\to\infty}\Pr\!\left(
-- > \psi_z\in[\tilde\psi_z\pm\hat c_{1-\alpha}(\Z)\,\widehat{\mathrm{se}}(z)]
-- > \text{ for all } z\in\Z
-- > \right)=1-\alpha .
-- proved by: Dynamics.fixed_family
def fixed_family : Prop :=
  ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Z : Type*}
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (est se : ∀ n, Ω n → Z → ℝ) (truth : ℕ → Z → ℝ)
    (T critical : ∀ n, Ω n → ℝ) (F : ∀ n, Ω n → ℝ → ℝ)
    (bad : ∀ n, Set (Ω n)) (G : ℝ → ℝ) (p c : ℝ)
    (_mono : Monotone G) (_cont : ContinuousAt G c) (_level : G c = p)
    (_lo : ∀ᶠ x in 𝓝[<] c, G x < p) (_hi : ∀ᶠ x in 𝓝[>] c, p < G x)
    (_stat : ∀ x, ContinuousAt G x →
      Tendsto (fun n => (P n).real {ω | T n ω ≤ x}) atTop (𝓝 (G x)))
    (_boot : ∀ x, ContinuousAt G x → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (P n).real {ω | ε ≤ |F n ω x - G x|}) atTop (𝓝 0))
    (_exception : Tendsto (fun n => (P n).real (bad n)) atTop (𝓝 0))
    (_quantile : ∀ n ω, ω ∉ bad n → ∀ x,
      (F n ω x < p → x ≤ critical n ω) ∧ (p < F n ω x → critical n ω ≤ x))
    (_positive : ∀ n ω, ω ∉ bad n → ∀ z, 0 < se n ω z)
    (_sup : ∀ n ω, ω ∉ bad n →
      IsLUB (Set.range fun z => |est n ω z - truth n z| / se n ω z) (T n ω)),
    Tendsto (fun n => (P n).real {ω | ∀ z, truth n z ∈
      Icc (est n ω z - critical n ω * se n ω z) (est n ω z + critical n ω * se n ω z)})
      atTop (𝓝 p)

-- ---- \ref{thm:main-asymp} Coverage event as a supremum inequality for positive standard errors ----
-- > \psi_z\in[\tilde\psi_z\pm\hat c_{1-\alpha}(\Z)\,\widehat{\mathrm{se}}(z)]
-- > \text{ for all } z\in\Z
-- proved by: Dynamics.simultaneous_event
def simultaneous_event : Prop :=
  ∀ {Z : Type*} (est truth se : Z → ℝ) (s c : ℝ)
    (_h : ∀ z, 0 < se z)
    (_sup : IsLUB (Set.range fun z => |est z - truth z| / se z) s),
    (∀ z, truth z ∈ Icc (est z - c * se z) (est z + c * se z)) ↔ s ≤ c

-- ---- \ref{thm:main-asymp} Bracketing a quantile by continuity points of the limiting distribution ----
-- > the distribution function of $\sup_z |G_z|/\sigma(z)$ is continuous and strictly increasing at its $(1-\alpha)$-quantile
-- proved by: Dynamics.continuity_bracket
def continuity_bracket : Prop :=
  ∀ {G : ℝ → ℝ} {p c : ℝ} (_mono : Monotone G)
    (_cont : ContinuousAt G c) (_level : G c = p)
    (_lo : ∀ᶠ x in 𝓝[<] c, G x < p) (_hi : ∀ᶠ x in 𝓝[>] c, p < G x),
    ∀ a b, a < p → p < b →
      (∃ l ∈ {x | ContinuousAt G x}, a < G l ∧ G l < p) ∧
      (∃ r ∈ {x | ContinuousAt G x}, p < G r ∧ G r < b)

-- ---- \ref{thm:main-asymp} Random critical value argument given both distribution limits and quantile bounds ----
-- > Studentization and the quantile assumption give convergence of $\hat c_{1-\alpha}(\Z)$ to the corresponding Gaussian quantile. Parts~1 and~2 now give \eqref{eq:multiscale-band}.
-- proved by: Dynamics.band_coverage
def band_coverage : Prop :=
  ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (T critical : ∀ n, Ω n → ℝ) (F : ∀ n, Ω n → ℝ → ℝ)
    (cover bad : ∀ n, Set (Ω n)) (G : ℝ → ℝ) (D : Set ℝ) (p : ℝ)
    (_bracket : ∀ a b, a < p → p < b →
      (∃ l ∈ D, a < G l ∧ G l < p) ∧ (∃ r ∈ D, p < G r ∧ G r < b))
    (_stat : ∀ x ∈ D, Tendsto (fun n => (P n).real {ω | T n ω ≤ x}) atTop (𝓝 (G x)))
    (_bootstrap : ∀ x ∈ D, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (P n).real {ω | ε ≤ |F n ω x - G x|}) atTop (𝓝 0))
    (_exception : Tendsto (fun n => (P n).real (bad n)) atTop (𝓝 0))
    (_quantile : ∀ n ω, ω ∉ bad n → ∀ x,
      (F n ω x < p → x ≤ critical n ω) ∧ (p < F n ω x → critical n ω ≤ x))
    (_event : ∀ n ω, ω ∉ bad n → (ω ∈ cover n ↔ T n ω ≤ critical n ω)),
    Tendsto (fun n => (P n).real (cover n)) atTop (𝓝 p)

-- ---- \ref{thm:main-asymp} Normalization comparison for identical residuals and standard errors ----
-- > Multiplying by $\sqrt{n/(n-2)}$ gives $\sqrt n\,\widehat{\mathrm{se}}(z)$, which has the same limit.
-- proved by: Dynamics.multiplier_scale
def multiplier_scale : Prop :=
  ∀ {n : ℕ} (_hn : 2 < n) (s se : ℝ),
    |s / Real.sqrt ((n:ℝ)*(n-2))| / se =
    Real.sqrt ((n:ℝ)/(n-2)) * (|s / Real.sqrt n| / (Real.sqrt n * se))

-- ---- \ref{thm:main-asymp} Limit of the multiplier normalization factor alone ----
-- > Multiplying by $\sqrt{n/(n-2)}$ gives $\sqrt n\,\widehat{\mathrm{se}}(z)$, which has the same limit.
-- proved by: Dynamics.multiplier_factor
def multiplier_factor : Prop :=
    Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)/(n-2))) atTop (𝓝 1)

-- ---- \ref{thm:resolution} Integration by parts given the kernel derivative and primitive chains ----
-- > \mathcal R_i v=R_i J^p v,\qquad
-- > (R_i x)(r)=a_i(r)x(r)+\int_0^r (-1)^p\partial_{r'}^p L_i(r,r')x(r')\dd r'.
-- proved by: Dynamics.remove_integrations
def remove_integrations : Prop :=
  ∀ (p : ℕ) (L X : ℕ → ℝ → ℝ) (r D a : ℝ)
    (_diagonal : ∀ j < p, L j r = 0 ∨ j+1 = p)
    (_direct : p = 0 → D = a)
    (_higher : ∀ j, p = j+1 → D = 0 ∧ a = (-1:ℝ)^j * L j r)
    (_zero : ∀ j < p, X (j+1) 0 = 0)
    (_ac : ∀ j < p, AbsolutelyContinuousOnInterval (L j) 0 r ∧
      AbsolutelyContinuousOnInterval (X (j+1)) 0 r)
    (_d : ∀ j < p, ∀ᵐ t, t ∈ uIoc 0 r →
      HasDerivAt (L j) (L (j+1) t) t ∧ HasDerivAt (X (j+1)) (X j t) t)
    (_ints : ∀ j ≤ p, IntervalIntegrable (fun t => L j t * X j t) volume 0 r),
    D * X 0 r + (∫ t in (0:ℝ)..r, L 0 t * X 0 t) =
      a * X p r + ∫ t in (0:ℝ)..r, (-1:ℝ)^p * (L p t * X p t)

-- ---- \ref{thm:resolution} Range condition for balance given a dense primitive range ----
-- > For smooth compactly supported $x$ we can take $v=x^{(p)}$. Thus the balance equation implies, in distributions on $(0,T)$,
-- > \frac1n\sum_i R_i^\conj\gamma_i=g,\qquad
-- proved by: Dynamics.balance_primitive
def balance_primitive : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (Q J : E →L[ℝ] E) (_dense : DenseRange Q)
    (B : Fin n → E →L[ℝ] E) (γ : Fin n → E) (g : E)
    (_balance : ∀ v, (∑ i, ⟪γ i,B i (J (Q v))⟫_ℝ) / (n:ℝ) = ⟪g,Q v⟫_ℝ),
    ∃ b, g = J.adjoint b

-- ---- \ref{thm:resolution} Boxcar contradiction given the target jump and backward primitive representation ----
-- > For the boxcar $K=\ind{-1\le \cdot\le0}$ and $m\ge1$, there are no such weights.
-- proved by: Dynamics.boxcar_impossible
def boxcar_impossible : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (Q J : E →L[ℝ] E) (_dense : DenseRange Q)
    (B : Fin n → E →L[ℝ] E) (g : E) (rep : E → ℝ → ℝ)
    (a f : ℝ → ℝ) {l t T h : ℝ} (_hlt : l < t) (_htt : t < T)
    (_hh : 0 < h) (_ha : a t ≠ 0) (_ca : ContinuousOn a (Icc l t))
    (_cf : ContinuousOn f (Icc l T))
    (_left : rep g =ᵐ[volume.restrict (Icc l t)] fun s => a s / h + f s)
    (_right : rep g =ᵐ[volume.restrict (Icc t T)] f)
    (_primitive : ∀ b, IntervalIntegrable (rep b) volume l T ∧
      rep (J.adjoint b) =ᵐ[volume.restrict (Icc l T)] fun s => ∫ u in s..T, rep b u),
    ¬ ∃ γ : Fin n → E, ∀ v, (∑ i, ⟪γ i,B i (J (Q v))⟫_ℝ) / (n:ℝ) = ⟪g,Q v⟫_ℝ

-- ---- \ref{thm:resolution} One row of a bounded triangular kernel ----
-- > by Cauchy--Schwarz, where $\mathcal V$ integrates from $0$ to $r$ with a uniformly bounded kernel.
-- proved by: Dynamics.triangular_row
def triangular_row : Prop :=
  ∀ (x k : ℝ → ℝ) {r B : ℝ} (_hr : 0 ≤ r) (_hb : 0 ≤ B)
    (_hx : IntervalIntegrable (fun s => x s ^ 2) volume 0 r)
    (_hk : ∀ s ∈ Icc 0 r, |k s| ≤ B),
    (∫ s in (0:ℝ)..r, k s * x s)^2 ≤ B^2*r*(∫ s in (0:ℝ)..r, x s ^ 2)

-- ---- \ref{thm:resolution} Energy bound for a given Volterra equation with bounded kernel ----
-- > by Cauchy--Schwarz, where $\mathcal V$ integrates from $0$ to $r$ with a uniformly bounded kernel.
-- proved by: Dynamics.triangular_energy
def triangular_energy : Prop :=
  ∀ (x y : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {T B : ℝ}
    (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (_hx : IntervalIntegrable (fun s => x s ^ 2) volume 0 T)
    (_hy : IntervalIntegrable (fun s => y s ^ 2) volume 0 T)
    (_hk : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 r, |K r s| ≤ B)
    (_rel : ∀ᵐ r ∂volume.restrict (Icc 0 T), y r = x r + ∫ s in (0:ℝ)..r, K r s * x s),
    (∫ s in (0:ℝ)..T, x s ^ 2) ≤ (2 * ∫ s in (0:ℝ)..T, y s ^ 2) *
      Real.exp (2*B^2*T*T)

-- ---- \ref{thm:resolution} Uniform recovery from a bounded triangular representation in L² ----
-- > (I+\mathcal V)x=\omega_0^{-1}\frac1n\sum_i a_i\bar V_i^{-1}R_i x
-- > \norm{(I+\mathcal V)x}_2^2\le C\inner{x}{Mx},
-- proved by: Dynamics.recovery
def recovery : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E →L[ℝ] E) (rep : E → ℝ → ℝ) (K : ℝ → ℝ → ℝ) {T B : ℝ}
    (_hT : 0 ≤ T) (_hB : 0 ≤ B)
    (_norm : ∀ x, ‖x‖^2 = ∫ s in (0:ℝ)..T, rep x s ^ 2)
    (_int : ∀ x, IntervalIntegrable (fun s => rep x s ^ 2) volume 0 T)
    (_hk : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 r, |K r s| ≤ B)
    (_rel : ∀ x, ∀ᵐ r ∂volume.restrict (Icc 0 T),
      rep (x + V x) r = rep x r + ∫ s in (0:ℝ)..r, K r s * rep x s),
    ∀ x, ‖x‖ ≤ Real.sqrt (2 * Real.exp (2*B^2*T*T)) * ‖x + V x‖

-- ---- \ref{thm:resolution} Bounded inverse given recovery and comparison inequalities ----
-- > This proves $M\ge cI$. Its range is closed and dense by self-adjointness.
-- proved by: Dynamics.pooled_inverse
def pooled_inverse : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M V : E →L[ℝ] E) {C L : ℝ} (_hc : 0 < C) (_hl : 0 < L)
    (_recover : ∀ x, ‖x‖ ≤ L * ‖x + V x‖)
    (_compare : ∀ x, ‖x + V x‖ ^ 2 ≤ C * ⟪M x,x⟫_ℝ),
    ∃ U : E ≃L[ℝ] E, (∀ x, U x = M x) ∧
      ∀ g, ‖U.symm g‖ ≤ (L^2 * C) * ‖g‖

-- ---- \ref{thm:resolution} Unique minimum and variance identity given an invertible pooled normal operator ----
-- > The weights $\gamma_i=\bar V_i^{-1}R_i M^{-1}g$ satisfy balance. Every other solution differs by weights orthogonal to these in the variance inner product by the homogeneous balance equation. The minimum variance is therefore $n^{-1}\inner{g}{M^{-1}g}$.
-- proved by: Dynamics.pooled_minimum
def pooled_minimum : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (_hn : 0 < n) (R : Fin n → E →L[ℝ] E) (S : Fin n → E ≃L[ℝ] E)
    (_symm : ∀ i x y, ⟪S i x,y⟫_ℝ = ⟪S i y,x⟫_ℝ)
    (_pos : ∀ i x, x ≠ 0 → 0 < ⟪S i x,x⟫_ℝ)
    (M : E ≃L[ℝ] E)
    (_normal : ∀ x y, ⟪M x,y⟫_ℝ =
      (∑ i, ⟪(S i).symm (R i x),R i y⟫_ℝ) / (n:ℝ))
    (g : E),
    let γ := fun i => (S i).symm (R i (M.symm g))
    let var := fun w : Fin n → E => (∑ i, ⟪S i (w i),w i⟫_ℝ) / (n:ℝ)^2
    (∀ y, (∑ i, ⟪γ i,R i y⟫_ℝ) / (n:ℝ) = ⟪g,y⟫_ℝ) ∧
    var γ = ⟪g,M.symm g⟫_ℝ / (n:ℝ) ∧
    ∀ w : Fin n → E, (∀ y, (∑ i, ⟪w i,R i y⟫_ℝ) / (n:ℝ) = ⟪g,y⟫_ℝ) →
      var w = var γ + var (w - γ) ∧ var γ ≤ var w ∧ (var w = var γ ↔ w = γ)

-- ---- \ref{thm:resolution} Exact quadratic expansion for a given diagonal decomposition ----
-- > M^{-1}=D_0^{-1}-D_0^{-1}HD_0^{-1}+D_0^{-1}HM^{-1}HD_0^{-1}.
-- proved by: Dynamics.diagonal_expansion
def diagonal_expansion : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D M : E ≃L[ℝ] E) (H : E →L[ℝ] E)
    (_decomp : ∀ x, M x = D x + H x)
    (_symm : ∀ x y, ⟪M x,y⟫_ℝ = ⟪M y,x⟫_ℝ) (g : E),
    let y := D.symm g
    ⟪g,M.symm g⟫_ℝ = ⟪g,y⟫_ℝ - ⟪H y,y⟫_ℝ + ⟪H y,M.symm (H y)⟫_ℝ

-- ---- \ref{thm:resolution} Error bound given inverse, bilinear and kernel estimates ----
-- > The last two terms contribute $O(\norm{g}_1^2)$ to the quadratic form because $\norm{HD_0^{-1}g}_\infty\le C\norm{g}_1$.
-- proved by: Dynamics.diagonal_error
def diagonal_error : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D M : E ≃L[ℝ] E) (H : E →L[ℝ] E)
    (_decomp : ∀ x, M x = D x + H x)
    (_symm : ∀ x y, ⟪M x,y⟫_ℝ = ⟪M y,x⟫_ℝ) (g : E) {L B r : ℝ} (_hl : 0 ≤ L)
    (_inv : ∀ x, ‖M.symm x‖ ≤ L * ‖x‖)
    (_bilin : |⟪H (D.symm g),D.symm g⟫_ℝ| ≤ B * r^2)
    (_kernel : ‖H (D.symm g)‖ ≤ B * r),
    |⟪g,M.symm g⟫_ℝ - ⟪g,D.symm g⟫_ℝ| ≤ (B + L*B^2)*r^2

-- ---- \ref{thm:resolution} Window rescaling for a given derivative profile ----
-- > Here $\norm{w^{(j)}}_b=h^{-1-j+1/b}\norm{K^{(j)}}_b$ for $b=1,2$.
-- proved by: Dynamics.scale_window
def scale_window : Prop :=
  ∀ (k c : ℝ → ℝ) (m : ℕ) (t : ℝ) {h : ℝ} (_hh : 0 < h),
    h^(2*m+1) * (∫ r in t-h..t, c r * (k ((r-t)/h) / h^(m+1))^2) =
    ∫ u in (-1:ℝ)..0, c (t + h*u) * k u ^ 2

-- ---- \ref{thm:resolution} Freezing a locally Lipschitz reciprocal information rate ----
-- > where the last step uses Lipschitz continuity on the window.
-- proved by: Dynamics.freeze_information
def freeze_information : Prop :=
  ∀ (k c : ℝ → ℝ) (t : ℝ) {h L : ℝ} (_hh : 0 < h) (_hl : 0 ≤ L)
    (_lip : ∀ x ∈ Icc (t-h) t, |c x - c t| ≤ L * |x-t|)
    (_ik : IntervalIntegrable (fun u => k u ^ 2) volume (-1) 0)
    (_ic : IntervalIntegrable (fun u => c (t+h*u) * k u ^ 2) volume (-1) 0),
    |(∫ u in (-1:ℝ)..0, c (t+h*u) * k u ^ 2) - c t * (∫ u in (-1:ℝ)..0, k u ^ 2)| ≤
      L*h * (∫ u in (-1:ℝ)..0, k u ^ 2)

-- ---- \ref{thm:resolution} Relative variance error given an absolute remainder bound for the leading integral ----
-- > \frac{\norm{K^{(m)}}_{L_2(-1,0)}^2}{n\,\bar\iota_m(t)\,h^{2m+1}}\{1+O(h)\}.
-- proved by: Dynamics.taper_law
def taper_law : Prop :=
  ∀ (k c : ℝ → ℝ) (m : ℕ) (t : ℝ) {h L A v : ℝ} {n : ℕ}
    (_hn : 0 < n) (_hh : 0 < h) (_hl : 0 ≤ L)
    (_lip : ∀ x ∈ Icc (t-h) t, |c x - c t| ≤ L * |x-t|)
    (_ik : IntervalIntegrable (fun u => k u ^ 2) volume (-1) 0)
    (_ic : IntervalIntegrable (fun u => c (t+h*u) * k u ^ 2) volume (-1) 0)
    (_err : |n*v - (∫ r in t-h..t, c r * (k ((r-t)/h) / h^(m+1))^2)| ≤ A / h^(2*m))
    (_pos : 0 < c t * (∫ u in (-1:ℝ)..0, k u ^ 2)),
    let I := ∫ u in (-1:ℝ)..0, k u ^ 2
    ∃ δ : ℝ, v = c t * I / (n * h^(2*m+1)) * (1+δ) ∧
      |δ| ≤ (A + L*I) / (c t * I) * h

-- ---- \ref{thm:resolution} Unique optimum and relative variance error after the channel reduction and kernel bounds ----
-- > For $K\in W_0^{m,2}(-1,0)$, there is a unique minimizer. Its variance as $h\downarrow0$ is
-- > \frac{\norm{K^{(m)}}_{L_2(-1,0)}^2}{n\,\bar\iota_m(t)\,h^{2m+1}}\{1+O(h)\}.
-- proved by: Dynamics.tapered_minimum
def tapered_minimum : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (_hn : 0 < n)
    (R : Fin n → E →L[ℝ] E) (S : Fin n → E ≃L[ℝ] E)
    (_symm : ∀ i x y, ⟪S i x,y⟫_ℝ = ⟪S i y,x⟫_ℝ)
    (_pos : ∀ i x, x ≠ 0 → 0 < ⟪S i x,x⟫_ℝ)
    (D : E ≃L[ℝ] E) (H V : E →L[ℝ] E)
    (_normal : ∀ x y, ⟪D x + H x,y⟫_ℝ =
      (∑ i, ⟪(S i).symm (R i x),R i y⟫_ℝ) / (n:ℝ))
    {C L : ℝ} (_hc : 0 < C) (_hl : 0 < L)
    (_recover : ∀ x, ‖x‖ ≤ L * ‖x + V x‖)
    (_compare : ∀ x, ‖x + V x‖ ^ 2 ≤ C * ⟪D x + H x,x⟫_ℝ)
    (g w e : E) (_split : g = w + e) (k c : ℝ → ℝ) (m : ℕ) (t : ℝ)
    {h B A F : ℝ} (_hh : 0 < h) (_hf : 0 ≤ F)
    (_bilin : |⟪H (D.symm g),D.symm g⟫_ℝ| ≤ B * (1 / h^m)^2)
    (_kernel : ‖H (D.symm g)‖ ≤ B * (1 / h^m))
    (_lower : |⟪w,D.symm e⟫_ℝ| + |⟪e,D.symm w⟫_ℝ| + |⟪e,D.symm e⟫_ℝ| ≤ A / h^(2*m))
    (_leading : ⟪w,D.symm w⟫_ℝ = ∫ r in t-h..t, c r * (k ((r-t)/h) / h^(m+1))^2)
    (_lip : ∀ x ∈ Icc (t-h) t, |c x - c t| ≤ F * |x-t|)
    (_ik : IntervalIntegrable (fun u => k u ^ 2) volume (-1) 0)
    (_ic : IntervalIntegrable (fun u => c (t+h*u) * k u ^ 2) volume (-1) 0)
    (_positive : 0 < c t * (∫ u in (-1:ℝ)..0, k u ^ 2)),
    let I := ∫ u in (-1:ℝ)..0, k u ^ 2
    let feasible := fun γ : Fin n → E => ∀ y, (∑ i, ⟪γ i,R i y⟫_ℝ) / (n:ℝ) = ⟪g,y⟫_ℝ
    let var := fun γ : Fin n → E => (∑ i, ⟪S i (γ i),γ i⟫_ℝ) / (n:ℝ)^2
    ∃ γ, feasible γ ∧ (∀ u, feasible u → var γ ≤ var u ∧ (var u = var γ ↔ u = γ)) ∧
      ∃ δ : ℝ, var γ = c t * I / (n * h^(2*m+1)) * (1+δ) ∧
        |δ| ≤ (B + (L^2*C)*B^2 + A + F*I) / (c t * I) * h

-- ---- \ref{prop:seir-coercivity} Uniform equivalence on the three kernel coefficients in any equivalent norm ----
-- > The uniform kernel bound of \Cref{ass:cross-fitting}(ii) is equivalent to the existence of $c>0$ such that on each fold, for every $\vartheta\in\Theta^+$,
-- > \lambda_{\min}(\barP_f X^\top X)\ge c,
-- > \inf_{b\in\R^2}\barP_f|y-Xb|^2\ge c.
-- proved by: Dynamics.policy_separation
def policy_separation : Prop :=
  ∀ {ι B : Type*} {Y : ι → Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (X : ∀ i, B →ₗ[ℝ] Y i) (y : ∀ i, Y i) (N : B → ℝ → ℝ)
    {l u M : ℝ} (_hl : 0 < l) (_hu : 0 < u) (_hm : 0 ≤ M)
    (_lower : ∀ b a, l * (‖b‖ + |a|) ≤ N b a)
    (_upper : ∀ b a, N b a ≤ u * (‖b‖ + |a|))
    (_cap : ∀ i, ‖y i‖ ≤ M),
    (∃ c : ℝ, 0 < c ∧ ∀ i b (a : ℝ), c * (N b a)^2 ≤ ‖X i b + a • y i‖^2) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ i, (∀ b, c * ‖b‖^2 ≤ ‖X i b‖^2) ∧
      ∀ b, c ≤ ‖y i - X i b‖^2)

-- ---- \ref{prop:seir-coercivity} Separate bounds for the baseline and policy given the joint norm bound ----
-- > A uniform lower bound on $\barP_f|Xb+ya|^2$ therefore implies \eqref{eq:policy-var} by taking $a=0$ and $a=-1$ in turn.
-- proved by: Dynamics.grid_necessary
def grid_necessary : Prop :=
  ∀ {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (X : B →ₗ[ℝ] Y) (y : Y) {c : ℝ} (_hc : 0 < c)
    (_co : ∀ (b : B) (a : ℝ), c*(‖b‖+|a|) ≤ ‖X b + a • y‖),
    (∀ b, c*‖b‖ ≤ ‖X b‖) ∧ (∀ b, c ≤ ‖y - X b‖)

-- ---- \ref{prop:seir-coercivity} Joint norm bound given baseline coercivity and policy separation ----
-- > \ge c(|b+ab_*|^2+a^2).
-- > This suffices since $|b|\le|b+ab_*|+|a|\,|b_*|$.
-- proved by: Dynamics.grid_coercivity
def grid_coercivity : Prop :=
  ∀ {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (X : B →ₗ[ℝ] Y) (y : Y) {c M : ℝ}
    (_hc : 0 < c) (_hy : ‖y‖ ≤ M)
    (_baseline : ∀ b, c*‖b‖ ≤ ‖X b‖) (_policy : ∀ b, c ≤ ‖y - X b‖),
    ∀ (b : B) (a : ℝ), c^2*(‖b‖ + |a|) ≤ (2*c+M)*‖X b + a • y‖

-- ---- \ref{prop:seir-coercivity} Pointwise source existence for a finite whitened stack by the null-space test ----
-- > Conversely, if it vanishes there, $\mathcal A_{\vartheta,f}u\mapsto\dot\psi_{\vartheta,z}(u)$ is a well-defined linear functional on a finite-dimensional range. In the inner product $\barP_f x^\top V^{-1}y$ with diagonal $V$ it has a representer in that range, say $\mathcal A_{\vartheta,f}u^\star$. Hence $V^{-1}\mathcal A_{\vartheta,f}u^\star$ gives the required source weights.
-- proved by: Dynamics.finite_source
def finite_source : Prop :=
  ∀ {U E : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : U →ₗ[ℝ] E) (l : U →ₗ[ℝ] ℝ),
    (∃ v, ∀ u, l u = ⟪T v,T u⟫_ℝ) ↔ (∀ u, T u = 0 → l u = 0)

-- ---- \ref{prop:seir-coercivity} Deterministic source criterion with explicit fold normalization and inverse variances ----
-- > For deterministic prediction derivatives and quadratic dispersion $\chi_{i,k}(w)=V_{i,k}w^2/2$ with $V_{i,k}>0$, a source solving the balance identity on that fold exists for a given target exactly when $\dot\psi_{\vartheta,z}$ vanishes on $\ker \mathcal A_{\vartheta,f}$, where $\mathcal A_{\vartheta,f}$ stacks the fold's prediction derivatives.
-- proved by: Dynamics.source_weights
def source_weights : Prop :=
  ∀ {U ι : Type*} [AddCommGroup U] [Module ℝ U] [Fintype ι]
    (A : ι → U →ₗ[ℝ] ℝ) (V : ι → ℝ) (l : U →ₗ[ℝ] ℝ)
    {N : ℝ} (_hN : 0 < N) (_hV : ∀ i, 0 < V i),
    (∃ v, ∀ u, l u = (∑ i, (A i v / V i) * A i u) / N) ↔
      ∀ u, (∀ i, A i u = 0) → l u = 0

-- ---- \ref{app:implementation} Width difference for a common critical value and two standard errors ----
-- > We use the larger of empirical and model standard errors for the one-step and targeted interval widths.
-- proved by: Dynamics.maximum_width
def maximum_width : Prop :=
  ∀ (k emp model : ℝ),
    k * max emp model - k * emp = k * max 0 (model-emp)

end OdeReader

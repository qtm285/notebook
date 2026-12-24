import MixSobInv
import MixSobAnalytic
import SomeBounds.Analysis.HolomorphicFunctionalCalculus

/-!
# `\ref{lem:mixed-sobolev-properties}`, Part 2, step 6b: `φ ∘ f`

**Cited premise.** `WirthHFC` is the holomorphic functional calculus in a commutative unital
complex Banach algebra, in its Gelfand form: if `g` is holomorphic on an open set `U` containing
the spectrum of `a`, there is `b` with `χ(b) = g(χ(a))` for every character `χ`. The print
cites Wirth (2025), *Functional Analysis and Operator Theory*, Prop. 1.3.20, for it. The premise
is stated as a hypothesis, not as an axiom; the statement used is the standard
consequence `χ(g(a)) = g(χ(a))` of the Riesz–Dunford calculus.

**Proved here, not cited.** The extension of a real-analytic `φ` to a holomorphic function near
the range (`exists_holomorphic_extension`, step 6a).

`comp_mem`: if `φ` is real-analytic on an open neighbourhood of `f([0,1]^D)`, then `φ ∘ f`
agrees on the cube with an element of `H^s_mix([0,1]^D)`, so `mixNorm (φ ∘ f) < ∞`.
-/

open Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace SurvivalDynamics
namespace MixSob

/-- **Cited premise** (Wirth 2025, Prop. 1.3.20; the holomorphic functional calculus, Gelfand
form). In a commutative unital complex Banach algebra `A`, if `g` is holomorphic on an open `U`
containing the spectrum of `a`, some `b ∈ A` satisfies `χ b = g (χ a)` for every character `χ`. -/
def WirthHFC : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    (a : A) (U : Set ℂ) (g : ℂ → ℂ), IsOpen U → spectrum ℂ a ⊆ U → DifferentiableOn ℂ g U →
    ∃ b : A, ∀ χ : WeakDual.characterSpace ℂ A, χ b = g (χ a)

/-- Gelfand holomorphic functional calculus, proved in `SomeBounds.Analysis.HolomorphicFunctionalCalculus`. -/
theorem wirthHFC_proved : WirthHFC := HolomorphicFunctionalCalculus.gelfand_hfc

variable (s : ℝ) [hs : Fact (1 / 2 < s)] {D : ℕ}

-- ---- \ref{lem:mixed-sobolev-properties} ----
--> and if $\varphi$ is real-analytic on an open neighborhood of the compact range $f([0,1]^D)$, then $\varphi \comp f \in H_{\mathrm{mix}}^s([0,1]^D)$.
--> and holomorphic functional calculus \citep[Proposition~1.3.20]{wirth2025functional} yield $1/f \in H_{\mathrm{mix}}^s([0,1]^D)$ and $\varphi \comp f \in H_{\mathrm{mix}}^s([0,1]^D)$.
/-- Part 2, `φ ∘ f`: under the cited premise `WirthHFC`, if `φ` is real-analytic on an open
neighbourhood of `f([0,1]^D)`, then `φ ∘ f ∈ H^s_mix([0,1]^D)`. -/
theorem comp_mem (hW : WirthHFC) (f : Hmix s D) (φ : ℝ → ℝ)
    (hφ : ∃ V : Set ℝ, IsOpen V ∧ evalH s f '' cube D ⊆ V ∧ AnalyticOnNhd ℝ φ V) :
    (∃ g : Hmix s D, ∀ x ∈ cube D, evalH s g x = φ (evalH s f x)) ∧
      mixNorm s D (fun x => φ (evalH s f x)) < ⊤ := by
  obtain ⟨V, -, hKV, hφV⟩ := hφ
  obtain ⟨U, hU, hKU, G, hG, hGφ⟩ :=
    exists_holomorphic_extension (K := evalH s f '' cube D) fun t ht => hφV t (hKV ht)
  have hspec : spectrum ℂ (iota s D f) ⊆ U := by
    rw [spectrum_iota]
    rintro _ ⟨x, hx, rfl⟩
    exact hKU _ ⟨x, hx, rfl⟩
  obtain ⟨b, hb⟩ := hW (HAlg s D) (iota s D f) U G hU hspec hG
  obtain ⟨g, hg⟩ := exists_real_of_fn s D b
  have hval : ∀ x ∈ cube D, evalH s g x = φ (evalH s f x) := by
    intro x hx
    have h1 := hb (charPt s ⟨x, hx⟩)
    rw [charPt_apply, charPt_apply, iota_fn] at h1
    have h2 : G (evalH s f x : ℂ) = (φ (evalH s f x) : ℂ) := hGφ _ ⟨x, hx, rfl⟩
    rw [hg x hx, h1]
    exact (congrArg Complex.re h2).trans (Complex.ofReal_re _)
  exact ⟨⟨g, hval⟩, (mixNorm_lt_top_iff s _).mpr ⟨g, fun x hx => (hval x hx).symm⟩⟩

end MixSob
end SurvivalDynamics

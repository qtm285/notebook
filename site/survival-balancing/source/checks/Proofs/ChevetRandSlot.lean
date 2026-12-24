import ChevetCountable

/-!
# Pulling `\sup` outside `\E_U` (M1d, `\ref{lem:bellman-chevet}`)

The print draws a slot `U_i ∼ Q` independently for each person, so that
`⟨δ, Λ_{O_i}(h)⟩ = \E_{U_i}[F_δ(O_i, U_i)H_h(O_i, U_i)]`, and then "pulls `\sup` outside `\EU` by
Jensen's inequality".

* `randomize_slot`: for a countable bounded class `b_k : O × T → E`,
  `\E_O\sup_k‖∑_i(\E_Q b_k(O_i,·) - (P_i⊗Q)b_k)‖ ≤ \E\sup_k‖∑_i(b_k(z_i) - (P_i⊗Q)b_k)‖`,
  where people `O_i ∼ P_i` are independent and the right side has independent records
  `z_i = (O_i, U_i) ∼ P_i ⊗ Q`.

The right side is the form that `Zn_bound` controls, with records `(O, U)`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace SurvivalDynamics.Chevet
open BanachChevet

variable {n : ℕ} {O T E : Type*} [MeasurableSpace O] [MeasurableSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [MeasurableSpace O] [CompleteSpace E] in
/-- A coordinate of an iid sample has law `Q` (Banach-valued integrand). -/
theorem integral_coord_pi_E (Q : Measure T) [IsProbabilityMeasure Q] {F : T → E}
    (hF : StronglyMeasurable F) (i : Fin n) :
    ∫ u, F (u i) ∂(Measure.pi fun _ : Fin n => Q) = ∫ t, F t ∂Q := by
  have h := (measurePreserving_eval (fun _ : Fin n => Q) i).map_eq
  calc ∫ u, F (u i) ∂(Measure.pi fun _ : Fin n => Q)
      = ∫ t, F t ∂((Measure.pi fun _ : Fin n => Q).map (Function.eval i)) :=
        (integral_map (μ := Measure.pi fun _ : Fin n => Q) (φ := Function.eval i) (f := F)
          (measurable_pi_apply i).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ t, F t ∂Q := by rw [h]

-- ---- \ref{lem:bellman-chevet} (proof, random slot) ----
--> Symmetrizing across people and pulling $\sup$ outside $\EU$ by Jensen's inequality gives …
/-- **Random slot**: pulling `\sup_k` outside `\E_U`. -/
theorem randomize_slot (P : Fin n → Measure O) [∀ i, IsProbabilityMeasure (P i)] (Q : Measure T)
    [IsProbabilityMeasure Q] (b : ℕ → O × T → E) (hb : ∀ k, StronglyMeasurable (b k)) {B : ℝ}
    (hB : ∀ k z, ‖b k z‖ ≤ B) :
    ∫ o, ⨆ k, ‖∑ i, ((∫ t, b k (o i, t) ∂Q) - ∫ z, b k z ∂((P i).prod Q))‖
        ∂(Measure.pi P) ≤
      ∫ z, ⨆ k, ‖∑ i, (b k (z i) - ∫ z', b k z' ∂((P i).prod Q))‖
        ∂(Measure.pi fun i => (P i).prod Q) := by
  set c : ℕ → Fin n → E := fun k i => ∫ z, b k z ∂((P i).prod Q) with hc_def
  set πP := Measure.pi P
  set πQ := Measure.pi fun _ : Fin n => Q
  set G : (Fin n → O) × (Fin n → T) → ℝ :=
    fun ou => ⨆ k, ‖∑ i, (b k (ou.1 i, ou.2 i) - c k i)‖ with hG_def
  have hc : ∀ k i, ‖c k i‖ ≤ B := fun k i => by
    calc ‖c k i‖ ≤ B * (((P i).prod Q) Set.univ).toReal :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall (hB k))
      _ = B := by simp
  have hterm : ∀ k (ou : (Fin n → O) × (Fin n → T)),
      ‖∑ i, (b k (ou.1 i, ou.2 i) - c k i)‖ ≤ n * (2 * B) := fun k ou => by
    calc ‖∑ i, (b k (ou.1 i, ou.2 i) - c k i)‖ ≤ ∑ i, ‖b k (ou.1 i, ou.2 i) - c k i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, 2 * B := Finset.sum_le_sum fun i _ => by
          linarith [norm_sub_le (b k (ou.1 i, ou.2 i)) (c k i), hB k (ou.1 i, ou.2 i), hc k i]
      _ = n * (2 * B) := by simp
  have hbdd : ∀ ou : (Fin n → O) × (Fin n → T), BddAbove (Set.range fun k => ‖∑ i, (b k (ou.1 i, ou.2 i) - c k i)‖) :=
    fun ou => ⟨n * (2 * B), by rintro _ ⟨k, rfl⟩; exact hterm k ou⟩
  have hpair : ∀ i : Fin n, Measurable fun ou : (Fin n → O) × (Fin n → T) => (ou.1 i, ou.2 i) :=
    fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hGm : Measurable G := Measurable.iSup fun k =>
    measurable_norm_sum fun i => ((hb k).comp_measurable (hpair i)).sub stronglyMeasurable_const
  have hG0 : ∀ ou, 0 ≤ G ou := fun ou => (norm_nonneg _).trans (le_ciSup (hbdd ou) 0)
  have hGb : ∀ ou, G ou ≤ n * (2 * B) := fun ou => ciSup_le fun k => hterm k ou
  have hGi : Integrable G (πP.prod πQ) :=
    Integrable.of_bound hGm.aestronglyMeasurable (n * (2 * B))
      (Eventually.of_forall fun ou => by rw [Real.norm_of_nonneg (hG0 ou)]; exact hGb ou)
  -- for each fixed sample `o`, Jensen over the slots
  have hpt : ∀ o : Fin n → O,
      ⨆ k, ‖∑ i, ((∫ t, b k (o i, t) ∂Q) - c k i)‖ ≤ ∫ u, G (o, u) ∂πQ := fun o => by
    refine ciSup_le fun k => ?_
    have hsec : ∀ i, StronglyMeasurable (fun t : T => b k (o i, t)) := fun i =>
      (hb k).comp_measurable (measurable_const.prodMk measurable_id)
    have hint : ∀ i, Integrable (fun u : Fin n → T => b k (o i, u i) - c k i) πQ := fun i =>
      (Integrable.of_bound ((hsec i).comp_measurable (measurable_pi_apply i)).aestronglyMeasurable
        B (Eventually.of_forall fun u => hB k _)).sub (integrable_const _)
    have e : ∑ i, ((∫ t, b k (o i, t) ∂Q) - c k i) = ∫ u, ∑ i, (b k (o i, u i) - c k i) ∂πQ := by
      rw [integral_finsetSum _ fun i _ => hint i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub ((hint i).add (integrable_const (c k i)) |>.congr
          (Eventually.of_forall fun u => by simp)) (integrable_const _),
        integral_coord_pi_E Q (hsec i) i]
      simp
    have hsecG : Integrable (fun u => G (o, u)) πQ :=
      Integrable.of_bound (hGm.comp measurable_prodMk_left).aestronglyMeasurable (n * (2 * B))
        (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (hG0 _)]; exact hGb _)
    rw [e]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_finsetSum _ fun i _ => hint i).norm hsecG fun u => ?_)
    exact le_ciSup (hbdd (o, u)) k
  have he := measurePreserving_arrowProdEquivProdArrow O T (Fin n) (fun i => P i) (fun _ => Q)
  calc ∫ o, ⨆ k, ‖∑ i, ((∫ t, b k (o i, t) ∂Q) - c k i)‖ ∂πP
      ≤ ∫ o, ∫ u, G (o, u) ∂πQ ∂πP :=
        integral_mono_of_nonneg (Eventually.of_forall fun o => Real.iSup_nonneg fun k => norm_nonneg _)
          hGi.integral_prod_left (Eventually.of_forall hpt)
    _ = ∫ ou, G ou ∂(πP.prod πQ) := (integral_prod G hGi).symm
    _ = ∫ z, G (MeasurableEquiv.arrowProdEquivProdArrow O T (Fin n) z)
          ∂(Measure.pi fun i => (P i).prod Q) := (he.integral_comp' G).symm
    _ = ∫ z, ⨆ k, ‖∑ i, (b k (z i) - c k i)‖ ∂(Measure.pi fun i => (P i).prod Q) := rfl

end SurvivalDynamics.Chevet

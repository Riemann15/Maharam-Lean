import Maharam.Selection

open scoped BigOperators

namespace Maharam

private theorem heavy_choices_card_le_two {J : Type*} [DecidableEq J]
    (P : Finset J) (W : J → Finset ℕ) (I : Finset ℕ) (hI : 0 < I.card)
    (hW : (P : Set J).PairwiseDisjoint W) :
    (P.filter (fun j => I.card ≤ 2 * (I ∩ W j).card)).card ≤ 2 := by
  let H := P.filter (fun j => I.card ≤ 2 * (I ∩ W j).card)
  have hdis : (H : Set J).PairwiseDisjoint (fun j => I ∩ W j) := by
    intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.disjoint_left.mp
      (hW (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 hjk))
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx').2
  have hcard : (H.biUnion (fun j => I ∩ W j)).card ≤ I.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxj).1
  have hsum : H.card * I.card ≤ 2 * (H.biUnion (fun j => I ∩ W j)).card := by
    rw [Finset.card_biUnion hdis, Finset.mul_sum]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := H) (f := fun _ => I.card)
        (g := fun j => 2 * (I ∩ W j).card)
        (fun j hj => (Finset.mem_filter.mp hj).2))
  exact Nat.le_of_mul_le_mul_right
    (hsum.trans (Nat.mul_le_mul_left 2 hcard)) hI

/-- Weighted averaging for mutually disjoint coordinate bundles. A nonempty mark
set can meet at most two bundles in at least half of its marks. -/
theorem exists_choice_with_small_heavy_cost {A J : Type*} [DecidableEq J]
    (F : Finset A) (I : A → Finset ℕ) (w : A → ℝ)
    (P : Finset J) (W : J → Finset ℕ) (hP : P.Nonempty)
    (hI : ∀ a ∈ F, 0 < (I a).card) (hw : ∀ a ∈ F, 0 ≤ w a)
    (hW : (P : Set J).PairwiseDisjoint W) :
    ∃ j ∈ P, (∑ a ∈ F.filter (fun a => (I a).card ≤ 2 * (I a ∩ W j).card), w a)
      ≤ 2 * (∑ a ∈ F, w a) / (P.card : ℝ) := by
  classical
  let hit (j : J) (a : A) : Prop := (I a).card ≤ 2 * (I a ∩ W j).card
  let cost (j : J) : ℝ := ∑ a ∈ F.filter (hit j), w a
  have hdouble : (∑ j ∈ P, cost j) ≤ 2 * ∑ a ∈ F, w a := by
    dsimp only [cost]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    rw [← Finset.sum_filter (fun j => hit j a), Finset.sum_const, nsmul_eq_mul]
    have hc : ((P.filter (fun j => hit j a)).card : ℝ) ≤ 2 := by
      exact_mod_cast heavy_choices_card_le_two P W (I a) (hI a ha) hW
    exact mul_le_mul_of_nonneg_right hc (hw a ha)
  by_contra! h
  have hp : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  have hlt := Finset.sum_lt_sum_of_nonempty hP (fun j hj => h j hj)
  change (∑ _j ∈ P, 2 * (∑ a ∈ F, w a) / (P.card : ℝ)) < ∑ j ∈ P, cost j at hlt
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm (P.card : ℝ), div_mul_cancel₀ _ hp.ne'] at hlt
  exact (not_lt_of_ge hdouble) hlt

/-- Bundles built from distinct columns of a disjoint array of gaps are disjoint. -/
theorem disjoint_gap_bundles {R J : Type*} [DecidableEq J]
    (rows : Finset R) (gap : R → J → Finset ℕ)
    (hgap : ∀ r ∈ rows, ∀ s ∈ rows, ∀ j k : J, j ≠ k → Disjoint (gap r j) (gap s k)) :
    Pairwise (fun j k => Disjoint (rows.biUnion (fun r => gap r j))
      (rows.biUnion (fun r => gap r k))) := by
  intro j k hjk
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp (hgap r hr s hs j k hjk) hxr hxs

#print axioms exists_choice_with_small_heavy_cost

end Maharam

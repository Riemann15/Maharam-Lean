import Maharam
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Lattice.Fold

open scoped BigOperators

namespace Maharam

variable {B ι : Type*} [BooleanAlgebra B]

/-- An indexed family of nonnegative weighted elements, with a finite cover of the top. -/
structure CoverFamily (B ι : Type*) [BooleanAlgebra B] where
  element : ι → B
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  covers_top : ∃ F : Finset ι, F.sup element = ⊤

namespace CoverFamily

variable (C : CoverFamily B ι)

def cost (F : Finset ι) : ℝ := ∑ i ∈ F, C.weight i

def coveringCosts (a : B) : Set ℝ :=
  {r | ∃ F : Finset ι, a ≤ F.sup C.element ∧ C.cost F = r}

theorem cost_nonneg (F : Finset ι) : 0 ≤ C.cost F :=
  Finset.sum_nonneg (fun i _ => C.weight_nonneg i)

private theorem costs_nonempty (a : B) : (C.coveringCosts a).Nonempty := by
  obtain ⟨F, hF⟩ := C.covers_top
  exact ⟨C.cost F, F, hF ▸ le_top, rfl⟩

private theorem costs_bddBelow (a : B) : BddBelow (C.coveringCosts a) :=
  ⟨0, fun _ ⟨F, _, hF⟩ => hF ▸ C.cost_nonneg F⟩

noncomputable def coverInf (a : B) : ℝ := sInf (C.coveringCosts a)

theorem coverInf_le_cost {a : B} {F : Finset ι} (hF : a ≤ F.sup C.element) :
    C.coverInf a ≤ C.cost F :=
  csInf_le (C.costs_bddBelow a) ⟨F, hF, rfl⟩

theorem le_coverInf {a : B} {r : ℝ}
    (h : ∀ F : Finset ι, a ≤ F.sup C.element → r ≤ C.cost F) :
    r ≤ C.coverInf a :=
  le_csInf (C.costs_nonempty a) (fun _ ⟨F, hF, heq⟩ => heq ▸ h F hF)

theorem exists_cost_lt {a : B} {r : ℝ} (hr : C.coverInf a < r) :
    ∃ F : Finset ι, a ≤ F.sup C.element ∧ C.cost F < r := by
  obtain ⟨_, ⟨F, hF, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (C.costs_nonempty a) hr
  exact ⟨F, hF, hlt⟩

private theorem cost_union_le [DecidableEq ι] (F G : Finset ι) : C.cost (F ∪ G) ≤ C.cost F + C.cost G := by
  have heq : C.cost (F ∪ G) + C.cost (F ∩ G) = C.cost F + C.cost G :=
    Finset.sum_union_inter
  rw [← heq]
  exact le_add_of_nonneg_right (C.cost_nonneg (F ∩ G))

/-- The weighted finite-cover infimum of Section 3 is a submeasure. -/
noncomputable def toSubmeasure : Submeasure B where
  mass := C.coverInf
  mass_bot := by
    apply le_antisymm
    · simpa [cost] using C.coverInf_le_cost (F := ∅) (a := ⊥) bot_le
    · exact C.le_coverInf (fun F _ => C.cost_nonneg F)
  monotone_mass := by
    intro a b hab
    exact C.le_coverInf (fun F hF => C.coverInf_le_cost (hab.trans hF))
  mass_sup_le := by
    classical
    intro a b
    by_contra h
    have hlt := lt_of_not_ge h
    let ε := (C.coverInf (a ⊔ b) - (C.coverInf a + C.coverInf b)) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨F, hF, hcostF⟩ := C.exists_cost_lt (lt_add_of_pos_right (C.coverInf a) hε)
    obtain ⟨G, hG, hcostG⟩ := C.exists_cost_lt (lt_add_of_pos_right (C.coverInf b) hε)
    have hcover : a ⊔ b ≤ (F ∪ G).sup C.element := by
      rw [Finset.sup_union]
      exact sup_le_sup hF hG
    have hbound := (C.coverInf_le_cost hcover).trans (C.cost_union_le F G)
    have hcost := add_lt_add hcostF hcostG
    linarith [show 2 * ε = C.coverInf (a ⊔ b) - (C.coverInf a + C.coverInf b) by
      dsimp [ε]
      ring]

end CoverFamily

/-- The forbidden-coordinate intersection in the definition of Dₖ. -/
def avoids (I : Finset ℕ) (τ : CoordinateSpace) : Set CoordinateSpace :=
  {x | ∀ n ∈ I, x n ≠ τ n}

theorem avoids_subset_of_marks_subset {I J : Finset ℕ} (τ : CoordinateSpace)
    (hJI : J ⊆ I) : avoids I τ ⊆ avoids J τ :=
  fun _ hx n hn => hx n (hJI hn)

theorem mem_avoids_iff_of_agree {I : Finset ℕ} (τ : CoordinateSpace) {x y : CoordinateSpace}
    (h : ∀ n ∈ I, x n = y n) : x ∈ avoids I τ ↔ y ∈ avoids I τ := by
  constructor
  · intro hx n hn
    rw [← h n hn]
    exact hx n hn
  · intro hy n hn
    rw [h n hn]
    exact hy n hn

/-- The Dₖ weight, with budget N(k) and exponent α(k) supplied as parameters. -/
noncomputable def farahWeight (k N : ℕ) (α : ℝ) (I : Finset ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k * ((N : ℝ) / (I.card : ℝ)) ^ α

/-- The weight identity in Lemma 3.1, for a nonempty retained set of marks. -/
theorem farahWeight_restrict (k N : ℕ) (α : ℝ) {I J : Finset ℕ}
    (hI : 0 < I.card) (hJ : 0 < J.card) :
    farahWeight k N α J =
      farahWeight k N α I * ((I.card : ℝ) / (J.card : ℝ)) ^ α := by
  have hi : (I.card : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  have hj : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hratio : (N : ℝ) / (J.card : ℝ) =
      ((N : ℝ) / (I.card : ℝ)) * ((I.card : ℝ) / (J.card : ℝ)) := by
    field_simp
  unfold farahWeight
  rw [hratio, Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_assoc]

/-- The parameters of the marked weighted class Dₖ from Section 3. -/
def InFarahClass (N : ℕ) (I : Finset ℕ) : Prop :=
  0 < I.card ∧ I.card ≤ N

/-- Retaining the marks in J gives the enlarged set and exact weight in Lemma 3.1. -/
theorem farah_restrict (k N : ℕ) (α : ℝ) {I J : Finset ℕ} (τ : CoordinateSpace)
    (hI : InFarahClass N I) (hJ : (I ∩ J).Nonempty) :
    InFarahClass N (I ∩ J) ∧
      avoids I τ ⊆ avoids (I ∩ J) τ ∧
      (∀ x y : CoordinateSpace, (∀ n ∈ J, x n = y n) →
        (x ∈ avoids (I ∩ J) τ ↔ y ∈ avoids (I ∩ J) τ)) ∧
      farahWeight k N α (I ∩ J) =
        farahWeight k N α I * ((I.card : ℝ) / ((I ∩ J).card : ℝ)) ^ α := by
  have hpos : 0 < (I ∩ J).card := Finset.card_pos.mpr hJ
  refine ⟨⟨hpos, (Finset.card_le_card Finset.inter_subset_left).trans hI.2⟩,
    avoids_subset_of_marks_subset τ Finset.inter_subset_left, ?_,
    farahWeight_restrict k N α hI.1 hpos⟩
  intro x y hagree
  exact mem_avoids_iff_of_agree τ (fun n hn => hagree n (Finset.mem_inter.mp hn).2)

/-- A mark set and a coordinate exclusion function with admissible mark cardinality. -/
abbrev FarahIndex (N : ℕ) :=
  {p : Finset ℕ × CoordinateSpace // InFarahClass N p.1}

/-- The fixed-scale Dₖ family, regarded as subsets of Talagrand's coordinate space. -/
noncomputable def farahFamily (k N : ℕ) (α : ℝ) (hN : 1 ≤ N) :
    CoverFamily (Set CoordinateSpace) (FarahIndex N) where
  element := fun i => avoids i.val.1 i.val.2
  weight := fun i => farahWeight k N α i.val.1
  weight_nonneg := fun _ => mul_nonneg (pow_nonneg (inv_nonneg.mpr (by norm_num)) _)
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  covers_top := by
    classical
    let zero : CoordinateSpace := fun n => ⟨0, pow_pos (by decide) (n + 1)⟩
    let one : CoordinateSpace := Function.update zero 0 ⟨1, by decide⟩
    have hmark : InFarahClass N {0} := by simpa [InFarahClass] using hN
    let i : FarahIndex N := ⟨({0}, zero), hmark⟩
    let j : FarahIndex N := ⟨({0}, one), hmark⟩
    refine ⟨{i, j}, top_le_iff.mp ?_⟩
    intro x _
    rw [Finset.sup_insert, Finset.sup_singleton]
    change x ∈ avoids {0} zero ∪ avoids {0} one
    by_cases hx : x 0 = zero 0
    · right
      intro n hn
      have hn0 : n = 0 := Finset.mem_singleton.mp hn
      subst n
      rw [hx]
      simp [zero, one]
    · left
      intro n hn
      have hn0 : n = 0 := Finset.mem_singleton.mp hn
      subst n
      exact hx

/-- Distinct marked coordinates let one point escape every set in the family.
This is the final combinatorial step in the lower-bound argument of Proposition 3.2. -/
theorem exists_point_outside_of_distinct_marks {A : Type*}
    (I : A → Finset ℕ) (τ : A → CoordinateSpace)
    (chooseMark : A → ℕ) (hinj : Function.Injective chooseMark)
    (hmem : ∀ a, chooseMark a ∈ I a) :
    ∃ x : CoordinateSpace, ∀ a, x ∉ avoids (I a) (τ a) := by
  classical
  let x : CoordinateSpace := fun n =>
    if h : ∃ a, chooseMark a = n then τ (Classical.choose h) n
    else ⟨0, pow_pos (by decide) (n + 1)⟩
  refine ⟨x, ?_⟩
  intro a ha
  apply ha (chooseMark a) (hmem a)
  have hex : ∃ b, chooseMark b = chooseMark a := ⟨a, rfl⟩
  have heq : Classical.choose hex = a := hinj (Classical.choose_spec hex)
  simp only [x, dif_pos hex, heq]

/-- The cumulative count at each scale suffices to rule out a finite cover. -/
theorem exists_point_outside_of_cumulative_counts {A : Type*} [Fintype A]
    (scale : A → ℕ) (I : A → Finset ℕ) (τ : A → CoordinateSpace)
    (hcount : ∀ a, (Finset.univ.filter (fun b => scale b ≤ scale a)).card ≤ (I a).card) :
    ∃ x : CoordinateSpace, ∀ a, x ∉ avoids (I a) (τ a) := by
  classical
  have hHall (s : Finset A) : s.card ≤ (s.biUnion I).card := by
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s scale hs
      have hsub : s ⊆ Finset.univ.filter (fun b => scale b ≤ scale a) :=
        fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmax b hb⟩
      exact (Finset.card_le_card hsub).trans
        ((hcount a).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem I ha)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' I).mp hHall
  exact exists_point_outside_of_distinct_marks I τ f hf hmem

/-- A finite-coverage obstruction for graded weighted families.
A small total cost bounds the cumulative number of sets at every scale. -/
theorem exists_point_outside_of_low_cost {A : Type*} [Fintype A]
    (scale : A → ℕ) (I : A → Finset ℕ) (τ : A → CoordinateSpace)
    (w : A → ℝ) (base : ℕ → ℝ) (L : ℝ)
    (hbase : Antitone base) (hpos : ∀ k, 0 < base k)
    (hw : ∀ a, base (scale a) ≤ w a)
    (hsize : ∀ a, w a < L → L ≤ ((I a).card : ℝ) * base (scale a))
    (hcost : ∑ a, w a < L) :
    ∃ x : CoordinateSpace, ∀ a, x ∉ avoids (I a) (τ a) := by
  classical
  have hnonneg (a : A) : 0 ≤ w a := (hpos (scale a)).le.trans (hw a)
  apply exists_point_outside_of_cumulative_counts scale I τ
  intro a
  let F := Finset.univ.filter (fun b => scale b ≤ scale a)
  have hsmall : w a < L := (Finset.single_le_sum (fun b _ => hnonneg b)
    (Finset.mem_univ a)).trans_lt hcost
  have hlower : (F.card : ℝ) * base (scale a) ≤ ∑ b ∈ F, w b := by
    simpa using (Finset.sum_le_sum (s := F) (f := fun _ => base (scale a))
      (g := w) (fun b hb => (hbase (Finset.mem_filter.mp hb).2).trans (hw b)))
  have hupper : ∑ b ∈ F, w b ≤ ∑ b, w b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun b _ _ => hnonneg b)
  have hcard : (F.card : ℝ) ≤ ((I a).card : ℝ) :=
    le_of_lt ((mul_lt_mul_right (hpos (scale a))).mp
      ((hlower.trans_lt (hupper.trans_lt hcost)).trans_le (hsize a hsmall)))
  exact_mod_cast hcard

/-- The weighted cover obstruction from Proposition 3.2, with a budget inequality
stated using the reciprocal dyadic base. -/
theorem farah_low_cost_cannot_cover {A : Type*} [Fintype A]
    (scale : A → ℕ) (I : A → Finset ℕ) (τ : A → CoordinateSpace)
    (N : ℕ → ℕ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hI : ∀ a, InFarahClass (N (scale a)) (I a))
    (hN : ∀ k, let M := 32 / ((2 : ℝ)⁻¹ ^ k)
      M * M ^ (α k)⁻¹ ≤ (N k : ℝ))
    (hcost : ∑ a, farahWeight (scale a) (N (scale a)) (α (scale a)) (I a) < 32) :
    ∃ x : CoordinateSpace, ∀ a, x ∉ avoids (I a) (τ a) := by
  let base (k : ℕ) := (2 : ℝ)⁻¹ ^ k
  have hbasePos (k : ℕ) : 0 < base k := pow_pos (by norm_num) _
  refine exists_point_outside_of_low_cost scale I τ _ base 32 ?_ hbasePos ?_ ?_ hcost
  · exact pow_right_anti₀ (by norm_num) (by norm_num)
  · intro a
    have hc : 0 < ((I a).card : ℝ) := by exact_mod_cast (hI a).1
    have hcard : ((I a).card : ℝ) ≤ (N (scale a) : ℝ) := by exact_mod_cast (hI a).2
    have hp := Real.one_le_rpow ((one_le_div hc).mpr hcard) (hα (scale a)).le
    exact le_mul_of_one_le_right (hbasePos _).le hp
  · intro a ha
    let k := scale a
    let c : ℝ := (I a).card
    let M := 32 / base k
    have hc : 0 < c := by
      dsimp [c]
      exact_mod_cast (hI a).1
    have hM : 0 < M := div_pos (by norm_num) (hbasePos k)
    have hratio : 0 ≤ (N k : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
    have hpow : ((N k : ℝ) / c) ^ (α k) < M := by
      apply (lt_div_iff₀ (hbasePos k)).mpr
      simpa [farahWeight, k, c, base, mul_comm] using ha
    have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hratio _) hpow (inv_pos.mpr (hα k))
    rw [← Real.rpow_mul hratio, mul_inv_cancel₀ (hα k).ne', Real.rpow_one] at hroot
    have hprod : (N k : ℝ) < M ^ (α k)⁻¹ * c := (div_lt_iff₀ hc).mp hroot
    have hcompare : M ≤ c := le_of_lt
      ((mul_lt_mul_left (Real.rpow_pos_of_pos hM _)).mp (by
        rw [mul_comm _ M]
        exact (hN k).trans_lt hprod))
    exact (div_le_iff₀ (hbasePos k)).mp hcompare

/-- The union of all weighted classes, retaining the scale as part of the index. -/
noncomputable def farahUnion (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) :
    CoverFamily (Set CoordinateSpace) ((k : ℕ) × FarahIndex (N k)) where
  element := fun i => (farahFamily i.1 (N i.1) (α i.1) (hN i.1)).element i.2
  weight := fun i => (farahFamily i.1 (N i.1) (α i.1) (hN i.1)).weight i.2
  weight_nonneg := fun i => (farahFamily i.1 (N i.1) (α i.1) (hN i.1)).weight_nonneg i.2
  covers_top := by
    obtain ⟨F, hF⟩ := (farahFamily 0 (N 0) (α 0) (hN 0)).covers_top
    let e : FarahIndex (N 0) ↪ ((k : ℕ) × FarahIndex (N k)) :=
      ⟨fun x => ⟨0, x⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
    exact ⟨F.map e, by rw [Finset.sup_map]; exact hF⟩

/-- The full-space mass bound from Proposition 3.2 for the combined cover infimum. -/
theorem farahUnion_coverInf_top_ge (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (hα : ∀ k, 0 < α k)
    (hbudget : ∀ k, let M := 32 / ((2 : ℝ)⁻¹ ^ k)
      M * M ^ (α k)⁻¹ ≤ (N k : ℝ)) :
    32 ≤ (farahUnion N α hN).coverInf ⊤ := by
  classical
  apply (farahUnion N α hN).le_coverInf
  intro F hF
  by_contra h
  have hcost : ∑ a : F, farahWeight a.val.1 (N a.val.1) (α a.val.1) a.val.2.val.1 < 32 := by
    change ∑ a : F, (farahUnion N α hN).weight a.val < 32
    rw [Finset.sum_coe_sort]
    exact lt_of_not_ge h
  obtain ⟨x, hx⟩ := farah_low_cost_cannot_cover (fun a : F => a.val.1)
    (fun a => a.val.2.val.1) (fun a => a.val.2.val.2) N α hα
    (fun a => a.val.2.property) hbudget hcost
  have hmiss : F.sup (farahUnion N α hN).element ≤ {y | y ≠ x} := by
    apply Finset.sup_le_iff.mpr
    intro a ha y hy heq
    subst y
    exact hx ⟨a, ha⟩ hy
  exact (hmiss (hF (Set.mem_univ x))) rfl

/-- Admissible budgets exist for any exponent sequence; choose them pointwise. -/
theorem exists_farah_budgets (α : ℕ → ℝ) :
    ∃ N : ℕ → ℕ, (∀ k, 1 ≤ N k) ∧
      ∀ k, let M := 32 / ((2 : ℝ)⁻¹ ^ k)
        M * M ^ (α k)⁻¹ ≤ (N k : ℝ) := by
  have h (k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧
      let M := 32 / ((2 : ℝ)⁻¹ ^ k)
      M * M ^ (α k)⁻¹ ≤ (n : ℝ) := by
    let M : ℝ := 32 / ((2 : ℝ)⁻¹ ^ k)
    obtain ⟨n, hn⟩ := exists_nat_gt (M * M ^ (α k)⁻¹)
    have hincrease : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hn.le.trans hincrease⟩
  choose N hN using h
  exact ⟨N, fun k => (hN k).1, fun k => (hN k).2⟩

#print axioms CoverFamily.toSubmeasure
#print axioms farahFamily
#print axioms farah_restrict
#print axioms farahUnion_coverInf_top_ge

end Maharam

import Maharam.Clopen

open TopologicalSpace Filter
open scoped BigOperators

namespace Maharam

/-- Replace the first m coordinates of z by those of x. -/
def replacePrefix (m : ℕ) (x z : CoordinateSpace) : CoordinateSpace :=
  fun i => if i < m then x i else z i

theorem continuous_replacePrefix (m : ℕ) (x : CoordinateSpace) :
    Continuous (replacePrefix m x) := by
  apply continuous_pi
  intro i
  by_cases hi : i < m
  · simpa [replacePrefix, hi] using (continuous_const :
      Continuous (fun _ : CoordinateSpace => x i))
  · simpa [replacePrefix, hi] using (continuous_apply i :
      Continuous (fun z : CoordinateSpace => z i))

def prefixPreimage (m : ℕ) (x : CoordinateSpace) (C : Clopens CoordinateSpace) :
    Clopens CoordinateSpace :=
  ⟨replacePrefix m x ⁻¹' (C : Set CoordinateSpace),
    C.isClopen.preimage (continuous_replacePrefix m x)⟩

def DependsOnPrefix (n : ℕ) (C : Clopens CoordinateSpace) : Prop :=
  ∀ x y : CoordinateSpace, (∀ i < n, x i = y i) → (x ∈ C ↔ y ∈ C)

/-- Farah thinness in Definition 3.4. The pulled-back hole has mass at least one. -/
def MeasureThin (ν : Submeasure (Clopens CoordinateSpace)) (m n : ℕ)
    (X : Clopens CoordinateSpace) : Prop :=
  ∀ x : CoordinateSpace, ∃ C : Clopens CoordinateSpace,
    DependsOnPrefix n C ∧ (C : Set CoordinateSpace) ⊆ cylinder m x ∧
    Disjoint C X ∧ 1 ≤ ν.mass (prefixPreimage m x C)

def MarkThin (ν : Submeasure (Clopens CoordinateSpace)) (I : Finset ℕ)
    (X : Clopens CoordinateSpace) : Prop :=
  ∀ m ∈ I, ∀ n ∈ I, m < n → MeasureThin ν m n X

theorem MeasureThin.mono_upper_rank {ν : Submeasure (Clopens CoordinateSpace)}
    {m n n' : ℕ} {X : Clopens CoordinateSpace}
    (h : MeasureThin ν m n X) (hn : n ≤ n') : MeasureThin ν m n' X := by
  intro x
  obtain ⟨C, hr, hc, hd, hw⟩ := h x
  exact ⟨C, fun u v he => hr u v (fun i hi => he i (hi.trans_le hn)), hc, hd, hw⟩

theorem MarkThin.mono_marks {ν : Submeasure (Clopens CoordinateSpace)}
    {I J : Finset ℕ} {X : Clopens CoordinateSpace}
    (h : MarkThin ν I X) (hJI : J ⊆ I) : MarkThin ν J X :=
  fun m hm n hn hmn => h m (hJI hm) n (hJI hn) hmn

structure MarkedClopen where
  carrier : Clopens CoordinateSpace
  marks : Finset ℕ
  weight : ℝ
  nonneg : 0 ≤ weight

/-- The additional class at level k, measured using the next-level submeasure. -/
def thinClass (M : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ)
    (ν : Submeasure (Clopens CoordinateSpace)) : Set MarkedClopen :=
  {X | InFarahClass (M k) X.marks ∧ MarkThin ν X.marks X.carrier ∧
    X.weight = farahWeight k (M k) (α k) X.marks}

variable {B ι κ : Type*} [BooleanAlgebra B]

theorem CoverFamily.coverInf_le_of_embedding (C : CoverFamily B ι) (D : CoverFamily B κ)
    (e : ι ↪ κ) (he : ∀ i, D.element (e i) = C.element i)
    (hw : ∀ i, D.weight (e i) = C.weight i) (a : B) :
    D.coverInf a ≤ C.coverInf a := by
  apply C.le_coverInf
  intro F hF
  have hcover : a ≤ (F.map e).sup D.element := by
    rw [Finset.sup_map, show D.element ∘ e = C.element from funext he]
    exact hF
  simpa only [CoverFamily.cost, Finset.sum_map, Function.comp_apply, hw] using
    D.coverInf_le_cost hcover

section Construction

variable {A : Type*}

/-- The base class D stays available at every stage. -/
def extendCovers (base : CoverFamily (Clopens CoordinateSpace) A)
    (S : Set MarkedClopen) :
    CoverFamily (Clopens CoordinateSpace) (A ⊕ S) where
  element := Sum.elim base.element (fun X => X.val.carrier)
  weight := Sum.elim base.weight (fun X => X.val.weight)
  weight_nonneg := by
    intro i
    exact match i with
      | .inl a => base.weight_nonneg a
      | .inr X => X.val.nonneg
  covers_top := by
    obtain ⟨F, hF⟩ := base.covers_top
    exact ⟨F.map ⟨Sum.inl, Sum.inl_injective⟩, by rw [Finset.sup_map]; exact hF⟩

theorem extendCovers_le_base (base : CoverFamily (Clopens CoordinateSpace) A)
    (S : Set MarkedClopen) (a : Clopens CoordinateSpace) :
    (extendCovers base S).coverInf a ≤ base.coverInf a :=
  base.coverInf_le_of_embedding (extendCovers base S)
    ⟨Sum.inl, Sum.inl_injective⟩ (fun _ => rfl) (fun _ => rfl) a

theorem extendCovers_antitone (base : CoverFamily (Clopens CoordinateSpace) A)
    {S T : Set MarkedClopen} (h : S ⊆ T) (a : Clopens CoordinateSpace) :
    (extendCovers base T).coverInf a ≤ (extendCovers base S).coverInf a := by
  let e : S ↪ T := ⟨fun x => ⟨x.val, h x.property⟩, fun _ _ g =>
    Subtype.ext (congrArg (fun z : T => z.val) g)⟩
  exact (extendCovers base S).coverInf_le_of_embedding (extendCovers base T)
    ((Function.Embedding.refl A).sumMap e)
    (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl) a

variable (base : CoverFamily (Clopens CoordinateSpace) A) (M : ℕ → ℕ) (α : ℕ → ℝ)

/-- Additional finite-stage classes indexed by remaining depth d = p - k. -/
noncomputable def finiteExtras : ℕ → ℕ → Set MarkedClopen
  | 0, _ => ∅
  | d + 1, k =>
    let S := finiteExtras d (k + 1)
    S ∪ thinClass M α k (extendCovers base S).toSubmeasure

noncomputable def finiteStage (k p : ℕ) :=
  extendCovers base (finiteExtras base M α (p - k) k)

theorem extendCovers_empty_eq (a : Clopens CoordinateSpace) :
    (extendCovers base ∅).coverInf a = base.coverInf a := by
  apply le_antisymm (extendCovers_le_base base ∅ a)
  let e : A ⊕ (∅ : Set MarkedClopen) ↪ A :=
    ⟨Sum.elim id (fun x => False.elim x.property), fun x y h => by
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl h
        | inr y => exact False.elim y.property
      | inr x => exact False.elim x.property⟩
  exact (extendCovers base ∅).coverInf_le_of_embedding base e
    (fun i => by cases i with | inl _ => rfl | inr i => exact False.elim i.property)
    (fun i => by cases i with | inl _ => rfl | inr i => exact False.elim i.property) a

theorem finiteStage_diagonal (p : ℕ) (a : Clopens CoordinateSpace) :
    (finiteStage base M α p p).coverInf a = base.coverInf a := by
  unfold finiteStage
  rw [Nat.sub_self, finiteExtras]
  exact extendCovers_empty_eq base a

theorem finiteStage_le_next (k p : ℕ) (hkp : k < p) (a : Clopens CoordinateSpace) :
    (finiteStage base M α k p).coverInf a ≤ (finiteStage base M α (k + 1) p).coverInf a := by
  have hdepth : p - k = (p - (k + 1)) + 1 := by omega
  unfold finiteStage
  rw [hdepth, finiteExtras]
  exact extendCovers_antitone base (fun _ h => Or.inl h) a

/-- The individual stage class, with the irrelevant indices p ≤ k set empty. -/
noncomputable def stageLevel (k p : ℕ) : Set MarkedClopen :=
  if k < p then thinClass M α k (finiteStage base M α (k + 1) p).toSubmeasure else ∅

/-- Eventual membership along a filter, used with a free ultrafilter in Section 4. -/
def limitLevel (U : Filter ℕ) (k : ℕ) : Set MarkedClopen :=
  {X | ∀ᶠ p in U, X ∈ stageLevel base M α k p}

def limitExtras (U : Filter ℕ) (k : ℕ) : Set MarkedClopen :=
  {X | ∃ l ≥ k, X ∈ limitLevel base M α U l}

noncomputable def limitStage (U : Filter ℕ) (k : ℕ) :=
  extendCovers base (limitExtras base M α U k)

theorem limitStage_le_base (U : Filter ℕ) (k : ℕ) (a : Clopens CoordinateSpace) :
    (limitStage base M α U k).coverInf a ≤ base.coverInf a :=
  extendCovers_le_base base _ a

theorem limitStage_le_next (U : Filter ℕ) (k : ℕ) (a : Clopens CoordinateSpace) :
    (limitStage base M α U k).coverInf a ≤ (limitStage base M α U (k + 1)).coverInf a := by
  have h : limitExtras base M α U (k + 1) ⊆ limitExtras base M α U k := by
    rintro X ⟨l, hl, h⟩
    exact ⟨l, (Nat.le_succ k).trans hl, h⟩
  exact extendCovers_antitone base h a

theorem stageLevel_subset_finiteExtras {k l p : ℕ} (hkl : k ≤ l) :
    stageLevel base M α l p ⊆ finiteExtras base M α (p - k) k := by
  intro X hX
  by_cases hlp : l < p
  · have aux (d j : ℕ) (hj : l = j + d) :
        X ∈ finiteExtras base M α (p - j) j := by
      induction d generalizing j with
      | zero =>
        have hjl : j = l := by omega
        subst j
        have he : p - l = (p - (l + 1)) + 1 := by omega
        rw [he, finiteExtras]
        exact Or.inr (by simpa only [stageLevel, if_pos hlp, finiteStage] using hX)
      | succ d ih =>
        have he : p - j = (p - (j + 1)) + 1 := by omega
        rw [he, finiteExtras]
        exact Or.inl (ih (j + 1) (by omega))
    exact aux (l - k) k (by omega)
  · simp [stageLevel, hlp] at hX

/-- Every finite limit cover gives an eventual upper bound at the finite stages. -/
theorem eventually_finiteStage_le_cover_cost (U : Filter ℕ)
    (k : ℕ) (a : Clopens CoordinateSpace)
    (F : Finset (A ⊕ limitExtras base M α U k))
    (hF : a ≤ F.sup (limitStage base M α U k).element) :
    ∀ᶠ p in U, (finiteStage base M α k p).coverInf a ≤
      (limitStage base M α U k).cost F := by
  classical
  let S := limitExtras base M α U k
  let good (i : A ⊕ S) (p : ℕ) : Prop :=
    i.elim (fun _ => True) (fun X => X.val ∈ finiteExtras base M α (p - k) k)
  have hgood (i : A ⊕ S) : ∀ᶠ p in U, good i p := by
    cases i with
    | inl _ => exact Eventually.of_forall (fun _ => trivial)
    | inr X =>
      obtain ⟨l, hl, he⟩ := X.property
      exact he.mono (fun _ hp => stageLevel_subset_finiteExtras base M α hl hp)
  have hFgood : ∀ᶠ p in U, ∀ i ∈ F, good i p :=
    (eventually_all_finset F).mpr (fun i _ => hgood i)
  refine hFgood.mono ?_
  intro p hp
  let T := finiteExtras base M α (p - k) k
  let promote (i : A ⊕ S) (hi : good i p) : A ⊕ T :=
    match i with
    | .inl x => .inl x
    | .inr x => .inr ⟨x.val, hi⟩
  let e : (↥F) ↪ (A ⊕ T) := ⟨fun i => promote i.val (hp i.val i.property), by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    apply Subtype.ext
    cases x <;> cases y <;> simp_all [promote]
    exact Subtype.ext he⟩
  have he (i : ↥F) : (extendCovers base T).element (e i) =
      (extendCovers base S).element i.val := by
    rcases i with ⟨i, _⟩
    cases i <;> rfl
  have hw (i : ↥F) : (extendCovers base T).weight (e i) =
      (extendCovers base S).weight i.val := by
    rcases i with ⟨i, _⟩
    cases i <;> rfl
  have hcover : a ≤ (F.attach.map e).sup (extendCovers base T).element := by
    rw [Finset.sup_map, show (extendCovers base T).element ∘ e =
      (fun i : ↥F => (extendCovers base S).element i.val) from funext he, Finset.sup_attach]
    exact hF
  have hcost : (extendCovers base T).cost (F.attach.map e) =
      (extendCovers base S).cost F := by
    simp only [CoverFamily.cost, Finset.sum_map, Function.comp_apply, hw, Finset.sum_attach]
    rfl
  exact (CoverFamily.coverInf_le_cost _ hcover).trans_eq hcost

/-- Lemma 6.1. A strict bound at the limit holds eventually at finite stages. -/
theorem eventually_finiteStage_lt_of_limitStage_lt (U : Filter ℕ)
    (k : ℕ) (a : Clopens CoordinateSpace) (b : ℝ)
    (hb : (limitStage base M α U k).coverInf a < b) :
    ∀ᶠ p in U, (finiteStage base M α k p).coverInf a < b := by
  obtain ⟨F, hF, hcost⟩ := (limitStage base M α U k).exists_cost_lt hb
  exact (eventually_finiteStage_le_cover_cost base M α U k a F hF).mono
    (fun _ hp => hp.trans_lt hcost)

/-- A lower bound common to the finite stages passes to the limit class. -/
theorem le_limitStage_of_eventually_le (U : Filter ℕ) [NeBot U]
    (k : ℕ) (a : Clopens CoordinateSpace) (b : ℝ)
    (hb : ∀ᶠ p in U, b ≤ (finiteStage base M α k p).coverInf a) :
    b ≤ (limitStage base M α U k).coverInf a := by
  apply CoverFamily.le_coverInf
  intro F hF
  obtain ⟨p, hbp, hp⟩ := (hb.and
    (eventually_finiteStage_le_cover_cost base M α U k a F hF)).exists
  exact hbp.trans hp

theorem limitStage_mass_le_weight (U : Filter ℕ) {k l : ℕ} (hkl : k ≤ l)
    {X : MarkedClopen} (hX : X ∈ limitLevel base M α U l) :
    (limitStage base M α U k).toSubmeasure.mass X.carrier ≤ X.weight := by
  let i : A ⊕ limitExtras base M α U k := .inr ⟨X, ⟨l, hkl, hX⟩⟩
  have h := (limitStage base M α U k).coverInf_le_cost (a := X.carrier)
    (F := {i}) (by rw [Finset.sup_singleton]; exact le_rfl)
  simpa only [CoverFamily.cost, Finset.sum_singleton] using h

end Construction

theorem recursive_diagonal_top_ge (N M : ℕ → ℕ) (α : ℕ → ℝ)
    (hN : ∀ k, 1 ≤ N k) (hα : ∀ k, 0 < α k)
    (hbudget : ∀ k, let R := 32 / ((2 : ℝ)⁻¹ ^ k)
      R * R ^ (α k)⁻¹ ≤ (N k : ℝ)) (p : ℕ) :
    32 ≤ (finiteStage (clopenFarahUnion N α hN) M α p p).coverInf ⊤ := by
  rw [finiteStage_diagonal]
  exact clopenFarahUnion_top_ge N α hN hα hbudget

/-- Reduces the counterexample on the product clopens to the two analytic estimates
for the Section 4 construction. -/
theorem counterexample_of_recursive_estimates
    (N M : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (U : Filter ℕ) [NeBot U]
    (hfinite : ∀ᶠ p in U,
      16 ≤ (finiteStage (clopenFarahUnion N α hN) M α 1 p).coverInf ⊤)
    (hexh : (limitStage (clopenFarahUnion N α hN) M α U 1).toSubmeasure.Exhaustive) :
    ∃ ν : Submeasure (Clopens CoordinateSpace), 0 < ν.mass ⊤ ∧ ν.Exhaustive ∧
      ¬ ∃ μ : FiniteMeasure (Clopens CoordinateSpace),
        ν.AbsolutelyContinuous μ.toSubmeasure := by
  have hb := le_limitStage_of_eventually_le (clopenFarahUnion N α hN) M α U 1 ⊤ 16 hfinite
  exact exists_clopen_counterexample_of_exhaustive_dominated N α hN _
    (lt_of_lt_of_le (by norm_num) hb) hexh
    (limitStage_le_base (clopenFarahUnion N α hN) M α U 1)

#print axioms finiteStage_le_next
#print axioms limitStage_le_base
#print axioms eventually_finiteStage_lt_of_limitStage_lt
#print axioms le_limitStage_of_eventually_le
#print axioms counterexample_of_recursive_estimates

end Maharam

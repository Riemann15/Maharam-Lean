import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Mathlib.Topology.Sets.Closeds

open TopologicalSpace

namespace Maharam

variable (B : Type*) [BooleanAlgebra B]

structure Submeasure where
  mass : B → ℝ
  mass_bot : mass ⊥ = 0
  monotone_mass : Monotone mass
  mass_sup_le : ∀ a b, mass (a ⊔ b) ≤ mass a + mass b

structure FiniteMeasure extends Submeasure B where
  mass_sup_eq : ∀ a b, Disjoint a b → mass (a ⊔ b) = mass a + mass b

variable {B}

def Submeasure.Exhaustive (ν : Submeasure B) : Prop :=
  ∀ a : ℕ → B, Pairwise (fun i j => Disjoint (a i) (a j)) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ν.mass (a n) < ε

def Submeasure.UniformlyExhaustive (ν : Submeasure B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ a : Fin n → B,
    Pairwise (fun i j => Disjoint (a i) (a j)) →
      ∃ i, ν.mass (a i) < ε

def Submeasure.AbsolutelyContinuous (ν μ : Submeasure B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a, μ.mass a < δ → ν.mass a < ε

private def prefixSup (a : ℕ → B) : ℕ → B
  | 0 => ⊥
  | n + 1 => prefixSup a n ⊔ a n

private theorem disjoint_prefixSup (a : ℕ → B) {k n : ℕ}
    (h : ∀ i < n, Disjoint (a i) (a k)) :
    Disjoint (prefixSup a n) (a k) := by
  induction n with
  | zero => exact disjoint_bot_left
  | succ n ih =>
    change Disjoint (prefixSup a n ⊔ a n) (a k)
    exact disjoint_sup_left.mpr
      ⟨ih (fun i hi => h i (Nat.lt.step hi)), h n (Nat.lt_succ_self n)⟩

private theorem lower_bound_prefixSup (μ : FiniteMeasure B) (a : ℕ → B) (ε : ℝ)
    {n : ℕ} (hdis : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (a i) (a j))
    (hlower : ∀ i < n, ε ≤ μ.toSubmeasure.mass (a i)) :
    (n : ℝ) * ε ≤ μ.toSubmeasure.mass (prefixSup a n) := by
  induction n with
  | zero => simp [prefixSup, μ.toSubmeasure.mass_bot]
  | succ n ih =>
    have hn : n < n + 1 := Nat.lt_succ_self n
    have hd := disjoint_prefixSup a (k := n) (n := n)
      (fun i hi => hdis i (Nat.lt.step hi) n hn (Nat.ne_of_lt hi))
    have hprev := ih
      (fun i hi j hj hij => hdis i (Nat.lt.step hi) j (Nat.lt.step hj) hij)
      (fun i hi => hlower i (Nat.lt.step hi))
    rw [prefixSup, μ.mass_sup_eq _ _ hd, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add hprev (hlower n hn)

theorem FiniteMeasure.uniformlyExhaustive (μ : FiniteMeasure B) :
    μ.toSubmeasure.UniformlyExhaustive := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (μ.toSubmeasure.mass ⊤ / ε)
  refine ⟨n, ?_⟩
  intro a ha
  by_contra h
  let extend (i : ℕ) : B := if hi : i < n then a ⟨i, hi⟩ else ⊥
  have hdis (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (hij : i ≠ j) :
      Disjoint (extend i) (extend j) := by
    simpa only [extend, dif_pos hi, dif_pos hj] using
      (ha (show (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ from fun e => hij (congrArg Fin.val e)))
  have hlower (i : ℕ) (hi : i < n) : ε ≤ μ.toSubmeasure.mass (extend i) := by
    simpa only [extend, dif_pos hi] using (le_of_not_gt (fun hsmall => h ⟨⟨i, hi⟩, hsmall⟩))
  have hbound := lower_bound_prefixSup μ extend ε hdis hlower
  have htop := μ.toSubmeasure.monotone_mass
    (show prefixSup extend n ≤ (⊤ : B) from le_top)
  exact (not_lt_of_ge (hbound.trans htop)) ((div_lt_iff₀ hε).mp hn)

theorem Submeasure.uniformlyExhaustive_of_absolutelyContinuous
    {ν μ : Submeasure B} (h : ν.AbsolutelyContinuous μ)
    (hμ : μ.UniformlyExhaustive) : ν.UniformlyExhaustive := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := h ε hε
  obtain ⟨n, hn⟩ := hμ δ hδ
  refine ⟨n, ?_⟩
  intro a ha
  obtain ⟨i, hi⟩ := hn a ha
  exact ⟨i, hsmall (a i) hi⟩

theorem Submeasure.no_controlling_measure {ν : Submeasure B}
    (hν : ¬ ν.UniformlyExhaustive) :
    ¬ ∃ μ : FiniteMeasure B, ν.AbsolutelyContinuous μ.toSubmeasure := by
  rintro ⟨μ, hμ⟩
  exact hν (Submeasure.uniformlyExhaustive_of_absolutelyContinuous hμ μ.uniformlyExhaustive)

/-- Talagrand's product, with coordinate 1 indexed by 0. -/
abbrev CoordinateSpace := (k : ℕ) → Fin (2 ^ (k + 1))

/-- The rank-n cylinder containing x, specified by its first n coordinates. -/
def cylinder (n : ℕ) (x : CoordinateSpace) : Set CoordinateSpace :=
  {y | ∀ k < n, y k = x k}

theorem cylinder_subset {m n : ℕ} (hmn : m ≤ n) (x : CoordinateSpace) :
    cylinder n x ⊆ cylinder m x :=
  fun _ hy k hk => hy k (lt_of_lt_of_le hk hmn)

theorem disjoint_cylinders_of_ne {m n k : ℕ} {x y : CoordinateSpace}
    (hm : k < m) (hn : k < n) (hxy : x k ≠ y k) :
    Disjoint (cylinder m x) (cylinder n y) := by
  refine Set.disjoint_left.mpr ?_
  intro z hz₁ hz₂
  exact hxy ((hz₁ k hm).symm.trans (hz₂ k hn))

/-- Thinness between ranks, as used in Roberts' construction. -/
def Thin (m n : ℕ) (X : Set CoordinateSpace) : Prop :=
  ∀ x : CoordinateSpace, ∃ y ∈ cylinder m x, Disjoint (cylinder n y) X

theorem Thin.mono_ranks {m' m n n' : ℕ} {X : Set CoordinateSpace}
    (h : Thin m n X) (hm : m' ≤ m) (hn : n ≤ n') : Thin m' n' X := by
  intro x
  obtain ⟨y, hy, hdis⟩ := h x
  exact ⟨y, cylinder_subset hm x hy, hdis.mono_left (cylinder_subset hn y)⟩

theorem Thin.mono_set {m n : ℕ} {X Y : Set CoordinateSpace}
    (h : Thin m n X) (hYX : Y ⊆ X) : Thin m n Y := by
  intro x
  obtain ⟨y, hy, hdis⟩ := h x
  exact ⟨y, hy, hdis.mono_right hYX⟩

theorem Thin.union_of_consecutive_ranks {m n p : ℕ} {X Y : Set CoordinateSpace}
    (hmn : m ≤ n) (hnp : n ≤ p) (hX : Thin m n X) (hY : Thin n p Y) :
    Thin m p (X ∪ Y) := by
  intro x
  obtain ⟨y, hy, hyX⟩ := hX x
  obtain ⟨z, hz, hzY⟩ := hY y
  have hzm : z ∈ cylinder m x := fun k hk =>
    (hz k (lt_of_lt_of_le hk hmn)).trans (hy k hk)
  have hrefine : cylinder p z ⊆ cylinder n y := fun _ hw k hk =>
    (hw k (lt_of_lt_of_le hk hnp)).trans (hz k hk)
  exact ⟨z, hzm, disjoint_sup_right.mpr ⟨hyX.mono_left hrefine, hzY⟩⟩

theorem thin_coordinate_fiber (k : ℕ) {value other : Fin (2 ^ (k + 1))}
    (hne : other ≠ value) :
    Thin k (k + 1) {x : CoordinateSpace | x k = value} := by
  intro x
  let y := Function.update x k other
  refine ⟨y, ?_, Set.disjoint_left.mpr ?_⟩
  · intro j hj
    exact Function.update_of_ne (Nat.ne_of_lt hj) other x
  · intro z hz hval
    have hzk : z k = other := by
      simpa [y] using hz k (Nat.lt_succ_self k)
    exact hne (hzk.symm.trans hval)

/-- The existence and non-uniform exhaustivity portion of Talagrand's Theorem 1.1. -/
def CantorCounterexample : Prop :=
  ∃ ν : Submeasure (Clopens (ℕ → Bool)),
    ν.mass ⊤ ≠ 0 ∧ ν.Exhaustive ∧ ¬ ν.UniformlyExhaustive

theorem no_controlling_measure_of_cantorCounterexample (h : CantorCounterexample) :
    ∃ ν : Submeasure (Clopens (ℕ → Bool)),
      ν.mass ⊤ ≠ 0 ∧ ν.Exhaustive ∧
        ¬ ∃ μ : FiniteMeasure (Clopens (ℕ → Bool)),
          ν.AbsolutelyContinuous μ.toSubmeasure := by
  obtain ⟨ν, hν, hexh, hnonuniform⟩ := h
  exact ⟨ν, hν, hexh, Submeasure.no_controlling_measure hnonuniform⟩

#print axioms Thin.union_of_consecutive_ranks
#print axioms no_controlling_measure_of_cantorCounterexample

end Maharam

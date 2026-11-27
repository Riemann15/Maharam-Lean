import Maharam.Recursive

open TopologicalSpace

namespace Maharam

/-- A set whose membership is determined by finitely many initial coordinates is clopen. -/
theorem isClopen_of_prefix_invariant (r : ℕ) (S : Set CoordinateSpace)
    (hS : ∀ x y : CoordinateSpace, (∀ i < r, x i = y i) → (x ∈ S ↔ y ∈ S)) :
    IsClopen S := by
  have open_of_invariant (T : Set CoordinateSpace)
      (hT : ∀ x y : CoordinateSpace, (∀ i < r, x i = y i) → (x ∈ T ↔ y ∈ T)) :
      IsOpen T := by
    have heq : T = ⋃ x : T, cylinder r x.val := by
      ext y
      simp only [Set.mem_iUnion]
      exact ⟨fun hy => ⟨⟨y, hy⟩, fun _ _ => rfl⟩,
        fun ⟨x, hx⟩ => (hT y x.val hx).mpr x.property⟩
    rw [heq]
    exact isOpen_iUnion (fun x => (isClopen_cylinder r x.val).isOpen)
  exact ⟨⟨open_of_invariant Sᶜ (fun x y h => not_congr (hS x y h))⟩,
    open_of_invariant S hS⟩

/-- The union of all rank-r cylinders meeting S. -/
def saturatePrefix (r : ℕ) (S : Set CoordinateSpace) : Clopens CoordinateSpace :=
  ⟨{x | ∃ y ∈ S, x ∈ cylinder r y}, isClopen_of_prefix_invariant r _ (by
    intro x y h
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, fun i hi => (h i hi).symm.trans (hx i hi)⟩
    · rintro ⟨z, hz, hy⟩
      exact ⟨z, hz, fun i hi => (h i hi).trans (hy i hi)⟩)⟩

theorem MeasureThin.restrict_interval {ν : Submeasure (Clopens CoordinateSpace)}
    {m₀ m n n₀ : ℕ} {X : Clopens CoordinateSpace}
    (h : MeasureThin ν m n X) (hm : m₀ ≤ m) (hn : n ≤ n₀) (hmn : m ≤ n)
    (a : CoordinateSpace) :
    MeasureThin ν m n (saturatePrefix n₀ (prefixPreimage m₀ a X)) := by
  intro x
  let y := replacePrefix m₀ a x
  obtain ⟨C, hr, _, hd, hw⟩ := h y
  let D : Clopens CoordinateSpace :=
    ⟨cylinder m x, isClopen_cylinder m x⟩ ⊓ prefixPreimage m y C
  have hD : DependsOnPrefix n D := by
    intro u v huv
    change (u ∈ cylinder m x ∧ replacePrefix m y u ∈ C) ↔
      (v ∈ cylinder m x ∧ replacePrefix m y v ∈ C)
    have hcyl : u ∈ cylinder m x ↔ v ∈ cylinder m x := by
      constructor
      · exact fun hu i hi => (huv i (hi.trans_le hmn)).symm.trans (hu i hi)
      · exact fun hv i hi => (huv i (hi.trans_le hmn)).trans (hv i hi)
    exact and_congr hcyl (hr _ _ (fun i hi => by
      by_cases him : i < m <;> simp [replacePrefix, him, huv i hi]))
  have hpre : prefixPreimage m x D = prefixPreimage m y C := by
    apply Clopens.ext
    ext z
    change (replacePrefix m x z ∈ cylinder m x ∧
      replacePrefix m y (replacePrefix m x z) ∈ C) ↔ replacePrefix m y z ∈ C
    have hfix : replacePrefix m x z ∈ cylinder m x :=
      fun i hi => by simp [replacePrefix, hi]
    have he : replacePrefix m y (replacePrefix m x z) = replacePrefix m y z := by
      funext i
      by_cases hi : i < m <;> simp [replacePrefix, hi]
    simp [hfix, he]
  refine ⟨D, hD, fun _ hz => hz.1, ?_, hpre.symm ▸ hw⟩
  apply Clopens.coe_disjoint.mp
  apply Set.disjoint_left.mpr
  intro z hz hz'
  change ∃ t ∈ prefixPreimage m₀ a X, z ∈ cylinder n₀ t at hz'
  obtain ⟨t, htX, hzt⟩ := hz'
  have ht : t ∈ D := (hD z t (fun i hi => hzt i (hi.trans_le hn))).mp hz
  have htC : replacePrefix m y t ∈ C := ht.2
  have htfix : t ∈ cylinder m x := ht.1
  have he : replacePrefix m y t = replacePrefix m₀ a t := by
    funext i
    by_cases hi : i < m₀
    · simp [replacePrefix, y, hi, hi.trans_le hm]
    · by_cases him : i < m
      · simp [replacePrefix, y, hi, him, htfix i him]
      · simp [replacePrefix, hi, him]
  rw [he] at htC
  exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr hd) htC htX

/-- Lemma 5.2 for a nonempty intersection of the original marks with (m₀,n₀]. -/
theorem thinClass_restrict_interval (M : ℕ → ℕ) (α : ℕ → ℝ) (k m₀ n₀ : ℕ)
    (ν : Submeasure (Clopens CoordinateSpace)) (a : CoordinateSpace)
    {X : MarkedClopen} (hX : X ∈ thinClass M α k ν)
    (hJ : (X.marks.filter (fun j => m₀ < j ∧ j ≤ n₀)).Nonempty) :
    ∃ Y ∈ thinClass M α k ν,
      Y.carrier = saturatePrefix n₀ (prefixPreimage m₀ a X.carrier) ∧
      Y.marks = X.marks.filter (fun j => m₀ < j ∧ j ≤ n₀) ∧
      Y.weight = X.weight * ((X.marks.card : ℝ) / (Y.marks.card : ℝ)) ^ (α k) := by
  obtain ⟨hbudget, hthin, hw⟩ := hX
  let J := X.marks.filter (fun j => m₀ < j ∧ j ≤ n₀)
  have hpos : 0 < J.card := Finset.card_pos.mpr hJ
  let w := farahWeight k (M k) (α k) J
  have hw' : w = X.weight * ((X.marks.card : ℝ) / (J.card : ℝ)) ^ (α k) := by
    rw [hw]
    exact farahWeight_restrict k (M k) (α k) hbudget.1 hpos
  have hnonneg : 0 ≤ w := by
    rw [hw']
    exact mul_nonneg X.nonneg
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  let Y : MarkedClopen := ⟨saturatePrefix n₀ (prefixPreimage m₀ a X.carrier), J, w, hnonneg⟩
  refine ⟨Y, ⟨⟨hpos, (Finset.card_le_card (Finset.filter_subset _ _)).trans hbudget.2⟩,
    ?_, rfl⟩, rfl, rfl, hw'⟩
  intro m hm n hn hmn
  have hm' := Finset.mem_filter.mp hm
  have hn' := Finset.mem_filter.mp hn
  exact (hthin m hm'.1 n hn'.1 hmn).restrict_interval hm'.2.1.le hn'.2.2 hmn.le a

/-- Retaining at least one quarter of the marks costs at most a factor of two. -/
theorem restriction_weight_le_twice {w c d α : ℝ} (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hd : 0 < d) (hquarter : c ≤ 4 * d) (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) :
    w * (c / d) ^ α ≤ 2 * w := by
  have hb : c / d ≤ 4 := (div_le_iff₀ hd).mpr hquarter
  have hpow : (c / d) ^ α ≤ 2 := calc
    _ ≤ (4 : ℝ) ^ α := Real.rpow_le_rpow (div_nonneg hc hd.le) hb hα
    _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hα'
    _ = 2 := by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  rw [mul_comm 2 w]
  exact mul_le_mul_of_nonneg_left hpow hw

theorem stageLevel_restrict_interval {A : Type*}
    (base : CoverFamily (Clopens CoordinateSpace) A) (M : ℕ → ℕ) (α : ℕ → ℝ)
    {k p : ℕ} (hkp : k < p) (m₀ n₀ : ℕ) (a : CoordinateSpace) {X : MarkedClopen}
    (hX : X ∈ stageLevel base M α k p)
    (hJ : (X.marks.filter (fun j => m₀ < j ∧ j ≤ n₀)).Nonempty) :
    ∃ Y ∈ stageLevel base M α k p,
      Y.carrier = saturatePrefix n₀ (prefixPreimage m₀ a X.carrier) ∧
      Y.marks = X.marks.filter (fun j => m₀ < j ∧ j ≤ n₀) ∧
      Y.weight = X.weight * ((X.marks.card : ℝ) / (Y.marks.card : ℝ)) ^ (α k) := by
  simpa only [stageLevel, if_pos hkp] using
    thinClass_restrict_interval M α k m₀ n₀
      (finiteStage base M α (k + 1) p).toSubmeasure a
      (by simpa only [stageLevel, if_pos hkp] using hX) hJ

#print axioms stageLevel_restrict_interval
#print axioms restriction_weight_le_twice

end Maharam

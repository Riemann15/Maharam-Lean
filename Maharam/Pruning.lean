import Maharam.Avoidance

open TopologicalSpace
open scoped BigOperators

namespace Maharam

/-- The predecessor removed for each interval, using zero if none exists. -/
private def predecessor (I : Finset ℕ) (l : ℕ) : ℕ :=
  if h : (I.filter (· ≤ l)).Nonempty then (I.filter (· ≤ l)).max' h else 0

/-- Delete marks in the changed intervals and at most one extra mark per interval.
Between each surviving mark and its next original mark the map fixes all coordinates. -/
theorem prune_marks {A : Type*} (F : Finset A) (l r : A → ℕ) (I : Finset ℕ) :
    ∃ J ⊆ I, I.card ≤ J.card +
      (I.filter (fun i => ∃ a ∈ F, l a ≤ i ∧ i < r a)).card + F.card ∧
      ∀ m ∈ J, ∀ n ∈ J, m < n →
        ∃ v ∈ I, m < v ∧ v ≤ n ∧
          ∀ a ∈ F, ∀ i, m ≤ i → i < v → i < l a ∨ r a ≤ i := by
  classical
  let H := I.filter (fun i => ∃ a ∈ F, l a ≤ i ∧ i < r a)
  let P := F.image (fun a => predecessor I (l a))
  let J := (I \ H) \ P
  have hJ : J ⊆ I := fun _ hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  refine ⟨J, hJ, ?_, ?_⟩
  · have h₁ := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ I : H ⊆ I)
    have h₂ := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : (I \ H) ∩ P ⊆ I \ H)
    have he : (I \ H) \ ((I \ H) ∩ P) = J := by
      ext i
      simp [J]
    rw [he] at h₂
    have h₃ : ((I \ H) ∩ P).card ≤ F.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    change (I \ H).card + H.card = I.card at h₁
    change I.card ≤ J.card + H.card + F.card
    omega
  · intro m hm n hn hmn
    let U := I.filter (m < ·)
    have hU : U.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨hJ hn, hmn⟩⟩
    let v := U.min' hU
    have hv := Finset.mem_filter.mp (U.min'_mem hU)
    refine ⟨v, hv.1, hv.2, U.min'_le _ (Finset.mem_filter.mpr ⟨hJ hn, hmn⟩), ?_⟩
    intro a ha i hmi hiv
    by_cases hil : i < l a
    · exact Or.inl hil
    by_cases hir : r a ≤ i
    · exact Or.inr hir
    exfalso
    have hmH : m ∉ H := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2
    have hml : m < l a := by
      apply Nat.lt_of_not_ge
      intro hlm
      exact hmH (Finset.mem_filter.mpr ⟨hJ hm, a, ha, hlm, hmi.trans_lt (Nat.lt_of_not_ge hir)⟩)
    let V := I.filter (· ≤ l a)
    have hV : V.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hJ hm, hml.le⟩⟩
    have hmem := Finset.mem_filter.mp (V.max'_mem hV)
    have hmle : m ≤ V.max' hV := V.le_max' _ (Finset.mem_filter.mpr ⟨hJ hm, hml.le⟩)
    have hne : V.max' hV ≠ m := by
      intro he
      apply (Finset.mem_sdiff.mp hm).2
      apply Finset.mem_image.mpr
      exact ⟨a, ha, by simpa [predecessor, hV, V] using he⟩
    have hvle : v ≤ V.max' hV :=
      U.min'_le _ (Finset.mem_filter.mpr ⟨hmem.1, lt_of_le_of_ne hmle (Ne.symm hne)⟩)
    exact (not_lt_of_ge (hvle.trans (hmem.2.trans (Nat.le_of_not_gt hil)))) hiv

/-- The recursive-class part of the pullback estimate, with explicit bounds on
how many marks lie in changed intervals and how many intervals were used. -/
theorem thinClass_preimage_cost {A : Type*} (F : Finset A) (l r : A → ℕ)
    {ν : Submeasure (Clopens CoordinateSpace)} (M : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ)
    (hα : 0 ≤ α k) {X : MarkedClopen} (hX : X ∈ thinClass M α k ν)
    (f : CoordinateSpace → CoordinateSpace) (hpre : PreservesPrefixAgreement f)
    (hfix : ∀ z i, (∀ a ∈ F, i < l a ∨ r a ≤ i) → f z i = z i)
    (hcount : 2 * (X.marks.filter (fun i => ∃ a ∈ F, l a ≤ i ∧ i < r a)).card
      ≤ X.marks.card) (hF : 4 * F.card ≤ X.marks.card) :
    ∃ Y ∈ thinClass M α k ν, Y.carrier = clopenPreimage f hpre.continuous X.carrier ∧
      Y.weight ≤ X.weight * (4 : ℝ) ^ (α k) := by
  classical
  obtain ⟨hbudget, hthin, hweight⟩ := hX
  obtain ⟨J, hJ, hcard, hgap⟩ := prune_marks F l r X.marks
  have hquarter : X.marks.card ≤ 4 * J.card := by omega
  have hpos : 0 < J.card := by have := hbudget.1; omega
  let w := farahWeight k (M k) (α k) J
  have hw : w = X.weight * ((X.marks.card : ℝ) / (J.card : ℝ)) ^ (α k) := by
    rw [hweight]
    exact farahWeight_restrict k (M k) (α k) hbudget.1 hpos
  have hnn : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg X.nonneg
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  let Y : MarkedClopen := ⟨clopenPreimage f hpre.continuous X.carrier, J, w, hnn⟩
  refine ⟨Y, ⟨⟨hpos, (Finset.card_le_card hJ).trans hbudget.2⟩, ?_, rfl⟩, rfl, ?_⟩
  · intro m hm n hn hmn
    obtain ⟨v, hv, hmv, hvn, hlocal⟩ := hgap m hm n hn hmn
    apply MeasureThin.mono_upper_rank _ hvn
    exact (hthin m (hJ hm) v hv hmv).preimage_of_fixes_interval hmv.le f
      hpre.continuous hpre (fun z i hmi hiv => hfix z i (fun a ha => hlocal a ha i hmi hiv))
  · change w ≤ _
    rw [hw]
    have hc : (X.marks.card : ℝ) ≤ 4 * (J.card : ℝ) := by exact_mod_cast hquarter
    have hd : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hpos
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hd.le)
        ((div_le_iff₀ hd).mpr hc) hα) X.nonneg

/-- Restrict a Farah entry to fixed coordinates and bound the cost of the pullback. -/
theorem farah_preimage_cost
    (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (k : ℕ) (I J : Finset ℕ) (τ : CoordinateSpace)
    (hI : InFarahClass (N k) I) (hJI : J ⊆ I) (hJ : J.Nonempty)
    (f : CoordinateSpace → CoordinateSpace) (hf : Continuous f)
    (hfix : ∀ z i, i ∈ J → f z i = z i) :
    (clopenFarahUnion N α hN).coverInf (clopenPreimage f hf (clopenAvoids I τ)) ≤
      farahWeight k (N k) (α k) I * ((I.card : ℝ) / (J.card : ℝ)) ^ (α k) := by
  let i : (k : ℕ) × FarahIndex (N k) :=
    ⟨k, ⟨(J, τ), ⟨Finset.card_pos.mpr hJ, (Finset.card_le_card hJI).trans hI.2⟩⟩⟩
  have hc : clopenPreimage f hf (clopenAvoids I τ) ≤
      ({i} : Finset ((k : ℕ) × FarahIndex (N k))).sup (clopenFarahUnion N α hN).element := by
    rw [Finset.sup_singleton]
    intro z hz n hn
    have h := hz n (hJI hn)
    rwa [hfix z n hn] at h
  have h := (clopenFarahUnion N α hN).coverInf_le_cost hc
  have hw : (clopenFarahUnion N α hN).cost {i} = farahWeight k (N k) (α k) J := by
    simp only [CoverFamily.cost, Finset.sum_singleton]
    rfl
  rw [hw, farahWeight_restrict k (N k) (α k) hI.1 (Finset.card_pos.mpr hJ)] at h
  exact h

/-- Entrywise pullback bounds add over a finite union, even when the pulled-back
sets overlap. This is the aggregation step in the estimate for the surviving cover. -/
theorem mass_preimage_finset_sup_le {A : Type*}
    (ν : Submeasure (Clopens CoordinateSpace)) (F : Finset A)
    (X : A → Clopens CoordinateSpace) (w : A → ℝ) (K : ℝ)
    (f : CoordinateSpace → CoordinateSpace) (hf : Continuous f)
    (hcost : ∀ a ∈ F, ν.mass (clopenPreimage f hf (X a)) ≤ w a * K) :
    ν.mass (clopenPreimage f hf (F.sup X)) ≤ (∑ a ∈ F, w a) * K := by
  have heq : clopenPreimage f hf (F.sup X) =
      F.sup (fun a => clopenPreimage f hf (X a)) := by
    apply Clopens.ext
    ext z
    simp [clopenPreimage, Clopens.coe_finset_sup]
  rw [heq, Finset.sum_mul]
  exact (ν.mass_finset_sup_le F _).trans (Finset.sum_le_sum hcost)

/-- The final contradiction in the finite-stage estimate. The image misses
the exceptional part, and the surviving pullback has strictly smaller mass than top. -/
theorem sup_ne_top_of_avoidance_pullback
    (ν : Submeasure (Clopens CoordinateSpace)) (E S : Clopens CoordinateSpace)
    (f : CoordinateSpace → CoordinateSpace) (hf : Continuous f)
    (havoid : ∀ z, f z ∉ E)
    (hmass : ν.mass (clopenPreimage f hf S) < ν.mass ⊤) :
    E ⊔ S ≠ ⊤ := by
  intro heq
  have htop : (⊤ : Clopens CoordinateSpace) ≤ clopenPreimage f hf S := by
    intro z _
    change f z ∈ S
    have hmem : f z ∈ E ⊔ S := heq.symm ▸ (show f z ∈ (⊤ : Clopens CoordinateSpace) from trivial)
    exact hmem.resolve_left (havoid z)
  exact (not_lt_of_ge (ν.monotone_mass htop)) hmass

#print axioms prune_marks
#print axioms thinClass_preimage_cost
#print axioms farah_preimage_cost
#print axioms mass_preimage_finset_sup_le
#print axioms sup_ne_top_of_avoidance_pullback

end Maharam

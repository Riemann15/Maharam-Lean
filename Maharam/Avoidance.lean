import Maharam.Counting

open TopologicalSpace

namespace Maharam

def clopenPreimage (f : CoordinateSpace → CoordinateSpace) (hf : Continuous f)
    (C : Clopens CoordinateSpace) : Clopens CoordinateSpace :=
  ⟨f ⁻¹' (C : Set CoordinateSpace), C.isClopen.preimage hf⟩

/-- Every output prefix depends only on the input prefix of the same rank. -/
def PreservesPrefixAgreement (f : CoordinateSpace → CoordinateSpace) : Prop :=
  ∀ r x y, (∀ i < r, x i = y i) → ∀ i < r, f x i = f y i

theorem PreservesPrefixAgreement.continuous {f : CoordinateSpace → CoordinateSpace}
    (h : PreservesPrefixAgreement f) : Continuous f := by
  apply continuous_pi
  intro i
  apply continuous_def.mpr
  intro S _
  apply (isClopen_of_prefix_invariant (i + 1) _ ?_).isOpen
  intro x y hxy
  change (f x i ∈ S ↔ f y i ∈ S)
  rw [h (i + 1) x y hxy i (Nat.lt_succ_self i)]

/-- Local pullback argument in Lemma 5.5. On coordinates in [m,n) the map fixes
the input, so the pulled-back hole still has mass at least one. -/
theorem MeasureThin.preimage_of_fixes_interval
    {ν : Submeasure (Clopens CoordinateSpace)} {m n : ℕ} {X : Clopens CoordinateSpace}
    (h : MeasureThin ν m n X) (hmn : m ≤ n)
    (f : CoordinateSpace → CoordinateSpace) (hf : Continuous f)
    (hprefix : PreservesPrefixAgreement f)
    (hfix : ∀ z i, m ≤ i → i < n → f z i = z i) :
    MeasureThin ν m n (clopenPreimage f hf X) := by
  intro x
  obtain ⟨C, hr, hc, hd, hw⟩ := h (f x)
  let D : Clopens CoordinateSpace :=
    ⟨cylinder m x, isClopen_cylinder m x⟩ ⊓ clopenPreimage f hf C
  have hD : DependsOnPrefix n D := by
    intro u v huv
    change (u ∈ cylinder m x ∧ f u ∈ C) ↔ (v ∈ cylinder m x ∧ f v ∈ C)
    have hcy : u ∈ cylinder m x ↔ v ∈ cylinder m x := by
      constructor
      · exact fun hu i hi => (huv i (hi.trans_le hmn)).symm.trans (hu i hi)
      · exact fun hv i hi => (huv i (hi.trans_le hmn)).trans (hv i hi)
    exact and_congr hcy (hr _ _ (hprefix n u v huv))
  have hmass : prefixPreimage m (f x) C ≤ prefixPreimage m x D := by
    intro z hz
    change replacePrefix m (f x) z ∈ C at hz
    change replacePrefix m x z ∈ cylinder m x ∧ f (replacePrefix m x z) ∈ C
    have hzy : replacePrefix m x z ∈ cylinder m x :=
      fun i hi => by simp [replacePrefix, hi]
    refine ⟨hzy, (hr _ _ ?_).mpr hz⟩
    intro i hi
    by_cases him : i < m
    · simpa [replacePrefix, him] using hprefix m (replacePrefix m x z) x hzy i him
    · rw [hfix _ _ (Nat.le_of_not_gt him) hi]
      simp [replacePrefix, him]
  refine ⟨D, hD, fun _ hz => hz.1, ?_, hw.trans (ν.monotone_mass hmass)⟩
  apply Clopens.coe_disjoint.mp
  apply Set.disjoint_left.mpr
  intro z hz hzX
  exact (Set.disjoint_left.mp (Clopens.coe_disjoint.mpr hd)) (show f z ∈ C from hz.2)
    (show f z ∈ X from hzX)

/-- The local refinement in Corollary 5.4, given a rank-n clopen cover of the
pulled-back exceptional set with mass below one. -/
theorem MeasureThin.refine_avoiding_small_cover
    {ν : Submeasure (Clopens CoordinateSpace)} {m n : ℕ}
    {X E : Clopens CoordinateSpace} (h : MeasureThin ν m n X) (hmn : m ≤ n)
    (x : CoordinateSpace) (Q : Clopens CoordinateSpace) (hQ : DependsOnPrefix n Q)
    (hcover : prefixPreimage m x E ≤ Q) (hsmall : ν.mass Q < 1) :
    ∃ y ∈ cylinder m x,
      Disjoint (cylinder n y) (X : Set CoordinateSpace) ∧
      Disjoint (cylinder n y) (E : Set CoordinateSpace) := by
  classical
  obtain ⟨C, hr, hsub, hd, hw⟩ := h x
  have hwitness : ∃ z : CoordinateSpace, z ∈ prefixPreimage m x C ∧ z ∉ Q := by
    by_contra! hz
    have hle : prefixPreimage m x C ≤ Q := fun z hzC => hz z hzC
    exact (not_lt_of_ge (hw.trans (ν.monotone_mass hle))) hsmall
  obtain ⟨z, hzC, hzQ⟩ := hwitness
  let y := replacePrefix m x z
  have hyC : y ∈ C := hzC
  refine ⟨y, hsub hyC, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro u hu huX
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr hd) ((hr u y hu).mpr hyC) huX
  · intro u hu huE
    let t : CoordinateSpace := fun i => if i < m then z i else u i
    have hfix : replacePrefix m x t = u := by
      funext i
      by_cases hi : i < m
      · have heq := hu i (hi.trans_le hmn)
        simpa [replacePrefix, y, hi] using heq.symm
      · simp [replacePrefix, t, hi]
    have htQ : t ∈ Q := hcover (show replacePrefix m x t ∈ E from hfix.symm ▸ huE)
    have htz : ∀ i < n, t i = z i := by
      intro i hi
      by_cases him : i < m
      · simp [t, him]
      · simpa [t, y, replacePrefix, him] using hu i hi
    exact hzQ ((hQ t z htz).mp htQ)

/-- Assemble local cylinder choices into a single map. Each step changes only its
own interval and preserves the avoidance properties established on earlier ranks. -/
theorem exists_prefix_avoidance_map (L : List AvoidanceInterval)
    (hordered : L.Pairwise (fun a b => a.right ≤ b.left))
    (hrank : ∀ a ∈ L, a.left ≤ a.right)
    (hthin : ∀ a ∈ L, Thin a.left a.right a.target) :
    ∃ f : CoordinateSpace → CoordinateSpace, PreservesPrefixAgreement f ∧
      (∀ z i, (∀ a ∈ L, i < a.left ∨ a.right ≤ i) → f z i = z i) ∧
      (∀ z a, a ∈ L → Disjoint (cylinder a.right (f z)) a.target) := by
  classical
  induction L with
  | nil => exact ⟨id, fun _ _ _ h => h, by simp, by simp⟩
  | cons a L ih =>
    have ho := List.pairwise_cons.mp hordered
    have ha := hthin a (by simp)
    have hm := hrank a (by simp)
    let zero : CoordinateSpace := fun i => ⟨0, pow_pos (by decide) _⟩
    let norm (z : CoordinateSpace) := replacePrefix a.left z zero
    let localMap (z : CoordinateSpace) :=
      replacePrefix a.right (Classical.choose (ha (norm z))) z
    have hlocal (z : CoordinateSpace) :
        Disjoint (cylinder a.right (localMap z)) a.target := by
      have hEq : cylinder a.right (localMap z) =
          cylinder a.right (Classical.choose (ha (norm z))) := by
        ext u
        change (∀ i < a.right, u i = localMap z i) ↔
          (∀ i < a.right, u i = Classical.choose (ha (norm z)) i)
        simp only [localMap, replacePrefix]
        exact ⟨fun h i hi => by simpa [hi] using h i hi,
          fun h i hi => by simpa [hi] using h i hi⟩
      rw [hEq]
      exact (Classical.choose_spec (ha (norm z))).2
    have hbefore (z : CoordinateSpace) (i : ℕ) (hi : i < a.left) :
        localMap z i = z i := by
      have hh := (Classical.choose_spec (ha (norm z))).1 i hi
      simpa [localMap, norm, replacePrefix, hi, hi.trans_le hm] using hh
    have hafter (z : CoordinateSpace) (i : ℕ) (hi : a.right ≤ i) :
        localMap z i = z i := by
      simp [localMap, replacePrefix, Nat.not_lt.mpr hi]
    have hpre : PreservesPrefixAgreement localMap := by
      intro r x y hxy i hi
      by_cases hil : i < a.left
      · rw [hbefore x i hil, hbefore y i hil, hxy i hi]
      · by_cases hir : i < a.right
        · have heq : norm x = norm y := by
            funext j
            by_cases hj : j < a.left
            · simp [norm, replacePrefix, hj, hxy j (by omega)]
            · simp [norm, replacePrefix, hj]
          simpa only [localMap, replacePrefix, if_pos hir] using
            congrArg (fun v => (Classical.choose (ha v)) i) heq
        · rw [hafter x i (Nat.le_of_not_gt hir), hafter y i (Nat.le_of_not_gt hir), hxy i hi]
    obtain ⟨g, hg, hgfix, hgavoid⟩ := ih ho.2
      (fun b hb => hrank b (List.mem_cons_of_mem _ hb))
      (fun b hb => hthin b (List.mem_cons_of_mem _ hb))
    refine ⟨g ∘ localMap, fun r x y hxy => hg r _ _ (hpre r x y hxy), ?_, ?_⟩
    · intro z i hi
      change g (localMap z) i = z i
      rw [hgfix _ _ (fun b hb => hi b (List.mem_cons_of_mem _ hb))]
      exact (hi a (by simp)).elim (hbefore z i) (hafter z i)
    · intro z b hb
      rcases List.mem_cons.mp hb with hb | hb
      · subst b
        have heq : cylinder a.right (g (localMap z)) = cylinder a.right (localMap z) := by
          ext u
          have hfix (i : ℕ) (hi : i < a.right) : g (localMap z) i = localMap z i :=
            hgfix _ _ (fun b hb => Or.inl (hi.trans_le (ho.1 b hb)))
          exact ⟨fun hu i hi => (hu i hi).trans (hfix i hi),
            fun hu i hi => (hu i hi).trans (hfix i hi).symm⟩
        change Disjoint (cylinder a.right (g (localMap z))) a.target
        rw [heq]
        exact hlocal z
      · exact hgavoid (localMap z) b hb

#print axioms MeasureThin.preimage_of_fixes_interval
#print axioms MeasureThin.refine_avoiding_small_cover
#print axioms exists_prefix_avoidance_map

end Maharam

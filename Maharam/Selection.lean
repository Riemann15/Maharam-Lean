import Maharam.Restriction
import Mathlib.Data.Finset.Sort

namespace Maharam

/-- Ordered blocks with a common initial offset in the sorted mark sets. -/
private theorem roberts_from_offset {A : Type*} [DecidableEq A]
    (I : A → Finset ℕ) (t : ℕ) (ht : 0 < t) (F : Finset A) (b : ℕ)
    (hc : ∀ a ∈ F, b + t * F.card ≤ (I a).card) :
    ∃ L : List (A × Finset ℕ),
      (L.map Prod.fst).Nodup ∧ (L.map Prod.fst).toFinset = F ∧
      (∀ a J, (a, J) ∈ L → J.card = t ∧
        ∀ x ∈ J, ∃ r : Fin (I a).card,
          b ≤ r.val ∧ (I a).orderEmbOfFin rfl r = x) ∧
      L.Pairwise (fun a c => ∀ x ∈ a.2, ∀ y ∈ c.2, x < y) := by
  by_cases hF : F.Nonempty
  · have hindex (a : A) (ha : a ∈ F) : b + t - 1 < (I a).card := by
      have hmul : t ≤ t * F.card := by
        simpa using Nat.mul_le_mul_left t (Finset.card_pos.mpr hF)
      have := hc a ha
      omega
    let endpoint (a : A) : ℕ :=
      if ha : a ∈ F then (I a).orderEmbOfFin rfl ⟨b + t - 1, hindex a ha⟩ else 0
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image F endpoint hF
    let e : Fin t ↪ ℕ := (⟨fun j => (⟨b + j.val, by have := hindex a ha; omega⟩ :
      Fin (I a).card), fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩ :
      Fin t ↪ Fin (I a).card).trans ((I a).orderEmbOfFin rfl).toEmbedding
    let J := Finset.univ.map e
    have hcard : (F.erase a).card + 1 = F.card := Finset.card_erase_add_one ha
    have hrest (c : A) (hca : c ∈ F.erase a) :
        (b + t) + t * (F.erase a).card ≤ (I c).card := by
      have hmul : t * F.card = t * (F.erase a).card + t := by
        rw [← hcard, Nat.mul_add, Nat.mul_one]
      have := hc c (Finset.mem_of_mem_erase hca)
      omega
    obtain ⟨L, hd, hset, hL, hord⟩ := roberts_from_offset I t ht (F.erase a) (b+t) hrest
    have hhead (x : ℕ) (hx : x ∈ J) :
        ∃ r : Fin (I a).card, b ≤ r.val ∧ r.val ≤ b+t-1 ∧
          (I a).orderEmbOfFin rfl r = x := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨b+j.val, by have := hindex a ha; omega⟩, by change b ≤ b + j.val; omega,
        by change b + j.val ≤ b + t - 1; have := j.isLt; omega, rfl⟩
    refine ⟨(a,J) :: L, ?_, ?_, ?_, List.pairwise_cons.mpr ⟨?_, hord⟩⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => (Finset.not_mem_erase a F)
        (hset ▸ List.mem_toFinset.mpr hm), hd⟩
    · simp [hset, Finset.insert_erase ha]
    · intro c K h
      rcases List.mem_cons.mp h with h | h
      · cases h
        refine ⟨by simp [J], fun x hx => ?_⟩
        obtain ⟨r, hr, _, heq⟩ := hhead x hx
        exact ⟨r, hr, heq⟩
      · obtain ⟨hsize, hmarks⟩ := hL c K h
        exact ⟨hsize, fun x hx => by
          obtain ⟨r, hr, heq⟩ := hmarks x hx
          exact ⟨r, by omega, heq⟩⟩
    · rintro ⟨c,K⟩ hmem x hx y hy
      have hc' : c ∈ F.erase a := hset ▸
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(c,K), hmem, rfl⟩)
      have hcF := Finset.mem_of_mem_erase hc'
      obtain ⟨rx, _, hrx, hex⟩ := hhead x hx
      obtain ⟨ry, hry, hey⟩ := (hL c K hmem).2 y hy
      have hxle : x ≤ endpoint a := by
        rw [← hex, show endpoint a = (I a).orderEmbOfFin rfl
          ⟨b+t-1, hindex a ha⟩ by simp [endpoint, ha]]
        exact (I a).orderEmbOfFin rfl |>.monotone hrx
      have hyl : endpoint c < y := by
        rw [← hey, show endpoint c = (I c).orderEmbOfFin rfl
          ⟨b+t-1, hindex c hcF⟩ by simp [endpoint, hcF]]
        exact (I c).orderEmbOfFin rfl |>.strictMono (show b+t-1 < ry.val by omega)
      exact (hxle.trans (hmin c hcF)).trans_lt hyl
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [he]
termination_by F.card
decreasing_by exact Finset.card_erase_lt_of_mem ha

/-- Roberts's selection lemma, with all blocks ordered along the returned list. -/
theorem roberts_selection {A : Type*} [DecidableEq A]
    (I : A → Finset ℕ) (t : ℕ) (ht : 0 < t) (F : Finset A)
    (hc : ∀ a ∈ F, F.card * t ≤ (I a).card) :
    ∃ L : List (A × Finset ℕ),
      (L.map Prod.fst).Nodup ∧ (L.map Prod.fst).toFinset = F ∧
      (∀ a J, (a,J) ∈ L → J.card = t ∧ J ⊆ I a) ∧
      L.Pairwise (fun a c => ∀ x ∈ a.2, ∀ y ∈ c.2, x < y) := by
  obtain ⟨L, hd, hs, hb, ho⟩ := roberts_from_offset I t ht F 0 (by
    simpa [Nat.mul_comm] using hc)
  refine ⟨L, hd, hs, ?_, ho⟩
  intro a J ha
  obtain ⟨ht', h⟩ := hb a J ha
  refine ⟨ht', ?_⟩
  intro x hx
  obtain ⟨r, _, rfl⟩ := h x hx
  exact (I a).orderEmbOfFin_mem rfl r

theorem MeasureThin.toThin {ν : Submeasure (TopologicalSpace.Clopens CoordinateSpace)}
    {m n : ℕ} {X : TopologicalSpace.Clopens CoordinateSpace}
    (h : MeasureThin ν m n X) : Thin m n X := by
  intro x
  obtain ⟨C, hr, hsub, hdis, hlarge⟩ := h x
  have hnonempty : ∃ y : CoordinateSpace, y ∈ C := by
    by_contra hc
    have heq : prefixPreimage m x C = ⊥ := by
      apply TopologicalSpace.Clopens.ext
      ext z
      exact ⟨fun hz => (hc ⟨replacePrefix m x z, hz⟩).elim,
        fun hz => hz.elim⟩
    rw [heq, ν.mass_bot] at hlarge
    norm_num at hlarge
  obtain ⟨y, hy⟩ := hnonempty
  refine ⟨y, hsub hy, Set.disjoint_left.mpr ?_⟩
  intro z hz hzx
  have hzC := (hr z y hz).mpr hy
  exact Set.disjoint_left.mp (TopologicalSpace.Clopens.coe_disjoint.mpr hdis) hzC hzx

structure AvoidanceInterval where
  left : ℕ
  right : ℕ
  target : Set CoordinateSpace

/-- Ordered thinness intervals allow successive cylinder refinements while preserving
an initial prefix. -/
theorem exists_avoiding_ordered_intervals (L : List AvoidanceInterval)
    (hordered : L.Pairwise (fun a b => a.right ≤ b.left))
    (hthin : ∀ a ∈ L, Thin a.left a.right a.target)
    (hrank : ∀ a ∈ L, a.left ≤ a.right)
    (r : ℕ) (x : CoordinateSpace) (hr : ∀ a ∈ L, r ≤ a.left) :
    ∃ z ∈ cylinder r x, ∀ a ∈ L, z ∉ a.target := by
  induction L generalizing r x with
  | nil => exact ⟨x, fun _ _ => rfl, by simp⟩
  | cons a L ih =>
    have h := List.pairwise_cons.mp hordered
    obtain ⟨y, hy, hyavoid⟩ := hthin a (by simp) x
    obtain ⟨z, hz, hzavoid⟩ := ih h.2
      (fun b hb => hthin b (List.mem_cons_of_mem _ hb))
      (fun b hb => hrank b (List.mem_cons_of_mem _ hb))
      a.right y h.1
    refine ⟨z, ?_, ?_⟩
    · intro i hi
      have hil := hi.trans_le (hr a (by simp))
      exact (hz i (hil.trans_le (hrank a (by simp)))).trans (hy i hil)
    · intro b hb
      rcases List.mem_cons.mp hb with hba | hb
      · subst b
        exact Set.disjoint_left.mp hyavoid hz
      · exact hzavoid b hb

/-- A marked entry with cost below 32 has many marks, as required in (5.6). -/
theorem mark_count_of_weight_lt (k M : ℕ) (α : ℝ) (hα : 0 < α)
    (I : Finset ℕ) (hI : 0 < I.card) (hw : farahWeight k M α I < 32) :
    (M : ℝ) / (32 / ((2 : ℝ)⁻¹ ^ k)) ^ α⁻¹ ≤ (I.card : ℝ) := by
  let b : ℝ := (2 : ℝ)⁻¹ ^ k
  let R : ℝ := 32 / b
  have hb : 0 < b := pow_pos (by norm_num) _
  have hR : 0 < R := div_pos (by norm_num) hb
  have hc : 0 < (I.card : ℝ) := by exact_mod_cast hI
  have hratio : 0 ≤ (M : ℝ) / (I.card : ℝ) := div_nonneg (Nat.cast_nonneg _) hc.le
  have hpow : ((M : ℝ) / (I.card : ℝ)) ^ α < R := by
    apply (lt_div_iff₀ hb).mpr
    simpa [farahWeight, b, mul_comm] using hw
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hratio _) hpow (inv_pos.mpr hα)
  rw [← Real.rpow_mul hratio, mul_inv_cancel₀ hα.ne', Real.rpow_one] at hroot
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
  simpa [mul_comm] using ((div_lt_iff₀ hc).mp hroot).le

#print axioms roberts_selection
#print axioms exists_avoiding_ordered_intervals
#print axioms mark_count_of_weight_lt

end Maharam

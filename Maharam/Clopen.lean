import Maharam.Weighted

open TopologicalSpace
open scoped BigOperators

namespace Maharam

theorem isClopen_avoids (I : Finset ℕ) (τ : CoordinateSpace) : IsClopen (avoids I τ) := by
  have heq : avoids I τ = ⋂ n ∈ I, (fun x : CoordinateSpace => x n) ⁻¹' {τ n}ᶜ := by
    ext x
    simp [avoids]
  rw [heq]
  exact isClopen_biInter_finset (fun n _ => (isClopen_discrete _).preimage (continuous_apply n))

theorem isClopen_cylinder (n : ℕ) (x : CoordinateSpace) : IsClopen (cylinder n x) := by
  have heq : cylinder n x = ⋂ k ∈ Finset.range n, (fun y : CoordinateSpace => y k) ⁻¹' {x k} := by
    ext y
    simp [cylinder]
  rw [heq]
  exact isClopen_biInter_finset (fun k _ => (isClopen_discrete _).preimage (continuous_apply k))

def clopenAvoids (I : Finset ℕ) (τ : CoordinateSpace) : Clopens CoordinateSpace :=
  ⟨avoids I τ, isClopen_avoids I τ⟩

noncomputable def clopenFarahUnion (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) :
    CoverFamily (Clopens CoordinateSpace) ((k : ℕ) × FarahIndex (N k)) where
  element := fun i => clopenAvoids i.2.val.1 i.2.val.2
  weight := (farahUnion N α hN).weight
  weight_nonneg := (farahUnion N α hN).weight_nonneg
  covers_top := by
    obtain ⟨F, hF⟩ := (farahUnion N α hN).covers_top
    refine ⟨F, Clopens.ext ?_⟩
    simpa only [Clopens.coe_finset_sup, Finset.sup_eq_iSup, Set.iSup_eq_iUnion,
      Clopens.coe_top] using hF

theorem clopenFarahUnion_coverInf_eq (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (a : Clopens CoordinateSpace) :
    (clopenFarahUnion N α hN).coverInf a = (farahUnion N α hN).coverInf (a : Set CoordinateSpace) := by
  have hsup (F : Finset ((k : ℕ) × FarahIndex (N k))) :
      (↑(F.sup (clopenFarahUnion N α hN).element) : Set CoordinateSpace) =
        F.sup (farahUnion N α hN).element := by
    classical
    induction F using Finset.induction_on with
    | empty => rfl
    | insert i F hi ih =>
      simp only [Finset.sup_insert, Clopens.coe_sup, ih]
      rfl
  apply le_antisymm <;> apply CoverFamily.le_coverInf
  · intro F hF
    apply CoverFamily.coverInf_le_cost
    change (a : Set CoordinateSpace) ⊆ ↑(F.sup (clopenFarahUnion N α hN).element)
    rwa [hsup]
  · intro F hF
    apply CoverFamily.coverInf_le_cost
    change (a : Set CoordinateSpace) ⊆ ↑(F.sup (clopenFarahUnion N α hN).element) at hF
    rwa [hsup] at hF

theorem clopenFarahUnion_top_ge (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (hα : ∀ k, 0 < α k)
    (hbudget : ∀ k, let M := 32 / ((2 : ℝ)⁻¹ ^ k)
      M * M ^ (α k)⁻¹ ≤ (N k : ℝ)) :
    32 ≤ (clopenFarahUnion N α hN).toSubmeasure.mass ⊤ := by
  change 32 ≤ (clopenFarahUnion N α hN).coverInf ⊤
  rw [clopenFarahUnion_coverInf_eq]
  exact farahUnion_coverInf_top_ge N α hN hα hbudget

def coordinateFiber (n : ℕ) (v : Fin (2 ^ (n + 1))) : Clopens CoordinateSpace :=
  ⟨(fun x : CoordinateSpace => x n) ⁻¹' {v},
    (isClopen_discrete _).preimage (continuous_apply n)⟩

theorem Submeasure.mass_finset_sup_le {B A : Type*} [BooleanAlgebra B]
    (ν : Submeasure B) (F : Finset A) (f : A → B) :
    ν.mass (F.sup f) ≤ ∑ i ∈ F, ν.mass (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [ν.mass_bot]
  | insert i F hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (ν.mass_sup_le _ _).trans (add_le_add_left ih _)

theorem mass_top_le_fibers_add_avoids (ν : Submeasure (Clopens CoordinateSpace))
    (I : Finset ℕ) (τ : CoordinateSpace) :
    ν.mass ⊤ ≤ (∑ n ∈ I, ν.mass (coordinateFiber n (τ n))) +
      ν.mass (clopenAvoids I τ) := by
  have hcover : (⊤ : Clopens CoordinateSpace) ≤
      I.sup (fun n => coordinateFiber n (τ n)) ⊔ clopenAvoids I τ := by
    intro x _
    change x ∈ (↑(I.sup (fun n => coordinateFiber n (τ n))) : Set CoordinateSpace) ∪ avoids I τ
    by_cases hx : x ∈ avoids I τ
    · exact Or.inr hx
    · left
      have he : ∃ n ∈ I, x n = τ n := by
        simpa only [avoids, Set.mem_setOf_eq, not_forall, not_not, exists_prop] using hx
      obtain ⟨n, hn, hxn⟩ := he
      exact (Finset.le_sup (f := fun n => coordinateFiber n (τ n)) hn) (show
        x ∈ coordinateFiber n (τ n) from hxn)
  exact (ν.monotone_mass hcover).trans ((ν.mass_sup_le _ _).trans
    (add_le_add_right (ν.mass_finset_sup_le I _) _))

theorem clopenFarahUnion_avoids_le (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (k : ℕ) (I : Finset ℕ) (τ : CoordinateSpace) (hI : I.card = N k) :
    (clopenFarahUnion N α hN).toSubmeasure.mass (clopenAvoids I τ) ≤ (2 : ℝ)⁻¹ ^ k := by
  let i : (k : ℕ) × FarahIndex (N k) :=
    ⟨k, ⟨(I, τ), ⟨hI.symm ▸ hN k, hI.le⟩⟩⟩
  have h := (clopenFarahUnion N α hN).coverInf_le_cost (F := {i})
    (a := clopenAvoids I τ) (by rw [Finset.sup_singleton]; exact le_rfl)
  change (clopenFarahUnion N α hN).coverInf (clopenAvoids I τ) ≤ _
  have hNk : (N k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hN k))
  simpa [CoverFamily.cost, clopenFarahUnion, farahUnion, farahFamily, i,
    farahWeight, hI, hNk] using h

/-- A nonzero submeasure dominated by the weighted-cover submeasure fails uniform exhaustivity. -/
theorem not_uniformlyExhaustive_of_le_clopenFarahUnion
    (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (ν : Submeasure (Clopens CoordinateSpace)) (hν : 0 < ν.mass ⊤)
    (hle : ∀ a, ν.mass a ≤ (clopenFarahUnion N α hN).toSubmeasure.mass a) :
    ¬ ν.UniformlyExhaustive := by
  classical
  intro hu
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hν (by norm_num : (0 : ℝ) < 2))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hNk : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast (hN k)
  let ε := ν.mass ⊤ / 2 / (N k : ℝ)
  have hε : 0 < ε := div_pos (div_pos hν (by norm_num)) hNk
  obtain ⟨r, hr⟩ := hu ε hε
  have smallFiber (n : ℕ) (hn : r ≤ n) :
      ∃ v, ν.mass (coordinateFiber n v) < ε := by
    have hpow : r ≤ 2 ^ (n + 1) := by
      have hp := Nat.lt_pow_self (n := n + 1) (a := 2) (by decide)
      omega
    let a (j : Fin r) := coordinateFiber n (Fin.castLE hpow j)
    have hd : Pairwise (fun i j => Disjoint (a i) (a j)) := by
      intro i j hij
      apply Clopens.coe_disjoint.mp
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      have he : (Fin.castLE hpow i : Fin (2 ^ (n + 1))) = Fin.castLE hpow j :=
        (show x n = _ from hxi).symm.trans (show x n = _ from hxj)
      apply hij
      exact Fin.ext (congrArg (fun z : Fin (2 ^ (n + 1)) => z.val) he)
    obtain ⟨j, hj⟩ := hr a hd
    exact ⟨Fin.castLE hpow j, hj⟩
  let I := (Finset.range (N k)).map ⟨fun j => r + j, fun _ _ he => Nat.add_left_cancel he⟩
  have hcard : I.card = N k := by simp [I]
  have hmark (n : ℕ) (hn : n ∈ I) : r ≤ n := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hn
    exact Nat.le_add_right r j
  let τ : CoordinateSpace := fun n =>
    if h : r ≤ n then Classical.choose (smallFiber n h) else ⟨0, pow_pos (by decide) _⟩
  have hsum : (∑ n ∈ I, ν.mass (coordinateFiber n (τ n))) ≤ ν.mass ⊤ / 2 := by
    calc
      _ ≤ ∑ _n ∈ I, ε := Finset.sum_le_sum (fun n hn => by
        simpa only [τ, dif_pos (hmark n hn)] using (Classical.choose_spec
          (smallFiber n (hmark n hn))).le)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, ε]
        rw [mul_comm, div_mul_cancel₀ _ hNk.ne']
  have havoid := (hle (clopenAvoids I τ)).trans
    (clopenFarahUnion_avoids_le N α hN k I τ hcard)
  have hcover := mass_top_le_fibers_add_avoids ν I τ
  linarith

/-- An exhaustive dominated submeasure with positive mass solves the control measure
problem on the clopen algebra of Talagrand's product. -/
theorem exists_clopen_counterexample_of_exhaustive_dominated
    (N : ℕ → ℕ) (α : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (ν : Submeasure (Clopens CoordinateSpace)) (hν : 0 < ν.mass ⊤)
    (hexh : ν.Exhaustive)
    (hle : ∀ a, ν.mass a ≤ (clopenFarahUnion N α hN).toSubmeasure.mass a) :
    ∃ η : Submeasure (Clopens CoordinateSpace), 0 < η.mass ⊤ ∧ η.Exhaustive ∧
      ¬ ∃ μ : FiniteMeasure (Clopens CoordinateSpace),
        η.AbsolutelyContinuous μ.toSubmeasure :=
  ⟨ν, hν, hexh, Submeasure.no_controlling_measure
    (not_uniformlyExhaustive_of_le_clopenFarahUnion N α hN ν hν hle)⟩

#print axioms clopenFarahUnion_top_ge
#print axioms not_uniformlyExhaustive_of_le_clopenFarahUnion
#print axioms exists_clopen_counterexample_of_exhaustive_dominated

end Maharam

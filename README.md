# Maharam's problem in Lean 4

This project begins a Lean formalization of Michel Talagrand's solution of Maharam's problem.

## Formalized argument

The file defines finite real-valued submeasures and finitely additive measures on Boolean algebras. It shows that any finite disjoint family with every member having measure at least ε has size at most μ(⊤)/ε. It then transfers uniform exhaustivity through the ε–δ definition of absolute continuity. These results prove that a submeasure failing uniform exhaustivity cannot be absolutely continuous with respect to any finite measure on the algebra.

The file also defines the paper's product of finite coordinate spaces and its rank cylinders. It proves that increasing the cylinder rank refines the cylinder and that Roberts' thinness property persists when the lower rank decreases or the upper rank increases. It also proves a union rule for consecutive rank intervals and establishes thinness for a single-coordinate fiber given a different coordinate value.

The definition `Maharam.CantorCounterexample` states the existence of a nonzero exhaustive submeasure on the clopen algebra of Cantor space that fails uniform exhaustivity. The final theorem derives the obstruction to a controlling measure from this existence statement.

## Weighted covers and the full-space lower bound

`Maharam/Weighted.lean` proves that a finite-cover cost infimum defines a submeasure on a Boolean algebra. It defines Talagrand's marked coordinate exclusions and verifies the restriction and weight identity in Section 3, Lemma 3.1, when the retained marks are nonempty.

The module combines the fixed-scale families into one weighted family on the powerset of the coordinate space. It applies Hall's marriage theorem to assign distinct coordinates and uses those coordinates to construct a point outside every member of a putative low-cost cover. The theorem `farahUnion_coverInf_top_ge` proves that the resulting submeasure has full-space mass at least 32. It uses the budget condition `M * M^(1/α(k)) ≤ N(k)`, where `M = 32 / 2^(-k) = 2^(k+5)`. The paper's condition (3.8), for positive scales, is stronger by a factor of two. The implementation also admits scale zero and requires the same budget there. A separate theorem establishes the existence of a budget sequence.

## The clopen algebra and failure of uniform exhaustivity

`Maharam/Clopen.lean` proves that the rank cylinders and marked coordinate exclusions are clopen in the product topology. It defines the weighted-cover submeasure on mathlib's Boolean algebra of clopens, proves pointwise equality with the powerset cover infimum on clopen inputs, and transfers the bound of 32.

The module also verifies the final assertion of Proposition 3.2. For a submeasure ν dominated by the weighted-cover submeasure, if ν(T) is positive then ν fails uniform exhaustivity. The proof uses uniform exhaustivity to select small-mass fibers along sufficiently large coordinates, then uses the small weighted cost of their common complement to contradict the positive mass of the whole space. The final conditional theorem combines this obstruction with an exhaustive input to obtain a counterexample to the existence of a controlling measure on the product's clopen algebra.

## Recursive covering classes and limit comparison

`Maharam/Recursive.lean` defines prefix replacement, Farah thinness, the recursively added marked clopens at each finite stage, and membership in a limit class through eventual membership along a filter. It uses the weight `2^(-k) * (M(k)/card(I))^α(k)` as displayed in Section 5. The original Farah family is included at each stage. The finite-stage and limit infima are monotone in the starting level, with the known lower bound 32 on the diagonal.

The main comparison theorem shows that a lower bound which holds eventually at the finite stages for a fixed clopen set also holds at the limit. Each finite limit cover has only finitely many marked entries, so their eventual membership conditions can be imposed simultaneously, producing a finite-stage cover with the same cost. This direction works for any nontrivial filter. The formalized construction uses indexed covers, with the Farah and added marked entries indexed separately.

The conditional theorem `counterexample_of_recursive_estimates` gives an exhaustive counterexample on the product clopens from an eventual finite-stage lower bound of 16 at level 1 and exhaustivity of the limit. These are explicit hypotheses and remain to be verified.

## Interval restriction (Lemma 5.2)

`Maharam/Restriction.lean` proves that saturating a prefix preimage by rank cylinders gives a clopen set. It transports each thinness witness through prefix replacement and proves that the pulled-back hole is unchanged, so its mass bound is preserved. The theorem `stageLevel_restrict_interval` restricts a finite-stage marked set to an interval with nonempty retained marks and verifies the exact weight formula from Lemma 5.2. The theorem `restriction_weight_le_twice` bounds the weight by twice the original when at least a quarter of the marks are retained and the exponent is between zero and one half.

## Ordered mark selection

`Maharam/Selection.lean` proves Roberts's selection lemma (Lemma 2.3). It constructs ordered blocks of a prescribed size, one per original mark set, and proves that every original index occurs exactly once. It also proves that an ordered list of thinness intervals admits a point avoiding all associated sets while retaining a prescribed initial prefix. The quantitative mark-count bound derived from the weight formula and the threshold 32 is available as `mark_count_of_weight_lt` for use in the induction step of Theorem 5.1.

## Weighted selection and the avoidance map

`Maharam/Counting.lean` verifies a weighted averaging bound for a family of disjoint coordinate bundles. Nonempty mark sets can meet in at least half their marks at most two different bundles, so some bundle has heavy-entry cost at most twice the total cost divided by the number of choices. The module also proves disjointness for bundles grouped by the columns of a disjoint gap array.

`Maharam/Avoidance.lean` verifies the cylinder-refinement argument of Corollary 5.4 given a sufficiently cheap clopen cover of the pulled-back exceptional set. It constructs one continuous map from ordered local avoidance choices. The map fixes coordinates outside the chosen intervals and its output prefixes depend only on the corresponding input prefixes. It also verifies the local argument in Lemma 5.5 that pulls back a thin set through such a map on an interval of fixed coordinates. The construction of exceptional covers and the global cost bound across the surviving marks remain pending.

## Pullback cost and mark pruning

`Maharam/Pruning.lean` removes marks inside the changed intervals and at most one additional mark per interval. The surviving marks suffice to transfer thinness using the next original mark and the upper-rank monotonicity lemma. If at most half the marks lie in the changed intervals and the mark count is at least four times the interval count, the new entry costs at most the original weight times `4^α`. The module also proves the corresponding pullback bound for Farah-class entries and aggregates entrywise mass bounds over a finite union. Connecting these bounds to the interval-selection and exceptional-cover arguments of Theorem 5.1 is still pending.

## Finite-stage transfer and cover contradiction

The theorem `eventually_finiteStage_lt_of_limitStage_lt` proves Lemma 6.1 by transferring a finite cover with the same cost along the filter. The theorem `sup_ne_top_of_avoidance_pullback` verifies the last contradiction of Theorem 5.1, conditional on avoidance of the exceptional part and a strict surviving pullback mass bound.

## Remaining formalization

The finite-stage lower bound off the diagonal (Theorem 5.1) and the exhaustivity argument for the limit (Section 6) remain open in this project. The separate pathology assertion in Proposition 3.2 and the identification of the product clopen algebra with the binary Cantor clopen algebra are also pending.

## Build

Use Lean 4.19.0 via the included toolchain file. From this directory run:

```sh
lake exe cache get Mathlib.Data.Real.Archimedean Mathlib.Topology.Constructions Mathlib.Topology.Order Mathlib.Topology.Sets.Closeds Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Finset.Lattice.Fold Mathlib.Combinatorics.Hall.Finite
lake build
```

Verified with `lake build` on Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The axiom audit of the named theorems in all nine modules reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Reference

Michel Talagrand, “Maharam's problem,” *Annals of Mathematics* 168 (2008), 981–1009. https://doi.org/10.4007/annals.2008.168.981

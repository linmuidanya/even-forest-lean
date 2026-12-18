# Even linear forests in Lean 4

Partial Lean formalization for Duo-Lei Wang's *Anti-Ramsey Numbers of Linear Forests
with Even-Order Paths*. The [coverage map](COVERAGE.md) follows the later 39-page
checking manuscript under its title *Anti-Ramsey Numbers of Disjoint Even-Order Paths*.

Run `lake build` at the project root with the pinned Lean 4.37.0 toolchain. No Mathlib or
other package is required. Use `import EvenForest` for the original API and all modules.

## Verified scope

The 199 original manuscript statements have **153 checked proofs**,
**43 proofs depending on admissions**, **0 open internal proofs**
and **3 admitted external inputs**. Across all 958 named theorems, 896
check without `sorryAx`. The main theorem still depends on admissions. All definitions
are admission-free. See [the proof ledger](COVERAGE.md#proof-ledger) for individual statuses.

All internal statements have proof bodies. The remaining direct admissions are
cited inputs. The partition formula and spanning criterion, both matching
formulas, the two four-vertex paths, lower bounds in §2, vertex deletion,
both two-edge cases, Lemmas 3.4, 3.5 and 4.2,
and the appendix induction step check without admissions. For spanning hosts,
`isolatedSpanning` proves Theorem 4.1 without a numerical matching formula.
For every even forest containing an order-two component and having total order
`2*m` with `m ≥ 3`, `isolatedPropagation` proves that the excess of the anti-Ramsey
number over `L m n` cannot grow as the host order increases from `2*m` onward.

## Entry point

The main result is [classification](EvenForest.lean). A list gives the orders in vertices
of disjoint, non-induced paths. The anti-Ramsey number maximizes the colors used while
avoiding a rainbow copy. The matching branch requires an actual entry 2 in that list.
[Prelim](EvenForest/Prelim.lean) retains `antiRamsey_matching` with both host regimes.
The original case theorems and combined formula remain in the root module.

[LongPath](EvenForest/LongPath.lean) is shared. The no-isolated-edge branch uses
[Appendix](EvenForest/Appendix.lean), [Cycles](EvenForest/Cycles.lean) and
[Pairs](EvenForest/Pairs.lean). The isolated-edge branch uses
[Spanning](EvenForest/Spanning.lean) and [Blocks](EvenForest/Blocks.lean).

After building, save this check in a Lean file and run `lake env lean <file>`.

```lean
import EvenForest
open EvenForest
#print axioms partitionFormula
#print axioms spanningCriterion
#print axioms kopylovCycle
#print axioms matchingSpanning
#print axioms matchingNonspanning
#print axioms antiRamsey_matching
#print axioms isolatedSpanning
#print axioms forceLongPath
#print axioms forceD
#print axioms isolatedPropagation
#print axioms twoEdgeClassification
#print axioms classification  -- still includes sorryAx
#eval [matchingValue 4 2, matchingValue 5 2, matchingValue 14 7,
       matchingValue 15 7, matchingValue 17 8]  -- [3, 1, 57, 61, 82]
```

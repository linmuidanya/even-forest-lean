# Anti-Ramsey numbers of even-order linear forests

Theorem 1.1 is proved in Lean 4.37.0. Both cases and the combined
formula check without `sorryAx`. No Mathlib or other package is required.

## Build and check

```sh
lake build EvenForest.Main
lake build
lake env lean Check.lean
```

The first target builds the theorem without importing any admitted statements.
The full build includes two additional citations in [Inputs](EvenForest/Inputs.lean)
and emits two expected warnings. [Check.lean](Check.lean) checks the major
results through the original public entry point and fails on any axiom other than
`propext`, `Classical.choice` or `Quot.sound`.

## Theorem 1.1

[Main](EvenForest/Main.lean) proves the classification for a list of at least
two even path orders with sum `2*m ≤ n`. Each order counts vertices.
The anti-Ramsey number is the maximum number of colors avoiding a rainbow copy.

* If an actual order-two component occurs, the value equals the anti-Ramsey
  number of an `m`-edge matching. [Prelim](EvenForest/Prelim.lean) gives
  the numerical formula for spanning and larger hosts. In particular the
  two-edge values are 3 at order 4 and 1 at every larger order.
* Otherwise the value is `max (C m) (L m n)`. The proof reduces to two paths
  and uses the even-path argument of [Appendix A](EvenForest/Appendix.lean).

```lean
import EvenForest
open EvenForest

#check classification
#check antiRamsey_even_linear_forest
#print axioms antiRamsey_no_isolated_edge
#print axioms antiRamsey_has_isolated_edge
#print axioms classification
#print axioms antiRamsey_even_linear_forest
```

## Scope

The [coverage map](COVERAGE.md) follows version 4 of the 39-page
*Anti-Ramsey Numbers of Disjoint Even-Order Paths*. It records a domain
correction to `outsideSearch` and links each original statement to its proof.

**196 of 199** original statements and **1032 of 1035** named
theorems including helpers check without admissions. The two open citations are
`cycleFormula` and `suzukiForest`. The numerical corollary `cycleSmallValues`
depends on the first. None of these three occurs in the proof of the main theorem.
All definitions are free of admissions.

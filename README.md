# Even linear forests in Lean 4

Statement-and-dependency pass for Duo-Lei Wang's *Anti-Ramsey Numbers of Linear Forests
with Even-Order Paths*. The [coverage map](COVERAGE.md) follows the later 39-page
checking manuscript under its title *Anti-Ramsey Numbers of Disjoint Even-Order Paths*.

Run `lake build` at the project root with the pinned Lean 4.37.0 toolchain. No Mathlib or
other package is required. Use `import EvenForest` for the original API and all modules.
Every one of the 199 theorem bodies is intentionally `by sorry`, including the external
inputs. Building checks elaboration only. The definitions contain no admissions.

The main result is [classification](EvenForest.lean). A list gives the orders in vertices
of disjoint, non-induced paths. The anti-Ramsey number maximizes the colors used while
avoiding a rainbow copy. The matching branch requires an actual entry 2 in that list.
[Prelim](EvenForest/Prelim.lean) retains `antiRamsey_matching` with both host regimes.
The original case theorems and combined formula remain in the root module.

[LongPath](EvenForest/LongPath.lean) is shared. The no-isolated-edge branch uses
[Appendix](EvenForest/Appendix.lean), [Cycles](EvenForest/Cycles.lean) and
[Pairs](EvenForest/Pairs.lean). The isolated-edge branch uses
[Spanning](EvenForest/Spanning.lean) and [Blocks](EvenForest/Blocks.lean).

The original arithmetic examples can be checked without proving any statements.
Run the following in a file imported via `lake env lean`.

```lean
import EvenForest
open EvenForest
#eval [matchingValue 4 2, matchingValue 5 2, matchingValue 14 7,
       matchingValue 15 7, matchingValue 17 8]  -- [3, 1, 57, 61, 82]
```

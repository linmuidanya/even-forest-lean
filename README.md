# Anti-Ramsey numbers of disjoint even-order paths

[Compare Theorem 1.1 with Lean](THEOREM.md) · [Three-page PDF](Theorem-1.1.pdf) · [Manuscript coverage](COVERAGE.md) · [Proof source](EvenForest/Main.lean#L56)

Theorem 1.1 gives the maximum number of colors in an edge-coloring of $K_n$ that avoids a rainbow copy of a given forest. The forest has at least two even-order paths, totaling $2m$ vertices, and $n\ge 2m$. Order counts vertices.

| Does the forest have a component of order two? | Answer |
|---|---|
| [Yes](EvenForest/Main.lean#L33) | The value for a matching of $m$ edges, including the [spanning exceptions](EvenForest/Prelim.lean#L352). |
| [No](EvenForest/Main.lean#L22) | $\max\{\binom{2m-2}{2}+1,\ (m-2)n-\binom{m-1}{2}+1\}$. |

For example, in $K_8$ the forest $P_2\cup P_6$ gives 14 colors. Two copies of $P_4$ give 16. The [comparison](THEOREM.md) explains the split, the arithmetic and the proof branches.

## Verify the project

Use Lean 4.37.0 as pinned in [lean-toolchain](lean-toolchain). The project needs no Mathlib or other packages. From a clean checkout run

```sh
lake build
lake env lean Check.lean
lake env leanchecker --fresh -v EvenForest
```

The default target imports every proof module. [Check.lean](Check.lean) prints the main types and transitive axiom lists, checks boundary values and rejects missing modules, project axioms and any dependency beyond `propext`, `Classical.choice` and `Quot.sound`. The last command replays the full import in a fresh Lean kernel.

## Read the statements

```lean
import EvenForest
open EvenForest

#check classification
#check classification_expanded
#check antiRamsey_even_linear_forest
#check classification_maximum
#print axioms classification
```

* [`classification`](EvenForest/Main.lean#L56) is the comparison printed in Theorem 1.1.
* [`classification_expanded`](EvenForest/Main.lean#L66) spells out the hypotheses and arithmetic in the paper’s order.
* [`antiRamsey_even_linear_forest`](EvenForest/Main.lean#L41) evaluates the matching case.
* [`classification_maximum`](EvenForest/Main.lean#L84) proves the answer is attained and bounds every avoiding coloring.

## Scope

All 199 statements in the [coverage map](COVERAGE.md) have checked proofs, including the two standalone results on cycles and color deletion. The project audit found no admissions. The map records the positive-order correction to the internal lemma `outsideSearch`. Theorem 1.1 keeps its original hypotheses.

The reference is the 39-page saved v4 of *Anti-Ramsey Numbers of Disjoint Even-Order Paths*, dated 16 December 2026. The [source hashes](COVERAGE.md#manuscript-coverage) identify the files compared. Submission portal copies were not checked.

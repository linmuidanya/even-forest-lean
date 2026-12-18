# Even Linear Forests in Lean

Statement-only Lean 4 formalization of Duo-Lei Wang's *Anti-Ramsey Numbers of Linear Forests with Even-Order Paths*. Here P_k has k vertices; the anti-Ramsey number is the maximum number of colors in a coloring of K_n with no rainbow copy. A copy is not required to be induced.

The file EvenForest.lean defines the host, a rainbow copy, and the anti-Ramsey number. It states the matching formula and both branches for a disjoint union of at least two even-order paths (with and without a single-edge component). The matching branch explicitly distinguishes the spanning exceptions.

Run `lake build` with Elan installed. There are no Mathlib dependencies. The four theorem proofs intentionally use `sorry`; a successful build checks elaboration and the arithmetic examples, not the mathematical proofs. No proof search or CI is configured.

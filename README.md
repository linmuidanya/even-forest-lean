# Anti-Ramsey Numbers of Linear Forests with Even-Order Paths

Lean 4 formalization of Theorem 1.1 of Duo-Lei Wang's [*Anti-Ramsey Numbers of Linear Forests with Even-Order Paths*](https://arxiv.org/abs/2612.35802). The theorem determines the exact anti-Ramsey number of a disjoint union of at least two even-order paths on every admissible complete host.

## Related research

| Family | Paper | Lean repository | Proof blueprint |
|---|---|---|---|
| Even-order paths | [arXiv:2612.35802](https://arxiv.org/abs/2612.35802) | [even-forest-lean](https://github.com/linmuidanya/even-forest-lean) | [Interactive blueprint](https://linmuidanya.github.io/even-forest-lean/) · [Dependency graph](https://linmuidanya.github.io/even-forest-lean/dep_graph_document.html) |
| Odd-order paths | [AI-assisted working draft (PDF)](https://github.com/linmuidanya/odd-forest-lean/blob/main/Odd-Linear-Forests-AI-Assisted-Working-Draft.pdf) | [odd-forest-lean](https://github.com/linmuidanya/odd-forest-lean) | [Proof blueprint](https://github.com/linmuidanya/odd-forest-lean/blob/main/BLUEPRINT.md) · [Coverage](https://github.com/linmuidanya/odd-forest-lean/blob/main/COVERAGE.md) |
| Mixed odd- and even-order paths | [AI-assisted working draft (PDF)](https://github.com/linmuidanya/mixed-forest-lean/blob/main/Mixed-Linear-Forests-AI-Assisted-Working-Draft.pdf) | [mixed-forest-lean](https://github.com/linmuidanya/mixed-forest-lean) | [Proof map](https://github.com/linmuidanya/mixed-forest-lean/blob/main/BLUEPRINT.md) · [Coverage](https://github.com/linmuidanya/mixed-forest-lean/blob/main/COVERAGE.md) |

Here the order of a path means its number of vertices. The Odd and Mixed formalizations build on pinned versions of the EvenForest Lean package. Neither their manuscripts nor their formalizations have undergone human review. The working drafts are public on the basis of the author's confidence in the separate machine-checked Lean results; final manuscripts will be released after the author's personal review.

## Start here: the even-forest theorem

- [Two-page paper/Lean comparison](Theorem-1.1.pdf) and [standalone theorem explanation](THEOREM.md).
- [Formal theorem](EvenForest/Main.lean#L56-L62) and [proof ledger](COVERAGE.md).
- [Interactive proof blueprint](https://linmuidanya.github.io/even-forest-lean/), [dependency graph](https://linmuidanya.github.io/even-forest-lean/dep_graph_document.html), and [blueprint build instructions](blueprint/src/README.md).
- [Verification and arithmetic checks](Check.lean).

## Detailed paper-to-Lean comparison

**Finding.** The two cases in Theorem 1.1 on page 2 agree with [`classification`](EvenForest/Main.lean#L56). The reference is the 39-page *Anti-Ramsey Numbers of Disjoint Even-Order Paths*, saved `Disjoint-Even-Order-Paths.tex` v4, 16 December 2026, lines 550–558. The [source hashes](COVERAGE.md#manuscript-coverage) identify the compared files. No submission portal copy was checked.

## What the theorem says

The forest has at least two paths of even order and $2m$ vertices in total. For every $n\ge 2m$, the maximum number of colors avoiding a rainbow copy in $K_n$ is determined by one question.

```mermaid
flowchart TD
  A{"Does F have a component of order 2?"}
  A -->|Yes| B["Compare with m disjoint edges"]
  A -->|No| C["Reduce to two paths and use the lower bound"]
  B --> D["AR(n, mP₂)"]
  C --> E["max(Cₘ, Lₘ(n))"]
  D --> F["classification · Theorem 1.1"]
  E --> F
  D --> G["Evaluate the matching number"]
  E --> H["antiRamsey_even_linear_forest"]
  G --> H
  F --> I["Expanded statement"]
  H --> J["Attainment and upper bound"]
```

* **Yes.** [`isolatedForest`](EvenForest/Blocks.lean#L1810) separates the [spanning case](EvenForest/Spanning.lean#L1238) from [larger hosts](EvenForest/Blocks.lean#L1795). It gives the [matching comparison](EvenForest/Main.lean#L33).
* **No.** [`splitExists`](EvenForest/Packing.lean#L245) and [`concatenate`](EvenForest/Packing.lean#L264) allow the [two-path theorem](EvenForest/Pairs.lean#L870) to give the upper bound. The [lower bound](EvenForest/Cycles.lean#L23) gives [equality](EvenForest/Main.lean#L22).

Lean exports the following statement. The proof term is omitted here.

```lean
theorem classification (n m : Nat) (F : List Nat)
    (hF : IsEvenLinearForest F) (hOrder : F.sum = 2*m) (hn : 2*m ≤ n) :
    antiRamsey n F =
      if 2 ∈ F then antiRamsey n (matching m) else max (C m) (L m n)
```

[`classification_expanded`](EvenForest/Main.lean#L66) proves the same result with the hypotheses, matching and arithmetic written out. [`antiRamsey_even_linear_forest`](EvenForest/Main.lean#L41) evaluates the matching branch using [`antiRamsey_matching`](EvenForest/Prelim.lean#L361). This last step uses the matching formulas from lines 524–535 and 589–609.

[`classification_maximum`](EvenForest/Main.lean#L84) removes the maximum scan from the conclusion. For the numerical answer $q$, it proves both that some avoiding coloring uses exactly $q$ colors and that every avoiding coloring uses at most $q$.

## Check the translation

| Manuscript | Lean interpretation |
|---|---|
| $F$ is a disjoint union of $k\ge 2$ even-order paths | [`IsEvenLinearForest F`](EvenForest/Basic.lean#L51) requires `2 ≤ F.length` and `∀ k ∈ F, 2 ≤ k ∧ k % 2 = 0`. The bound variable in the second test is a path order. Repeated orders are allowed. A [permutation](EvenForest/Packing.lean#L148) just reorders components. |
| $\lvert V(F)\rvert=2m$ and $n\ge 2m$ | The arguments quantify over all natural $n,m$ and lists $F$. The sum counts vertices. Both equality and strict inequality in the host bound are included. The assumptions imply $m\ge2$, and $m\ge4$ if every component has at least four vertices. |
| $P_t$ has $t$ vertices | [`IsCopy`](EvenForest/Basic.lean#L30) matches list lengths to the orders and requires the flattened vertex list to have no duplicates. Each path has distinct vertices, and different paths are disjoint. |
| A rainbow copy in $K_n$ | [`Edge n`](EvenForest/Basic.lean#L13) encodes each unordered pair of distinct vertices of `Fin n` once. [`HasRainbowCopy`](EvenForest/Basic.lean#L35) checks colors on consecutive pairs, with no repetition anywhere in the forest. Extra edges in the host impose no constraints. The copy is non-induced. |
| Maximum number of colors in an avoiding coloring | [`antiRamsey`](EvenForest/Basic.lean#L45) ranges over all colorings by natural labels and counts distinct colors actually used. [`colorCap`](EvenForest/Finite.lean#L127) proves the $n^2$ search bound suffices. [`arBound`](EvenForest/Finite.lean#L142) and [`arWitness`](EvenForest/Finite.lean#L152) characterize the maximum. One color always avoids the forest here because it has at least two edges. The forcing [threshold](EvenForest/Finite.lean#L190) is one higher. |
| An isolated edge is a whole component | `2 ∈ F` tests a list entry. A longer path contains an edge but does not trigger the test. [`matching m`](EvenForest/Packing.lean#L11) is exactly `List.replicate m 2`. |

The statement concerns complete-host colorings. A [representative](EvenForest/Graph.lean) in the proof selects one edge per used color. The predicate `everyMin` quantifies over **every** representative, while `connectedRep` asks for one connected representative. Neither restricts the theorem's domain.

## Check every numerical case

Write $B(t)=\binom{t}{2}$. The [Lean definitions](EvenForest/Basic.lean#L54-L68) use

$$
K_m=B(2m-3)+1,\quad C_m=B(2m-2)+1,\quad L_m(n)=(m-2)n-B(m-1)+1.
$$

| Components and host | Paper value | Lean evaluation |
|---|---|---|
| No $P_2$ component, $n\ge 2m$ | $\max(C_m,L_m(n))$ | `max (C m) (L m n)` |
| A $P_2$ component, $m=2$, $n=4$ | $3$ | `matchingValue 4 2 = 3` |
| A $P_2$ component, $m=2$, $n\ge5$ | $1$ | `matchingValue n 2 = 1` |
| A $P_2$ component, $3\le m\le6$, $n=2m$ | $\max(K_m+1,L_m(2m))$ | `L m n` |
| A $P_2$ component, $m\ge7$, $n=2m$ | $\max(K_m+1,L_m(2m))$ | `K m + 1` |
| A $P_2$ component, $m\ge3$, $n>2m$ | $\max(K_m,L_m(n))$ | `max (K m) (L m n)` |

**Arithmetic.** Consecutive integers have even product, so `chooseTwo` divides exactly. The hypotheses give $m\ge2$ and $m-1\le n$. Thus

$$
B(m-1)=(m-1)(m-2)/2 \le (m-2)n.
$$

The difference is nonnegative even before adding one. Lean can safely compute `(m-2)*n + 1 - chooseTwo (m-1)`. See [`linearIdentity`](EvenForest/Prelim.lean#L286) and the explicit [reordering proof](EvenForest/Main.lean#L72-L80). For the spanning comparison, $2(K_m+1-L_m(2m))=m^2-9m+16$ over the integers. This is negative at $3,4,5,6$ and positive and increasing from $7$ onwards. [`matchingBranches`](EvenForest/Prelim.lean#L352) proves the split in Lean.

**Boundary examples.** For $n=8$ the orders `[2,6]` give 14, while `[4,4]` give 16. Only the first list has a component of order two. At $m=7$ the matching values for $n=14$ and $15$ are 57 and 61. The guards in [Check.lean](Check.lean) test these arithmetic branches.

## Scope and evidence

The [`outsideSearch`](EvenForest/Blocks.lean#L1315) correction is local to §4.1, lines 1830–1845. The helper now requires $1\le m$, already implied by $m\ge7$ there. At zero, a nonempty path of order zero is impossible, so its no-path premise is vacuous. A triangle with a pendant vertex then contradicts the claimed search depth bound. **Theorem 1.1 has no added premise.**

The comparison above is a reading of v4 against the formal definitions. Lean checks proof terms against those definitions. To reproduce the machine checks, start from a clean checkout of the [proof commit](https://github.com/linmuidanya/even-forest-lean/commit/143696a67b2fd952bdbd4b5dba2f0262be00cd1d) with Lean 4.37.0 as pinned in [lean-toolchain](lean-toolchain). The project needs no Mathlib or other packages.

```sh
lake build
lake env lean Check.lean
lake env leanchecker --fresh -v EvenForest
```

[`Check.lean`](Check.lean) uses `import EvenForest` to print theorem types and transitive axiom lists. It inspects every declaration from every project module, including generated and private declarations. It also checks that every Lean file under `EvenForest/` is imported. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The final command replays the full imported environment in a fresh Lean kernel. Results at `143696a67b2fd952bdbd4b5dba2f0262be00cd1d` were a clean build, zero unexpected dependencies across 5,535 declarations in 49 project modules and a successful replay.

An optional `lake check --paranoid --json` attempt stopped in Bubblewrap during sandbox setup on the verification machine. No external checker ran. The fresh Lean kernel replay above completed separately.

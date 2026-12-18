# Lean blueprint

[Read the blueprint](https://linmuidanya.github.io/even-forest-lean/) · [Dependency graph](https://linmuidanya.github.io/even-forest-lean/dep_graph_document.html) · [Statement comparison](../../THEOREM.md)

This is a web blueprint made with [Patrick Massot’s leanblueprint](https://github.com/PatrickMassot/leanblueprint). The LaTeX in [web.tex](web.tex) groups 63 declarations into 46 nodes. It covers the two branches, the matching formula and selected supporting results. See [the coverage map](../../COVERAGE.md) for the full ledger.

Each arrow points from a prerequisite to a result. Select a node for its statement and Lean links. The graph omits transitively redundant arrows. The article retains the listed dependencies and has a proof sketch under each result. Node numbers are local to the blueprint.

## Build and check

Start from a Git checkout of this repository with the pinned Lean toolchain, Python 3.12 and Graphviz. In the repository root run

```sh
python3 -m venv .lake/blueprint-env
. .lake/blueprint-env/bin/activate
python -m pip install -r blueprint/src/requirements.txt
python blueprint/src/build.py
python -m http.server 8000 --bind 127.0.0.1 --directory blueprint/web
```

Open [the local site](http://127.0.0.1:8000/). The graph uses WebAssembly and needs HTTP. Typesetting uses MathJax from jsDelivr.

The build runs `leanblueprint web` and reads the resulting `blueprint/lean_decls`. The project has no Lake executable named `checkdecls`. Instead, the default build runs `lake build` and `lake env lean Check.lean`, then imports `EvenForest` in Lean. It checks each name against the imported project constants. For every listed dependency at least one declaration in the dependent group must reach a declaration in the prerequisite group through types or proof terms. The check also verifies that the symbolic comparison does not use the final matching evaluation or the separate cycle and Suzuki results.

The renderer replaces doc-gen4 links with links to the corresponding GitHub source lines at the checkout commit. Use a clean checkout for published links. The Pages workflow uses `--web-only` for rendering and link checks. It does not run Lean. Run the full check locally when editing the blueprint. Lean does not check the explanatory prose or the completeness of this selection of lemmas.

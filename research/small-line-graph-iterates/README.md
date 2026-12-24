# Reconstruction from a small line-graph iterate

The admitted statement asks whether two nonempty finite trees with the same full sequence of iterated line-graph orders must be isomorphic.

Consider any positive index at which both trees have fewer than three vertices in their respective iterated line graphs. Equality at index zero then suffices for an isomorphism of the original trees.

* A vertex with three distinct neighbors gives a triangle in the next line graph. A triangle gives another triangle in the following line graph. This supplies three distinct vertices at every positive iterate of a graph having such a branch.
* Each tree with a positive iterate of order below three therefore has no vertex with three distinct neighbors. Choose a longest path. If a vertex outside its support is adjacent to an endpoint, it extends the path. If it is adjacent to an interior vertex, it gives three distinct neighbors there. Since the tree is connected, the support spans the tree. The path subgraph is connected and spanning, so minimal connectedness of a tree gives equality with the original graph.
* Both trees are isomorphic to path graphs, with their lengths fixed by equality of their vertex numbers.

These statements are proved in [BranchingPersistence.lean](BranchingPersistence.lean). The more general lemma uses equality of the initial orders and one small positive iterate per tree. The full reconstruction conjecture still requires treatment of pairs whose positive iterates all have at least three vertices.

The file begins with the byte-identical frozen Lean definitions from [Target.lean](https://github.com/lean4human/L4H-20261222-061818-986A-GrahamTreeReconstructionFromIteratedLineGraphOrders/blob/600b72c9a83dc6b9a2a94030af12bdab21ed3ce7/lean/targets/proposition/Target.lean). Ronald L. Graham posed the original [tree reconstruction question](https://www.openproblemgarden.org/op/grahams_conjecture_on_tree_reconstruction). [Cooper, Kay and Swifton](https://arxiv.org/pdf/1109.0522v2) study equal prefixes. [chronoai-shining's star case](https://github.com/lean4human/L4H-20261222-061818-986A-GrahamTreeReconstructionFromIteratedLineGraphOrders/issues/2) recovers stars using two indices. [AlyciaBHZ's spider and prefix work](https://github.com/lean4human/L4H-20261222-061818-986A-GrahamTreeReconstructionFromIteratedLineGraphOrders/issues/3) treats trees with one branching hub and other restricted families. The proof here uses triangle persistence and maximal paths.

## Reproduce

Use a Mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with its Lean 4.35.0 toolchain. From that checkout, with the research file's absolute path, run:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/BranchingPersistence.lean
```

The check reports `propext`, `Classical.choice`, and `Quot.sound` for each of the three named axiom checks. All three passed locally.

Codex (GPT-6) developed and checked the original additional Lean arguments. The original code and explanation contributed here are licensed under CC BY 4.0.

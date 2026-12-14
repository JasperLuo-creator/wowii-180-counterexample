# What the Lean certificate proves

Use Lean 4.36.0 with its standard library. From the project root run

~~~sh
python verify.py --lean
~~~

The driver gives Lean a temporary output directory, checks the literal graph data against [g81.edges](../data/g81.edges), builds the imports in order, treats warnings as errors, and checks the printed axiom reports. Run the full independent tests with `python verify.py --full --lean`. The final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. There are no placeholder proofs or calls to native_decide.

## Finite statement

[Counterexample.lean](Counterexample.lean) proves

~~~lean
theorem counterexample : ¬ RelaxedComparison
~~~

on the specific 81-vertex graph. Its statement is closed. The three explicit edge lists are proved equal after converting finite indices to natural numbers. The vertex universe is $0,\ldots,80$.

The comparison says that for every independent set $I$ and every root with a shortest-distance function $d$, there exist vertex and edge variables $s,t$ meeting the constraints below, and a proper partial two-colouring $f$, with

$$1+|I|+|\{v:d(v)\text{ even}\}|\le 81-\sum_i s_i+|\{i:f(i)\ne0\}|.$$

The theorem refutes this even when the variables can depend on the root and independent set. It uses the root 0 and the explicit independent set of order 50.

## Why the original conjecture implies this comparison

On any graph with 81 vertices satisfying the original inequality, choose a maximum-leaf spanning tree and a maximum induced bipartite subgraph. A proper colouring of that subgraph, extended by 0 elsewhere, gives $f$. Take $s_i=1$ precisely at the non-leaves of the tree, and mark its edges between two non-leaves by $t_{ij}=1$ in the order used in the edge list. Set other entries to zero.

The non-leaves dominate since a leaf cannot be adjacent to another leaf in a tree of more than two vertices. The path between two non-leaves has only non-leaves internally, so the marked edges form a tree on the marked vertices. Thus all six conditions of `Tree81.Valid` hold.

1. The values $s_i$ are natural numbers at most 1.
2. Each $t_{ij}$ is bounded by both endpoint values.
3. Every closed neighbourhood contains a marked vertex.
4. The number of marked edges plus one equals the number of marked vertices.
5. Whenever marked vertices are on opposite sides of a cut, the marked tree uses a crossing edge. The inequality is vacuous if one endpoint is unmarked.
6. On each duplicate-free list $A$ of vertices the marked edges induce a forest. Their count plus $s_i$ is at most the number of marked vertices in $A$ for any $i\in A$. This includes an empty marked intersection.

Consequently $81-\sum s_i=L_s$, and the number of nonzero colours is $b$. Using the maxima $\alpha,M$ bounds the expression on the left for every $I,d$. This proves the implication, so failure of the comparison disproves the conjecture. Only this direction is needed.

## Proof files

* [Witness.lean](Witness.lean) defines the finite graph, walks, shortest distances and independent sets. It proves connectedness via explicit shortest paths, certifies the independent set, and proves the exact maxima $\alpha=50$, $M=62$. Its upper bounds use a partition into cliques and disjoint closed neighbourhoods.
* [Accounting.lean](Accounting.lean) proves `Bipartite81.bipartiteBound` for an arbitrary assignment of 0, 1 or 2 on the graph, with 0 meaning absent. It uses clique and odd-cycle bounds. The same file contains an earlier conditional version of the connected-domination arithmetic. The final theorem uses the stronger, independent result from Tree.lean.
* [Tree.lean](Tree.lean) proves `Tree81.treeBound` directly from the six constraints, hence $\sum s_i\ge37$. It uses the cut at each private leaf, cuts separating the output vertices, clique forest bounds and the two cycle bounds on each four-vertex path with its two label vertices. The local calculation splits on six vertex bits. The last theorem sums the resulting inequalities. The list of local cuts in the proof is specialized to this graph.
* [Counterexample.lean](Counterexample.lean) combines the bounds, including equality of the input data, into a certificate of impossibility. The numerical contradiction is $113\le112$.
* [TwoPaths.lean](TwoPaths.lean) and [Direct.lean](Direct.lean) give two further checks of the path lemma from the paper. The latter computes all 2,048 cases from the 11-vertex neighbourhood masks. They are independent cross-checks and are not imported by Counterexample.lean.

## Scope

The finite encoding is standalone. The elementary translation from an ordinary spanning tree and induced bipartite subgraph to the variables is given above in mathematical prose. The separate [mathlib verification](../formal-conjectures/README.md) bridges this encoding to the definitions used in the Google DeepMind statement. The proof for arbitrary $k$ is in [PROOF.md](../PROOF.md). The two Lean verifications concern the 81-vertex instance; the proof of the infinite family is in the manuscript.

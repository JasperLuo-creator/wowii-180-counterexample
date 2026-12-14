# A counterexample to Graffiti.pc conjecture 180

**Jasper Luo · 14 December 2026**

[Full proof](PROOF.md) · [中文论文](Graffiti180-CN.pdf) · [中文说明](README.zh-CN.md) · [81-vertex graph](data/g81.edges) · [Lean verification of the original statement](formal-conjectures/README.md) · [Standalone certificate](lean/README.md) · [Sources and scope](SOURCES.md)

Written on the Wall II, conjecture 180, asks whether every finite connected simple graph on at least two vertices satisfies

$$ L_s(G)+b(G)\ge 1+\alpha(G)+\max_v |\{w : \operatorname{dist}(v,w)\text{ is even}\}|. $$

Here $L_s$ is the maximum number of leaves of a spanning tree, $b$ is the maximum order of an induced bipartite subgraph, and $\alpha$ is the independence number. The maximum on the right is denoted by $M$. Distance zero counts.

The graph [g81.edges](data/g81.edges) has 81 vertices and 115 edges. Its exact values give

$$ 44+68=112<113=1+50+62. $$

The [paper](PROOF.md) proves a stronger result. For every positive integer $k$ a graph on $3+78k$ vertices has $L_s=2+42k$, $b=3+65k$, $\alpha=2+48k$ and $M=2+60k$. The deficit is exactly $k$. The proof is elementary and does not require software.

| Input | Vertices | Edges | $L_s$ | $b$ | $\alpha$ | $M$ | RHS minus LHS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [g81](data/g81.edges) | 81 | 115 | 44 | 68 | 50 | 62 | 1 |
| [g159](data/g159.edges) | 159 | 232 | 86 | 133 | 98 | 122 | 2 |
| [g97](data/g97.edges) | 97 | 147 | 60 | 84 | 66 | 78 | 1 |
| [g191](data/g191.edges) | 191 | 296 | 118 | 165 | 130 | 154 | 2 |

The last two inputs preserve an earlier, denser variant. Each path vertex there also has a separate two-edge connection to each of the two $t,o$ vertices of the other pair on its own path. The proof of the theorem uses the first construction only.

## Lean verification against the original statement

The [mathlib verification](formal-conjectures/README.md) uses the definitions in Google DeepMind’s Formal Conjectures project. Lean proves the 81-vertex graph is connected, the left side is at most 112, and the right side is at least 113. The final theorem is [`WOWII180.refutes_original_statement`](formal-conjectures/local180/TreeBridge180.lean). The unbounded family is proved in the manuscript.

## Reproduce

Use Python 3.10 or newer. Graph verification uses only the standard library. Run from the project root.

~~~sh
python independent.py data/g81.edges
python verify.py --full
python verify.py --full --lean
~~~

The last command also requires Lean 4.36.0, pinned in [lean/lean-toolchain](lean/lean-toolchain). No mathlib download is required. The [verification log](VERIFICATION.txt) records a clean run. The optional [Chinese PDF source](render_cn.py) uses ReportLab and fonts listed at the top of the file on Windows. It is separate from the proof checks.

* [independent.py](independent.py) uses only undirected edge pairs. It computes the two colouring optima by variable elimination, the maximum even count by breadth-first search from every vertex, and the minimum connected dominating set by enumerating choices after reducing the degree-two vertices. Its connected-domination routine needs a pendant vertex. It recovers optimal witnesses as well as values. Large unrelated graphs can require exponential time.
* [test_independent.py](test_independent.py) compares that solver with direct subset enumeration on all 15,152 connected labelled graphs of orders three through six having a pendant vertex, and 250 further seeded examples.
* [construct.py](construct.py) regenerates the edge lists and CSV files. The vertex sets $Q,S,I,D,B$ and the rooted layers appear in [g81.csv](data/g81.csv). $I,D,B$ are explicit optimal witnesses for independence, connected domination and induced bipartiteness. The endpoint numbers are zero-based. Every edge appears once.
* [rebuild.py](rebuild.py) constructs the graph in a different order and checks every edge, the layers, an alternative connected dominating set, and all 2,048 selections in the two-path lemma. [independent97.py](independent97.py) does the corresponding checks on the earlier graph.
* [verify.py](verify.py) checks the raw optima, constructs spanning trees attaining the leaf bounds, compares independently rebuilt graphs, tests larger instances and optionally compiles all Lean files. Additional large cases test witnesses only.
* [Counterexample.lean](lean/Counterexample.lean) proves that a finite relaxation of the conjectured comparison fails on the explicit graph. The [certificate explanation](lean/README.md) gives the mathematical implication from the original question and states the limits of formalization.

The manuscript and software are AI-assisted. The claim concerns the original inequality. Earlier work on a prescribed maximum colour class is distinct.

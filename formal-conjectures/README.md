# Graffiti.pc 180: Lean verification against the original Formal Conjectures definitions

This verification reuses Jasper Luo's 81-vertex graph and finite certificate at
[JasperLuo-creator/wowii-180-counterexample](https://github.com/JasperLuo-creator/wowii-180-counterexample/tree/f13083fa3080773592cc44c6c907b41eb0827e81).
It targets the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/1cb942dd555764d5e0f3e6c52f8fe9410107b3c8/FormalConjectures/WrittenOnTheWallII/GraphConjecture180.lean)
and uses the same definitions. It does not import or rely on the upstream placeholder theorem.

## Reproduce

Install elan, then check out the pinned revision:

    git clone https://github.com/google-deepmind/formal-conjectures.git
    git -C formal-conjectures checkout 1cb942dd555764d5e0f3e6c52f8fe9410107b3c8
    bash verify.sh formal-conjectures

The checkout pins Lean 4.33.1 and mathlib revision
0df444a360eaa60ab8c11dca51a86af692955474. The first run downloads mathlib's build cache.
The script does not change tracked files or post to GitHub.

- Witness, Accounting, Tree, and Counterexample are unchanged from the pinned research repository.
- Bridge180 constructs a mathlib SimpleGraph, proves connectivity, and establishes the lower
  bound 113 for the right side and upper bound 68 for the induced-bipartite term.
- Counting180 matches the natural-number encoding to mathlib finite vertex and edge counts.
- TreeBridge180 supplies the tree bound and states the final strict failure of the upstream
  inequality on G.

Only the 81-vertex instance is in scope. This bundle does not formalize the unbounded family.

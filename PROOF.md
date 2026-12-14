# An 81-vertex counterexample and unbounded violations of Graffiti.pc 180

Research preprint, 14 December 2026. The proof is self-contained. See [sources](SOURCES.md) for the precise problem statement and prior work.

For a finite connected simple graph $G$, let $L$ be the maximum number of leaves of a spanning tree, $b$ the maximum order of an induced bipartite subgraph, $\alpha$ the independence number and $M$ the maximum number of vertices at even distance from a root, counting the root itself.

**Theorem.** For each positive integer $k$ there is a finite connected simple graph $G_k$ with
$$
\begin{aligned}
 |V(G_k)|&=3+78k, & L&=2+42k,\\
 b&=3+65k, & \alpha&=2+48k,\qquad M=2+60k.
\end{aligned}
$$

Consequently
$$
 L+b=5+107k<5+108k=1+\alpha+M.
$$
In particular $G_1$ has 81 vertices and satisfies $44+68=112<113=1+50+62=1+\alpha+M$. The shortfall in the proposed inequality is exactly $k$. The proof uses only a counting argument and a lemma on two four-vertex paths.

## 1. Construction

A **port** between two vertices means a new vertex adjacent to precisely those two. A **leaf** on a vertex means a new vertex adjacent only to it. All requested vertices are distinct unless they have already been named. Only the specified edges are present.

Start with a vertex $q$, its leaf $r$, and a vertex $z$. Construct $k$ copies of the following configuration. Names inside a copy are local to it. Use indices $j,i\in\{0,1\}$ and $\ell\in\{0,1,2\}$.

* Introduce vertices $d,y,b_0,b_1,b_2$ and make them a clique. Put a port between $q$ and $d$. Add vertices $v_\ell$ and edges $b_\ell v_\ell$.
* For each $j$, introduce vertices $a_j,u_j$ and the edge $a_j u_j$. Add an induced path $W_j$ with vertices $w_{j0},w_{j1},w_{j2},w_{j3}$ in that order. Both endpoints have label $j$ and both internal vertices have label 2. Join each vertex of label $\ell$ to $v_\ell$. There are no edges between the two paths. Write $W=W_0\cup W_1$ in this copy.
* For each $(j,i)$ add four vertices $p_{ji},t_{ji},o_{ji},x_{ji}$. In the rest of this item suppress the indices on these four vertices. Add the direct edges $u_j x$ and $xo$, and put ports between $q,p$, between $p,t$ and between $p,x$. The associated pair of path vertices is $w_{j,2i},w_{j,2i+1}$. For **each** vertex $w$ of the pair put a port between $t,w$ and a port between $o,w$.

Make $\{q,z\}$ together with all $2k$ vertices of type $a$ across **all** copies a single clique.

Let $Q$ consist of $q$ and all vertices of types $d,p,t,o$. Put a private leaf on every member of $Q$ other than $q$, whose leaf is already $r$. Let $S$ consist of all leaves, all ports, $z$ and all vertices of type $y$. Let $T$ consist of all vertices of types $u,v$.

We have $|Q|=1+13k$. There are $1+13k$ leaves, $29k$ ports and $1+k$ vertices of types $z,y$, so $|S|=2+43k$. Outside $Q\cup S$ each copy has $2+3+2+4+3+8=22$ vertices of types $a,b,u,x,v,w$ respectively. The stated order follows.

## 2. Distances and independence

The distance layers from $r$ are shown below. Indices and copy identifiers are suppressed.

| Layer | Vertices |
| --- | --- |
| 0 | $r$ |
| 1 | $q$ |
| 2 | $z$, the $a$ vertices and the ports from $q$ to $d,p$ |
| 3 | $d,p,u$ |
| 4 | leaves on $d,p$, the $y,b,x$ vertices, and the ports from $p$ to $t,x$ |
| 5 | $t,o,v$ |
| 6 | $w$, leaves on $t,o$ and the ports from $t,o$ to $w$ |

Every nonroot vertex has a neighbour one layer closer to $r$. No edge changes the layer by more than one. This proves connectivity and verifies the distances. The odd layers are precisely $Q\cup T$, of total size $1+18k$. Hence $M\ge 2+60k$.

In fact every root has at least $|Q|+|T|$ vertices at odd distance. Each member of $Q$ and its private leaf have distances of opposite parity. In addition, the closed neighbourhoods of the vertices of $T$ are pairwise disjoint and avoid all those pairs. Indeed, each $u_j$ sees only its own $a_j,x_{j0},x_{j1}$, and each $v_\ell$ sees only its own $b_\ell$ and the path vertices with its label. Every such neighbourhood contains an odd-distance vertex. If its centre has odd distance, take the centre. At positive even distance take a predecessor, and at distance zero take any neighbour. This proves $M=2+60k$.

The set $S\cup T$ is independent. To see it is maximum, consider any independent set. Each of its vertices outside $S\cup T$ forbids a distinct member of $S$. A member of $Q$ forbids its own leaf. At most one $a$ is selected across all copies, and it forbids $z$. At most one $b$ per copy is selected, forbidding that copy's $y$. A selected $x$ forbids its own port to $p$, and each selected $w$ forbids its own port to $t$. These assignments never overlap. Thus $\alpha=|S|+|T|=2+48k$.

## 3. The induced bipartite number

Choose a maximum induced bipartite set $B$ maximizing $|B\cap S|$ among all such sets. Then $S\subseteq B$. In fact a missed vertex of $S$ has at most two neighbours in $B$. For leaves and ports this follows by degree. For $z$ and the $y$ vertices it follows because their respective neighbourhoods are cliques. If necessary, delete one neighbour from $B$ to leave at most one, then insert the missed vertex in an available colour. Its deleted neighbour was outside $S$ by independence of $S$. This would increase the order or improve the tie-break.

Because $z$ is selected, the global clique allows at most one vertex from $q$ and all the $a$ vertices together. Each copy contributes at most one vertex among $d,b_0,b_1,b_2$ because $y$ is selected. Allow all $5k$ vertices of $T$.

For a fixed $(j,i)$ in a copy, consider $p,t,o,x$ and the two associated consecutive path vertices. At most four of these six vertices belong to $B$. If both $t,o$ are absent this is immediate. Otherwise the path pair has a common colour constraint through its ports to a retained $t$ or $o$. Since the pair is adjacent, at most one can be selected. If a path vertex $w$ is selected, the four vertices $p,t,o,x$ cannot all be selected. The ports would force $x,p,t,w,o$ to have the same colour, contradicting $xo$. This proves the bound, and the four sets of six vertices in each copy are disjoint.

Hence
$$
 b\le |S|+1+k+5k+16k=3+65k.
$$

Equality holds on taking $S\cup Q\cup T$ and all vertices of type $x$. To verify a colouring, give $q,d,p,t,x$ the first colour and $o,u,v$ the second. Give the leaves on $o$ and the ports from $o$ to path vertices the first colour. Give all remaining vertices of $S$ the second colour. Every induced edge joins opposite colours.

## 4. A local inequality on the two paths

Work in one copy, on the induced graph $H$ on $W$ and $v_0,v_1,v_2$. Choose arbitrary $X\subseteq W$ and $P\subseteq\{v_0,v_1,v_2\}$. Define

* $c$ as the number of components of $H[X\cup P]$, with zero for the empty graph,
* $e$ as the number of vertices of $W$ outside the closed neighbourhood of $X\cup P$ in $H$,
* $f$ as the number of vertices in $\{v_0,v_1,v_2\}\setminus P$ with a neighbour in $X$,
* $s$ as the number of paths meeting $X$.

**Lemma.**
$$
 |X|+c+e-f-s\ge3. \tag{1}
$$

For a single path put $X_j=X\cap W_j$, $P_j=P\cap\{v_j,v_2\}$ and define $c_j,e_j$ locally on that path with these two label vertices. Let $f_j=1$ if $v_j\notin P$ and $X_j$ contains an endpoint, and $f_j=0$ otherwise. We claim
$$
 |X_j|+c_j+e_j\ge 2+\mathbf1_{X_j\ne\varnothing}+f_j. \tag{2}
$$

If $X_j$ is empty, each present label vertex contributes a component and each missing label leaves at least one vertex uncovered. For nonempty $X_j$ the left side is at least three. Otherwise $X_j$ would be a singleton whose selected component is connected and dominates the path. Any selected label would have to be the singleton's own label, while each path vertex misses some vertex of the other label.

It remains to reach four when $f_j=1$. Fix an endpoint $w\in X_j$. Its opposite endpoint $w'$ is at distance three on the path. If $|X_j|=1$, then $w'$ is uncovered. Either $v_2$ is selected, providing a separate component, or the nonadjacent internal path vertex is also uncovered. If $|X_j|=2$ and $c_j=1$, the other chosen path vertex must be the neighbour of $w$, because the endpoint label is absent. Then $w'$ is uncovered. All other cases already have $|X_j|+c_j\ge4$. This proves (2).

Now $e_0+e_1=e$. The sum $c_0+c_1$ is $c+\mathbf1_{v_2\in P}$, because the two local selections intersect only at the shared label vertex when it is present. The sum $f_0+f_1$ excludes just the possible contribution from a missing shared label touched by $X$. These two corrections together cost at most one. Summing (2) proves (1).

## 5. The maximum leaf number

Take any connected dominating set $D$. All members of $Q$ are in $D$ by their private leaves. Otherwise such a leaf would have to be selected and isolated in $G[D]$, while the leaf alone cannot dominate the graph.

For each copy separately use Section 4 with $X=D\cap W$ and $P=D\cap\{v_0,v_1,v_2\}$. Other symbols below are local to a copy unless explicitly global. Let $C$ be the global number of components of $G[D\setminus S]$.

Restoring vertices of $D\cap S$ must reduce $C$ to one. Each port can merge at most two components and the other vertices of $S$ cannot merge any, since their neighbours already form cliques. These bounds hold throughout the restoration because $S$ is independent. Each of the $e$ uncovered path vertices in a copy needs a selected private port for domination in the full graph. These ports are distinct and have only one selected neighbour each, so cannot merge anything. Consequently
$$
 |D\cap S|\ \ge\ C-1+\sum_{\rm copies} e. \tag{3}
$$

We next count components without $S$. Start with $|Q|$ isolated vertices. Add all selected $a,b,x$ vertices. Each has a direct neighbour in $Q$, namely $q,d,o$ respectively. These additions create no connections between distinct members of $Q$. In particular all cross-copy edges between the $a$ vertices merely duplicate connections through $q$.

In each copy, add the selected graph on $X\cup P$ with its $c$ components. Each selected pair $b_\ell,v_\ell$ can reduce the count by at most one. Write $K=\{\ell:b_\ell\in D\}$ and $K_P=\{\ell:v_\ell\in P\}$.

For each $j$ let $l_j$ count the selected vertices among $a_j,x_{j0},x_{j1}$, and let $\delta_j=\mathbf1_{u_j\in D}$. These three vertices form the entire neighbourhood of $u_j$. We have $l_j\ge1$ by connectivity when $u_j$ is selected and by domination otherwise. Adding a selected $u_j$ reduces the component count by at most $l_j-1$. Hence
$$
 C\ge |Q|+\sum_{\rm copies}\left(c-|K\cap K_P|-\sum_{j=0}^1\delta_j(l_j-1)\right).
$$
The exact number of selected vertices outside $S$ is
$$
 |D\setminus S|=|Q|+\sum_{\rm copies}\left(|X|+|P|+|K|+\sum_{j=0}^1(l_j+\delta_j)\right).
$$

There are two more observations in each copy.

* For any $v_\ell$ absent from $P$ and without a neighbour in $X$, the only remaining possible dominator is $b_\ell$. Thus $|P|+|K\setminus K_P|\ge3-f$.
* The quantity $l_j+\delta_j-\delta_j(l_j-1)$ is two when $u_j$ is selected, and $l_j\ge1$ otherwise. If $X$ misses $W_j$, both $x_{ji}$ for this $j$ must be selected. Otherwise the selected $o_{ji}$ would have no route in $G[D]$ to other members of $Q$. Its neighbours apart from $x_{ji}$ are its leaf and ports leading only to $W_j$. Hence summing the displayed quantity over the two $j$ gives at least $4-s$.

Combining these counts with (3) and then (1) gives
$$
\begin{aligned}
 |D|&\ge 2|Q|-1+\sum_{\rm copies}\bigl(|X|+c+e+(3-f)+(4-s)\bigr)\\
 &\ge 2(1+13k)-1+10k=1+36k.
\end{aligned}
$$

This bound is attained. Select all of $Q$ and in each copy all ports of types $qd,qp,pt,px$, as well as all $b,v,x$ vertices. The thirteen ports and ten other additional vertices in each copy give $|Q|+23k=1+36k$ selected vertices. The $qd,qp,pt$ ports connect $d,p,t$ to $q$. The $px$ ports and the edges $xo$ connect $x,o$ to these, and $d,b,v$ are joined directly. Every omitted member of $S$ has a selected neighbour in $Q$. Each $a$ is dominated by $q$, each $u$ by an $x$, and each path vertex by a $v$.

In any spanning tree on at least three vertices the internal vertices form a connected dominating set. Conversely, a spanning tree on a connected dominating set can be extended by attaching every outside vertex by one edge, making all outside vertices leaves. Therefore
$$
 L=(3+78k)-(1+36k)=2+42k.
$$
This completes the proof.


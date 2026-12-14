"""Small-graph cross-check for independent.py.

Compare the two dynamic programs with enumeration of vertex subsets.
All connected labelled graphs with a leaf on three through six vertices
are checked. A fixed seed supplies further examples on 7–11 vertices.
"""
from itertools import combinations
from random import Random
from independent import parts, min_cds, max_coloured, require


def brute(G):
    V = sorted(G)
    opt = [len(V),0,0]
    for k in range(1,len(V)+1):
        for vertices in combinations(V,k):
            X = set(vertices)
            if k < opt[0] and all(i in X or G[i]&X for i in V):
                if len(parts(G,X)) == 1:
                    opt[0] = k
            if k > opt[1] and all(not G[i]&X for i in X):
                opt[1] = k
            if k <= opt[2]:
                continue
            col = {}
            for i in vertices:
                if i in col:
                    continue
                col[i] = 0
                stack = [i]
                while stack:
                    v = stack.pop()
                    for j in G[v]&X:
                        if j not in col:
                            col[j] = 1-col[v]
                            stack.append(j)
            if all(col[i]!=col[j] for i in X for j in G[i]&X):
                opt[2] = k
    return opt


def test(n,edges):
    G = {i:set() for i in range(n)}
    for i,j in edges:
        G[i].add(j)
        G[j].add(i)
    if min(map(len,G.values())) != 1 or len(parts(G,G)) != 1:
        return 0
    got = [len(min_cds(G))]+[sum(map(len,max_coloured(G,k))) for k in (1,2)]
    want = brute(G)
    require(got == want, (G,got,want))
    return 1


if __name__ == "__main__":
    for n in range(3,7):
        E = list(combinations(range(n),2))
        total = 0
        for mask in range(1<<len(E)):
            total += test(n,(e for j,e in enumerate(E) if mask>>j&1))
        print(n,total,"exhaustive checks passed")
    rng = Random(180)
    for n in range(7,12):
        total = 0
        for _ in range(50):
            p = rng.uniform(.01,.60)
            E = {(i,j) for i,j in combinations(range(n-1),2) if rng.random()<p}
            E.update((rng.randrange(j),j) for j in range(1,n))
            total += test(n,E)
        print(n,total,"random checks passed")

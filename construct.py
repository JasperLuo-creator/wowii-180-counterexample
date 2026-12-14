"""Explicit construction for Graffiti.pc 180. Only uses the Python standard library."""
from itertools import combinations
from collections import namedtuple

Graph = namedtuple("Graph", "names edges layer Q S I D B")
def construct(copies=1, dense=False):
    if type(copies) is not int or copies < 1:
        raise ValueError("a positive integer is required")
    names, layer, edges, Q, S = [], [], set(), set(), set()
    I, D, B = set(), set(), set()

    def node(name, depth, kind=""):
        v = len(names)
        names.append(name)
        layer.append(depth)
        if kind == "Q":
            Q.add(v)
            D.add(v)
            B.add(v)
        if kind == "S":
            S.add(v)
            B.add(v)
            I.add(v)
        if kind == "T":
            B.add(v)
            I.add(v)
        return v

    def edge(u, v):
        if u == v or (min(u, v), max(u, v)) in edges:
            raise ValueError("loop or repeated edge")
        edges.add((min(u, v), max(u, v)))

    def clique(V):
        for i, j in combinations(V, 2):
            edge(i, j)

    def link(name, d, i, j, chosen=False):
        s = node(name, d, "S")
        edge(i, s)
        edge(s, j)
        if chosen:
            D.add(s)
        return s

    r = node("r", 0, "S")
    q = node("q", 1, "Q")
    edge(r, q)
    z = node("z", 2, "S")
    first = [q, z]
    for h in range(copies):
        prefix = f"m{h}_"
        base = node(prefix+"d", 3, "Q")
        link(prefix+"qd", 2, q, base, True)
        y = node(prefix+"y", 4, "S")
        b = [node(prefix+f"b{i}", 4) for i in range(3)]
        v = [node(prefix+f"v{i}", 5, "T") for i in range(3)]
        clique([base, y]+b)
        for i in range(3):
            edge(b[i], v[i])
        D.update(b+v)
        for j in range(2):
            tag = prefix+f"g{j}_"
            a = node(tag+"a", 2)
            first.append(a)
            u = node(tag+"u", 3, "T")
            edge(a, u)
            w = [node(tag+f"w{i}", 6) for i in range(4)]
            for i, label in enumerate([j, 2, 2, j]):
                edge(w[i], v[label])
            for i in range(3):
                edge(w[i], w[i+1])
            for k in range(2):
                lane = tag+f"l{k}_"
                p = node(lane+"p", 3, "Q")
                t = node(lane+"t", 5, "Q")
                o = node(lane+"o", 5, "Q")
                x = node(lane+"x", 4)
                B.add(x)
                D.add(x)
                edge(u, x)
                edge(x, o)
                link(lane+"qp", 2, q, p, True)
                link(lane+"pt", 4, p, t, True)
                link(lane+"px", 4, p, x, True)
                for i in (range(4) if dense else (2*k, 2*k+1)):
                    link(lane+f"tw{i}", 6, t, w[i])
                    link(lane+f"ow{i}", 6, o, w[i])
    clique(first)
    for i in sorted(Q-{q}):
        leaf = node("leaf_"+names[i], layer[i]+1, "S")
        edge(i, leaf)
    return Graph(names, sorted(edges), layer, Q, S, I, D, B)

def adjacency(g):
    rows = [set() for name in g.names]
    for i, j in g.edges:
        rows[i].add(j)
        rows[j].add(i)
    return rows

def export(folder, copies=1, dense=False):
    from pathlib import Path
    g = construct(copies, dense)
    folder = Path(folder)
    folder.mkdir(exist_ok=True, parents=True)
    path = folder/f"g{len(g.names)}"
    path.with_suffix(".edges").write_text("".join(f"{x} {y}\n" for x, y in g.edges), encoding="ascii")
    lines = ["id,name,layer,Q,S,I,D,B\n"]
    for i, name in enumerate(g.names):
        lines.append(f"{i},{name},{g.layer[i]}," + ",".join(str(int(i in c)) for c in g[3:])+"\n")
    path.with_suffix(".csv").write_text("".join(lines), encoding="ascii")
    return path

if __name__ == "__main__":
    from pathlib import Path
    for copies in [1, 2]:
        for dense in [False, True]:
            print(export(Path(__file__).resolve().parent/"data", copies, dense).name)

"""Independent reconstruction and exhaustive checks of the numerical certificate."""
from collections import Counter
from itertools import combinations
from collections import defaultdict

g = defaultdict(set)
depth = {}
Q, P, D, I, B = (set() for _ in range(5))


def node(name, level, *groups):
    assert name not in depth
    depth[name] = level
    for group in groups:
        group.add(name)
    return name


def edge(a, b):
    assert a != b
    g[a].add(b)
    g[b].add(a)


def pin(name, level, neighbors, bridge=False):
    x = node(name, level, P, I, B)
    if bridge:
        D.add(x)
    for y in neighbors:
        edge(x,y)
    return x


def clique(vertices):
    for a,b in combinations(vertices,2):
        edge(a,b)


q = node("q",1,Q,D,B)
pbase = node("base",3,Q,D,B)
pin("root",0,[q])
pin("base-bridge",2,[q,pbase],True)

a = [node("a"+str(j),2,D) for j in range(2)]
u = [node("u"+str(j),3,D,I,B) for j in range(2)]
clique([q]+a)
pin("z",2,[q]+a)
b = [node("b"+str(j),4,D) for j in range(3)]
v = [node("v"+str(j),5,D,I,B) for j in range(3)]
clique([pbase]+b)
pin("zB",4,[pbase]+b)
for i in range(3):
    edge(b[i],v[i])
endpoints = [[],[]]
for j in range(2):
    edge(a[j],u[j])
    for h in range(2):
        key = f"{j}{h}"
        p = node("p"+key,3,Q,D,B)
        t = node("t"+key,5,Q,D,B)
        o = node("o"+key,5,Q,D,B)
        x = node("x"+key,4,D,B)
        pin("s2"+key,2,[q,p],True)
        pin("s4"+key,4,[p,t],True)
        pin("pin"+key,4,[p,x])
        edge(u[j],x)
        edge(x,o)
        endpoints[j] += [t,o]
for y in Q - {q}:
    pin("leaf"+y,depth[y]+1,[y])

tags = [0,0,0,0,1,1,1,1]
labels = [0,2,2,0,1,2,2,1]
w = [node("w"+str(i),6) for i in range(8)]
for i,x in enumerate(w):
    edge(x,v[labels[i]])
    for y in endpoints[tags[i]][(i%4//2)*2:(i%4//2)*2+2]:
        pin("pin-"+x+"-"+y,6,[x,y])
for i in (0,1,2,4,5,6):
    edge(w[i],w[i+1])
V = set(g)


def bfs(start, vertices):
    d = {start:0}
    queue = [start]
    for x in queue:
        for y in g[x]&vertices:
            if y not in d:
                d[y] = d[x]+1
                queue.append(y)
    return d


def components(vertices):
    remain = set(vertices)
    while remain:
        part = bfs(next(iter(remain)),remain)
        remain -= set(part)
        yield part


def adjacent(vertices):
    return set().union(*(g[x] for x in vertices))


def subs(vertices):
    for k in range(len(vertices)+1):
        for xs in combinations(vertices,k):
            yield set(xs)


assert depth == bfs("root",V)
even = {x:sum(d%2 == 0 for d in bfs(x,V).values()) for x in V}
assert len(V)==81 and len(Q)==14 and len(P)==45
assert not (I&adjacent(I)) and len(I)==50
assert len(D)==37 and D|adjacent(D)==V and len(list(components(D)))==1
assert len(B)==68
for part in components(B):
    assert all((part[x]-part[y])%2 == 1 for x in part for y in g[x]&B)
assert not (P&adjacent(P))
for x in P:
    if len(g[x])>2:
        assert all(j in g[i] for i,j in combinations(g[x],2))

print("order, edges, layers",len(V),sum(map(len,g.values()))//2,dict(sorted(Counter(depth.values()).items())))
print("M, roots",max(even.values()),sorted(x for x in V if even[x]==max(even.values())))
print("D, leaves, b-witness, alpha-witness",len(D),len(V-D),len(B),len(I))
print("nonpin relative gap",len(V-D)+len(B)-1-len(I)-max(even.values()))

def tail_check():
    counts = Counter()
    for X in subs(w):
        for C in subs(v):
            incomplete = set(w) - X - adjacent(X|C)
            tags_used = {tags[i] for i in range(8) if w[i] in X}
            unpaid = (set(v)&adjacent(X))-C
            cc = len(list(components(X|C)))
            score = len(X)+cc-len(tags_used)-len(unpaid)+len(incomplete)
            counts[score] += 1
    assert sum(counts.values())==2048 and min(counts)==3
    print("tail cost histogram",dict(sorted(counts.items())))


tail_check()

from pathlib import Path
import csv,sys
names = {"root":"r","q":"q","z":"z","base":"m0_d","base-bridge":"m0_qd","zB":"m0_y"}
for i in range(3):
    names[b[i]]=f"m0_b{i}"
    names[v[i]]=f"m0_v{i}"
for j in range(2):
    start=f"m0_g{j}_"
    names[a[j]]=start+"a"
    names[u[j]]=start+"u"
    for i in range(4):
        names[w[4*j+i]]=start+f"w{i}"
    for h in range(2):
        lane=start+f"l{h}_"
        key=f"{j}{h}"
        for left,right in [("s2","qp"),("s4","pt"),("pin","px"),("p","p"),("t","t"),("x","x"),("o","o")]:
            names[left+key]=lane+right
        for i in (2*h,2*h+1):
            for k in ("t","o"):
                names["pin-"+w[4*j+i]+"-"+k+key]=lane+k+f"w{i}"
for node in Q-{q}:
    names["leaf"+node]="leaf_"+names[node]
assert set(names)==V and len(set(names.values()))==len(V)
folder = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/"data"
with (folder/"g81.csv").open(encoding="utf-8-sig") as f0:
    rows=list(csv.DictReader(f0))
assert len(rows)==81 and set(row["name"] for row in rows)==set(names.values())
ids={row["name"]:int(row["id"]) for row in rows}
assert set(ids.values())==set(range(len(V)))
index={i:ids[names[i]] for i in V}
rev={names[i]:i for i in V}
expected={tuple(sorted((index[i],index[j]))) for i in V for j in g[i]}
lines=(folder/"g81.edges").read_text().splitlines()
actual={tuple(sorted(map(int,line.split()))) for line in lines}
assert len(actual)==len(lines) and actual==expected, (expected-actual,actual-expected)
for row in rows:
    i=rev[row["name"]]
    assert depth[i]==int(row["layer"])
    for col,group in [("Q",Q),("S",P),("I",I),("B",B)]:
        assert int(row[col])==int(i in group), (row,col)
listed={rev[row["name"]] for row in rows if int(row["D"])}
assert len(listed)==37 and listed|adjacent(listed)==V and len(list(components(listed)))==1
print("PASS: all names, edges, layers, Q, S, I, B match. Both supplied and alternative 37-vertex D are connected dominating sets.")


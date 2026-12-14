"""Reproducibility driver. Python 3.10+ with no third-party modules."""
from pathlib import Path
import os
import re
import sys
import tempfile
import subprocess
import argparse
from collections import Counter

from construct import adjacency, construct, export
from independent import check_graph, parts, require, even_count

ROOT = Path(__file__).resolve().parent
DATA = ROOT/"data"

def run(*args, cwd=ROOT):
    p = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="replace")
    print(p.stdout.rstrip(), flush=True)
    p.check_returncode()
    return p.stdout

def breadth(g, start, allowed):
    depth = {start: 0}
    queue = [start]
    edges = []
    for v in queue:
        for u in sorted(g[v] & allowed):
            if u not in depth:
                depth[u] = depth[v]+1
                queue.append(u)
                edges.append((v,u))
    require(set(depth)==allowed, "disconnected")
    return depth,edges

def certificates(k, dense):
    g = construct(k,dense)
    G = dict(enumerate(adjacency(g)))
    n = len(G)
    V = set(G)
    require(n == 3+(94 if dense else 78)*k, "order")
    require(len(g.edges) == 1+(140 if dense else 108)*k + (2*k+2)*(2*k+1)//2, "size")
    require(len(g.Q)==1+13*k and len(g.S)==2+(59 if dense else 43)*k,"Q or S")
    depth,_ = breadth(G,0,V)
    require([depth[i] for i in range(n)]==g.layer, "layer labels")
    require(all(not G[x]&g.I for x in g.I), "independence")
    require(len(g.D)==1+36*k, "CDS size")
    _,tree = breadth(G,1,g.D)
    for v in sorted(V-g.D):
        require(G[v]&g.D,"domination")
        tree.append((min(G[v]&g.D),v))
    degree = Counter(x for e in tree for x in e)
    require(len(tree)==n-1 and all(y in G[x] for x,y in tree),"tree")
    require({v for v in V if degree[v]>1}==g.D, "internal vertices")
    for comp in parts(G,g.B):
        col,_ = breadth(G,min(comp),comp)
        require(all((col[x]+col[y])%2==1 for x in comp for y in G[x]&comp),"two-colouring")
    used=set()
    for q in g.Q:
        leaves = {v for v in G[q] if len(G[v])==1}
        require(len(leaves)==1,"private leaf")
        used.update({q}|leaves)
    for t in g.I-g.S:
        ball = G[t]|{t}
        require(len(ball)>1 and not used&ball,"disjoint closed neighbourhoods")
        used.update(ball)
    M = n-len(g.Q)-len(g.I-g.S)
    require(even_count(G,0)==M,"even maximum")
    expected=(2+(58 if dense else 42)*k, 3+(81 if dense else 65)*k,
              2+(64 if dense else 48)*k, 2+(76 if dense else 60)*k)
    L,b,a,m=expected
    require(expected==(n-len(g.D),len(g.B),len(g.I),M) and 1+a+m-L-b==k,"gap")
    return n,expected

def compare_data():
    with tempfile.TemporaryDirectory() as tmp:
        for copies in [1,2]:
            for dense in [False,True]:
                p = export(tmp,copies,dense)
                for ext in [".csv",".edges"]:
                    q = p.with_suffix(ext)
                    require(q.read_text(encoding="ascii")==(DATA/q.name).read_text(encoding="ascii"), "data mismatch")
                n,want = certificates(copies,dense)
                got=check_graph(DATA/f"g{n}.edges")
                require(got==want,"raw-edge calculation disagrees")
    for k in [3,4,7,20]:
        n,_=certificates(k,False)
        print("explicit witnesses and formula checks",n,"vertices")
    run(sys.executable,"-B","rebuild.py")
    run(sys.executable,"-B","independent97.py")

def cross_check_sources():
    graph = [tuple(map(int,line.split())) for line in (DATA/"g81.edges").read_text().splitlines()]
    for f in ("Accounting.lean","Witness.lean","Tree.lean"):
        txt = (ROOT/"lean"/f).read_text(encoding="utf8")
        edgecode=txt.split("def edges :",1)[1].split(":=",1)[1].split("]",1)[0]
        require([tuple(map(int,v)) for v in re.findall(r"\((\d+),\s*(\d+)\)",edgecode)]==graph, f+" edge mismatch")
    print("Both explicit Lean edge lists match every edge of g81.edges.")
    for f in sorted((ROOT/"lean").glob("*.lean")):
        require(not re.search(r"\b(sorry|admit|native_decide|axiom)\b",f.read_text(encoding="utf8")),"unexpected proof token in "+f.name)

def lean():
    folder = ROOT/"lean"
    run("lean","--version",cwd=folder)
    with tempfile.TemporaryDirectory() as tmp:
        old=os.environ.get("LEAN_PATH")
        try:
            os.environ["LEAN_PATH"]=tmp
            for name in ["Witness","Accounting","Tree","Counterexample","TwoPaths","Direct"]:
                print("Checking",name+".lean",flush=True)
                result=run("lean","-DwarningAsError=true","-o",str(Path(tmp)/(name+".olean")),name+".lean",cwd=folder)
                require("sorryAx" not in result and "depends on axioms" in result, "axiom report")
                reports=re.findall(r"depends on axioms: \[([^\]]*)\]",result)
                require(reports and all(set(map(str.strip,a.split(","))) <= {"Classical.choice","propext","Quot.sound"} for a in reports), "unexpected axiom")
        finally:
            if old is None:
                os.environ.pop("LEAN_PATH",None)
            else:
                os.environ["LEAN_PATH"]=old

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--full",action="store_true",help="also test against brute force")
    parser.add_argument("--lean",action="store_true",help="compile the Lean files")
    args=parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so that reconstruction assertions remain active.")
    print(sys.version.split()[0],flush=True)
    compare_data()
    cross_check_sources()
    if args.full:
        run(sys.executable,"-B","test_independent.py")
    if args.lean:
        lean()
    print("PASS")

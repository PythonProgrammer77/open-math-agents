"""Test the dominant saturated-opposite-edge term of the degree-21 moment relaxation.
Two disjoint C13 links share the four red roots as their distinguished opposite
edges. A five-vertex zero cell attains four opposite triangles exactly for
the balanced complete tripartite blue graph K_(2,2,1).
"""
from itertools import combinations
from pathlib import Path
import json
import subprocess
import sys
from link_roles import graph6
from pair_projection import Formula

def encode_g6(color,n):
    bits=''.join(str(int(color[i,j])) for j in range(n) for i in range(j));bits+='0'*(-len(bits)%6)
    return chr(n+63)+''.join(chr(63+int(bits[k:k+6],2)) for k in range(0,len(bits),6))

def main(catalog,out,solver,checker):
    root=Path(out);root.mkdir(exist_ok=True);g=graph6(Path(catalog).read_text().strip())
    edge=next((u,v) for u,v in combinations(range(13),2) if g[u]>>v&1)
    old=[*edge,*(v for v in range(13) if v not in edge)]
    f=Formula();G={};maps=[[2,3,*range(4,15)],[0,1,*range(15,26)]]
    for idx,m in enumerate(maps):
        for i,j in combinations(range(13),2):
            G[tuple(sorted((m[i],m[j])))]=bool(g[old[i]]>>old[j]&1)
        for v in m:
            for u in ([0,1] if idx==0 else [2,3]):G[tuple(sorted((u,v)))]=True
    for q in range(26,31):
        for r in range(4):G[r,q]=False
    for i,j in combinations(range(26,31),2):G[i,j]=(i,j) in ((26,27),(28,29))
    unknown={e:f.fresh() for e in combinations(range(31),2) if e not in G}
    for S in combinations(range(31),5):
        edges=list(combinations(S,2));fixed={G[e] for e in edges if e in G}
        free=[unknown[e] for e in edges if e in unknown]
        if True not in fixed:f.clauses.append(free)
        if False not in fixed:f.clauses.append([-v for v in free])
    cnf=root/"opposite.cnf";proof=root/"opposite.drat";cnf.write_bytes(f.bytes())
    try:r=subprocess.run([solver,str(cnf),str(proof)],timeout=45,capture_output=True)
    except subprocess.TimeoutExpired:
        print("UNKNOWN after 45 seconds");return
    if r.returncode==20:
        v=subprocess.run([checker,str(cnf),str(proof)],timeout=140,capture_output=True)
        assert v.returncode==0 and b"s VERIFIED" in v.stdout
        print("UNSAT, proof checked");return
    assert r.returncode==10
    vals={int(v) for line in r.stdout.splitlines() if line.startswith(b"v ") for v in line.split()[1:]}
    G.update((k,v in vals) for k,v in unknown.items())
    assert all({G[e] for e in combinations(S,2)}=={True,False} for S in combinations(range(31),5))
    neighbors=lambda i:{j for j in range(31) if i!=j and G[tuple(sorted((i,j)))]}
    links=[neighbors(i)&neighbors(j) for i,j in ((0,1),(2,3))]
    zero=set(range(31))-set(range(4))-set.union(*(neighbors(i) for i in range(4)))
    T=sum(all(not G[e] for e in combinations(Q,2)) for Q in combinations(sorted(zero),3))
    assert [len(s) for s in links]==[13,13] and zero==set(range(26,31)) and T==4
    (root/"saturated-opposites-31.g6").write_text(encode_g6(G,31)+"\n")
    proof.unlink(missing_ok=True)
    print("SAT. 31 vertices, two opposite red edges of codegree 13, five zero-cell vertices and four blue triangles. All 169911 five-sets verified.")
if __name__=="__main__":main(*sys.argv[1:])

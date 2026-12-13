"""Couple local projections on the same 43 vertices, preserving actual degree and exact block totals."""
from collections import Counter,defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json
import subprocess
from link_roles import graph6
from pair_projection import Formula
from saturated_zero import encode_g6

def signature(g):
    n=len(g);full=(1<<n)-1
    om=[0]*(1<<n);al=om.copy()
    for mask in range(1,1<<n):
        bit=mask&-mask;v=bit.bit_length()-1;rest=mask^bit
        om[mask]=max(om[rest],1+om[rest&g[v]])
        al[mask]=max(al[rest],1+al[rest&~g[v]])
    sets=[(om[z],al[full^z],z.bit_count()) for z in range(1<<n)]
    s=[n,om[-1],al[-1],sum(row.bit_count() for row in g)//2]
    for r in range(4):
        for b in range(2):
            counts=[size for a,c,size in sets if a<=3-r and c<=3-b]
            s.extend((min(counts,default=10),max(counts,default=-1)))
    return tuple(s)

def main(point,source,folder,order,seconds,solver,choice,fix,clean_roots):
    out=Path(folder);out.mkdir(exist_ok=True);outstem=out/(f"layers{order}-rep{choice}-fix{int(fix)}"+("-roots" if clean_roots else ""))
    data=json.loads(Path(point).read_text());w=data["witness"];n=data["populations"]
    profiles=[tuple(map(int,row.split())) for row in Path("cell-profiles.tsv").read_text().splitlines()[1:]]
    groups={};labels=[-1]*4;templates={}
    for p,num in enumerate(n):
        if not num:continue
        groups[p]=list(range(len(labels),len(labels)+num));labels.extend([p]*num)
        if not fix: continue
        possible=[h for h in profiles if h[0]==num and p.bit_count()+h[1]<=4]
        h=next(h for ix,h in enumerate(possible) if w[f"cell_{p}_{ix}"])
        lines=(Path(source)/f"graph{num}.g6").read_text().splitlines() if num>1 else ["@"]
        found=0
        for word in lines:
            g=graph6(word)
            if sum(r.bit_count() for r in g)!=2*h[3]:continue
            if signature(g)==h:
                found+=1;templates[p]=g
                if found>=choice:break
        assert p in templates
    assert len(labels)==43
    f=Formula();given={};unknown={};blocks=defaultdict(list);deg=[[] for _ in labels];fixed_degree=[0]*len(labels)
    for i,j in combinations(range(43),2):
        if i<4:
            b=j<4 or bool(labels[j]>>i&1);given[i,j]=b
        elif fix and labels[i]==labels[j]:
            p=labels[i];g=templates[p];b=bool(g[i-groups[p][0]]>>(j-groups[p][0])&1);given[i,j]=b
        else:
            v=f.fresh();unknown[i,j]=v
            blocks[labels[i],labels[j]].append(v);deg[i].append(v);deg[j].append(v);continue
        fixed_degree[i]+=int(b);fixed_degree[j]+=int(b)
    for (p,q),vs in blocks.items():f.exact(vs,w.get(f"e_{p}_{q}",0))
    for i in range(43):f.exact(deg[i],data["regular"]-fixed_degree[i])
    kept=0
    for five in combinations(range(43),5):
        ext={labels[i] for i in five if i>=4}
        intersection=15
        for p in ext:intersection&=p
        # Every five-set contained in roots plus at most 'order' cells, as
        # well as every five-set entirely inside a pair's marked neighborhood.
        if len(ext)>order and intersection.bit_count()<2 and not(clean_roots and five[0]<4):continue
        kept+=1;edges=list(combinations(five,2));fixed={given[e] for e in edges if e in given}
        free=[unknown[e] for e in edges if e in unknown]
        if True not in fixed:f.clauses.append(free)
        if False not in fixed:f.clauses.append([-v for v in free])
    cnf=outstem.with_suffix(".cnf");cnf.write_bytes(f.bytes())
    print("unknown graph pairs",len(unknown),"variables",f.variables,"clauses",len(f.clauses),"tested five-sets",kept,flush=True)
    try:r=subprocess.run([solver,str(cnf)],capture_output=True,timeout=seconds)
    except subprocess.TimeoutExpired:print("UNKNOWN",seconds);return
    if r.returncode==20:print("solver UNSAT, proof replay required");return
    assert r.returncode==10
    vals={int(a) for line in r.stdout.splitlines() if line.startswith(b"v ") for a in line.split()[1:]}
    colors=dict(given);colors.update({key:v in vals for key,v in unknown.items()})
    assert [sum(i in e and b for e,b in colors.items()) for i in range(43)]==[data["regular"]]*43
    counts=Counter((labels[i],labels[j]) for (i,j),bit in colors.items() if i>=4 and bit)
    assert all(counts[p,q]==w.get(f"e_{p}_{q}",0) for p in groups for q in groups if p<=q)
    bad=Counter()
    for five in combinations(range(43),5):
        c={colors[e] for e in combinations(five,2)}
        if len(c)==1:
            ext={labels[i] for i in five if i>=4}
            intersection=15
            for p in ext:intersection &= p
            assert len(ext)>order and intersection.bit_count()<2 and not(clean_roots and five[0]<4)
            bad[int(next(iter(c))),len(ext)]+=1
    outstem.with_suffix(".g6").write_text(encode_g6(colors,43)+"\n")
    print("simultaneously feasible, forbidden fives by color and number of exterior cells",dict(bad),"total",sum(bad.values()))
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for v in ("point","catalog","out","solver"):a.add_argument(v)
    a.add_argument("--order",type=int,default=2);a.add_argument("--seconds",type=int,default=30)
    a.add_argument("--choice",type=int,default=1);a.add_argument("--fix",action="store_true")
    a.add_argument("--clean-roots",action="store_true")
    z=a.parse_args();main(z.point,z.catalog,z.out,z.order,z.seconds,z.solver,z.choice,z.fix,z.clean_roots)

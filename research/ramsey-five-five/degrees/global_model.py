"""Integer outer relaxation for one degree histogram at host order 43.

The two colors share one symmetric binary adjacency matrix. Selected
triangle and K4 counts are integer incidence variables. They need not yet
equal the counts in that matrix; global_check.py reports this gap exactly.
Requires highspy. Run with e.g. '18:3,19:40' or '20:43'.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import highspy

lo={18:50,19:57,20:68,21:77,22:88,23:101,24:116}
hi={18:85,19:92,20:100,21:107,22:114,23:122,24:132}


def run(spec, outfile, time_limit, cuts, roots=()):
    degrees=[]
    for pair in spec.split(","):
        deg,multiplicity=map(int,pair.split(":"))
        degrees.extend([deg]*multiplicity)
    assert len(degrees)==43 and set(degrees)<=set(lo) and sum(degrees)%2==0
    edge_count=sum(degrees)//2
    if any(degrees.count(d)>4 for d in (18,24)):
        raise ValueError("excluded by the separately identified full-degree independence premise")
    h=highspy.Highs()
    h.setOptionValue("output_flag",False);h.setOptionValue("threads",1)
    h.setOptionValue("time_limit",time_limit)
    integer=highspy.HighsVarType.kInteger
    def var(lower,upper):return h.addVariable(lb=lower,ub=upper,type=integer)
    total=h.qsum
    vs=range(43)
    edge={p:var(0,1) for p in combinations(vs,2)}
    def color(i,j,c):
        x=edge[min(i,j),max(i,j)]
        return x if c==0 else 1-x
    def all_bits(inputs):
        # With binary inputs these bounds fix the product even for a
        # continuous auxiliary. This avoids additional integer branching.
        v=h.addVariable(lb=0,ub=1)
        for x in inputs:h.addConstr(v<=x)
        h.addConstr(v>=total(inputs)+1-len(inputs))
        return v
    deg=[degrees,[42-d for d in degrees]]
    tri=[[var(lo[d],hi[d]) for d in ds] for ds in deg]
    four=[[var(0,176) for i in vs] for c in (0,1)]
    triple_count=[var(0,12341) for c in (0,1)]
    four_count=[var(0,123410) for c in (0,1)]
    groups=sorted({tuple(map(int,s.split()[:3])) for s in
        (Path(__file__).parent/"catalog-groups.tsv").read_text().splitlines()})
    selected={}
    for i,d in enumerate(degrees):
        h.addConstr(total(color(i,j,0) for j in vs if j!=i)==d)
        p=42-d
        h.addConstr(tri[0][i]+tri[1][i]==p*(p-1)//2-edge_count+
                    total(degrees[j]*color(i,j,0) for j in vs if j!=i))
    for c,ds in enumerate(deg):
        W=[i for i,d in enumerate(ds) if d==24]
        lowflags=[]
        for i,d in enumerate(ds):
            # In each (4,5) link, an edge has at most four common link
            # neighbors, so its triangles contribute at most four per edge.
            h.addConstr(3*four[c][i]<=4*tri[c][i])
            if d==23:
                flag=var(0,1);lowflags.append(flag)
                h.addConstr(tri[c][i]>=104-3*flag)
                h.addConstr(tri[c][i]<=103+(hi[d]-103)*(1-flag))
                for j in W: h.addConstr(color(i,j,c)+flag<=1)
            if d!=24:continue
            for j in W:
                if j>i:h.addConstr(color(i,j,c)==0)
            choices=[var(0,1) for _ in groups];selected[c,i]=choices
            h.addConstr(total(choices)==1)
            h.addConstr(tri[c][i]==total(g[0]*v for g,v in zip(groups,choices)))
            h.addConstr(four[c][i]==total(g[1]*v for g,v in zip(groups,choices)))
            h.addConstr(total((24-ds[j])*color(i,j,c) for j in vs if j!=i)>=
                        total(g[2]*v for g,v in zip(groups,choices)))
        if W and lowflags: h.addConstr(total(lowflags)<=[0,18,13,4,0][len(W)])
        h.addConstr(total(tri[c])==3*triple_count[c])
        h.addConstr(total(four[c])==4*four_count[c])
        h.addConstr(four_count[c]<=triple_count[c])
    h.addConstr(2*(triple_count[0]+triple_count[1])==2*12341-sum(d*(42-d) for d in degrees))
    # Exact triangle incidence at selected roots, simultaneously, reusing
    # each triple indicator across the roots it meets.
    rooted_terms={i:[] for i in roots}
    for group in combinations(vs,3):
        active=[i for i in group if i in rooted_terms]
        if active:
            indicator=all_bits([color(i,j,0) for i,j in combinations(group,2)])
            for i in active:rooted_terms[i].append(indicator)
    for i,terms in rooted_terms.items():h.addConstr(tri[0][i]==total(terms))
    # For each of the eight adjacency patterns at every selected triple,
    # bound the size of its common cell by the appropriate smaller Ramsey
    # number if the required pairs of roots have their prescribed colors.
    caps={(3,0):4,(0,3):4,(2,1):8,(1,2):8}
    for group in combinations(roots,3):
        for bits in range(8):
            red=[v for k,v in enumerate(group) if bits>>k&1]
            blue=[v for k,v in enumerate(group) if not bits>>k&1]
            condition=[color(i,j,0) for i,j in combinations(red,2)]
            condition +=[color(i,j,1) for i,j in combinations(blue,2)]
            matches=[]
            for v in vs:
                if v in group:continue
                matches.append(all_bits([color(v,i,0) for i in red]+[color(v,i,1) for i in blue]))
            h.addConstr(total(matches)<=caps[len(red),len(blue)]+40*(len(condition)-total(condition)))
    if cuts:
        # Previously exhibited monochromatic five-sets on this fixed labeling.
        for c,vertices in cuts:
            h.addConstr(total(color(i,j,c) for i,j in combinations(vertices,2))<=9)
    h.minimize()
    if not h.getSolution().value_valid:
        print(spec,"solver status",h.getModelStatus(),"without a verified witness");return None
    val=lambda x:int(round(h.val(x)))
    answer=dict(histogram=spec,model="two-color simultaneous root and incidence relaxation",
                prior="rStation 31/33 endpoint compatibility assumed",
                degrees=degrees,edges=[[i,j] for (i,j),v in edge.items() if val(v)],
                triangle_incidence=[[val(v) for v in row] for row in tri],
                four_incidence=[[val(v) for v in row] for row in four],
                roots=list(roots),selected=[[c,i,*next(g for g,v in zip(groups,ls) if val(v))]
                         for (c,i),ls in selected.items()],old_cuts=cuts)
    Path(outfile).write_text(json.dumps(answer)+"\n")
    return answer

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("histogram");p.add_argument("output");p.add_argument("--time",type=float,default=45)
    p.add_argument("--cuts",type=Path)
    p.add_argument("--roots",default="",help="comma-separated labeled roots for exact triangles and signed cells")
    ns=p.parse_args()
    roots=[int(x) for x in ns.roots.split(",") if x]
    assert len(set(roots))==len(roots) and all(0<=i<43 for i in roots)
    run(ns.histogram,ns.output,ns.time,json.loads(ns.cuts.read_text()) if ns.cuts else [],roots)

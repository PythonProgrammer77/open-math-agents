"""Exact integer constraints for a rooted red K4, with a floating-point MILP generator.
A saved feasible witness is evaluated again with Fraction arithmetic. Solver status
alone certifies no exclusion.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import argparse
import json

ROOTS=range(4)
EDGES=list(combinations(ROOTS,2))
CELLS=range(15)
LO=(50,57,68,77,88,101,116)
HI=(85,92,100,107,114,122,132)
SMALL={(2,2):2,(2,3):3,(2,4):4,(2,5):5,(3,3):6,(3,4):9,(3,5):14,(4,4):18,(4,5):25,(5,5):46}

def ramsey(a,b):
    if min(a,b)<=1:return 1
    return SMALL[tuple(sorted((a,b)))]

def table(degrees,t,c):
    # Invert the upper-set counts of root adjacencies on the Boolean lattice.
    sums={0:39,15:0}
    for i in ROOTS:
        sums[1<<i]=degrees[i]-3
        sums[15^(1<<i)]=t[i]-1
    for k,(i,j) in enumerate(EDGES):
        sums[(1<<i)|(1<<j)]=c[k]-2
    v=sums.copy()
    for i in ROOTS:
        for mask in range(16):
            if not mask>>i&1:v[mask]-=v[mask|(1<<i)]
    if min(v.values())<0:raise ValueError("negative population")
    assert sum(v.values())==39 and v[15]==0
    return [v[p] for p in CELLS]

def role_relation():
    rows={}
    lines=(Path(__file__).with_name("link-roles.tsv")).read_text().splitlines()[1:]
    for line in lines:
        n,a,b,h=map(int,line.split());rows.setdefault((n,a,b),[]).append(h)
    return rows

def turan(n,r):
    # maximum edge count for a graph without K_r
    if r<=1:return 0
    return comb(n,2)-sum(comb((n+j)//(r-1),2) for j in range(r-1))

def spec(degrees,t,c,regular,cell_rows=False,forbidden=(),disjoint=False):
    x=table(degrees,t,c)
    pairs=[(p,q) for p,q in combinations_with_replacement(CELLS,2)
           if x[p]*x[q] and (p!=q or x[p]>=2)]
    variables={};rows=[]
    def addvar(name,hi):
        variables[name]=hi;return name
    def row(name,co,lo=None,hi=None):
        co={k:F(v) for k,v in co.items() if v}
        rows.append((name,co,None if lo is None else F(lo),None if hi is None else F(hi)))
    def possible(p,q):
        return comb(x[p],2) if p==q else x[p]*x[q]
    edge={(p,q):addvar(f"e_{p}_{q}",possible(p,q)) for p,q in pairs}
    def induced(U):
        return {name:1 for (p,q),name in edge.items() if p in U and q in U}
    def star(p,U):
        out={}
        for (a,b),name in edge.items():
            val=int(a==p and b in U)+int(b==p and a in U)
            if val:out[name]=val
        return out
    def cross_total(U):
        return sum(possible(p,q) for p,q in pairs if p in U and q in U)
    def signed(I,J):
        return {p for p in CELLS if (p&I)==I and not p&J}
    profiles={}
    for raw in Path(__file__).with_name("matching-link-blocks.tsv" if disjoint else "link-blocks.tsv").read_text().splitlines()[1:]:
        order,dx,dy,h,pp,px,py,xy=map(int,raw.split())
        profiles.setdefault((order,dx,dy),[]).append((h,pp,px,py,xy))
    weight={}
    for z,(a,b) in enumerate(EDGES):
        m=(1<<a)|(1<<b)
        k,l=[v for v in ROOTS if v not in (a,b)]
        X,Y=15^(1<<l),15^(1<<k)
        allowed=profiles.get((c[z],t[l],t[k]),[])
        matches=[addvar(f"link_{a}{b}_{index}",1) for index in range(len(allowed))]
        row(f"link-choice-{a}{b}",{key:1 for key in matches},1,1)
        for j,U in enumerate([(m,m),(m,X),(m,Y),(X,Y)],1):
            key=edge.get(tuple(sorted(U)))
            co={v:-r[j] for v,r in zip(matches,allowed)}
            if key:co[key]=1
            row(f"block-{a}{b}-{j}",co,0,0)
        for key,profile in zip(matches,allowed):
            weight[key]=F(2*c[z]-19,profile[0])
    def packing(n,k,other):
        threshold=ramsey(k,other)
        return max(0,1+(n-threshold)//k)
    for (p,q),key in edge.items():
        if p==q:
            row(f"inside-{p}",{key:1},possible(p,q)-turan(x[p],4),turan(x[p],5-p.bit_count()))
            continue
        minred=minblue=0
        for a,b in product(range(1,5),repeat=2):
            if a+b+(p&q).bit_count()>=5:
                minblue=max(minblue,packing(x[p],a,4)*packing(x[q],b,4))
            if a+b+int((p|q)!=15)>=5:
                minred=max(minred,packing(x[p],a,5-p.bit_count())*packing(x[q],b,5-q.bit_count()))
        row(f"packing-{p}-{q}",{key:1},minred,possible(p,q)-minblue)
        U={p,q};n=x[p]+x[q]
        row(f"two-classes-{p}-{q}",induced(U),comb(n,2)-turan(n,5-int((p|q)!=15)),turan(n,5-(p&q).bit_count()))
    cell_options={}
    if cell_rows:
        signatures=[tuple(map(int,line.split())) for line in
            Path(__file__).with_name("cell-profiles.tsv").read_text().splitlines()[1:]]
        for p in CELLS:
            if not 0<x[p]<=9:continue
            selected=[h for h in signatures if h[0]==x[p] and h[1]+p.bit_count()<=4]
            patterns=[addvar(f"cell_{p}_{index}",1) for index,_ in enumerate(selected)]
            cell_options[p]=list(zip(patterns,selected))
            row(f"one-cell-{p}",{k:1 for k in patterns},1,1)
            key=edge.get((p,p))
            internal={k:-h[3] for k,h in zip(patterns,selected)}
            if key:internal[key]=1
            row(f"actual-edges-{p}",internal,0,0)
            for q in CELLS:
                if not x[q] or q==p:continue
                idx=4+4*(p&q).bit_count()+2*int((p|q)!=15)
                name=edge[tuple(sorted((p,q)))]
                low={k:-x[q]*h[idx] for k,h in zip(patterns,selected)}
                high={k:-x[q]*h[idx+1] for k,h in zip(patterns,selected)}
                low[name]=high[name]=1
                row(f"row-catalog-low-{p}-{q}",low,0,None)
                row(f"row-catalog-high-{p}-{q}",high,None,0)
    # A checked nonrealizable two-cell triple cuts every population with the
    # same cell sizes, within-cell counts, and root intersection geometry.
    def relation(p,q):
        return p.bit_count(),q.bit_count(),(p&q).bit_count(),int((p|q)!=15)
    seen=set()
    for original in forbidden:
        a,b,n,m,ep,cross,eq=original
        for u,v,nu,nv,e1,e2 in ((a,b,n,m,ep,eq),(b,a,m,n,eq,ep)):
            for p in cell_options:
                for q in cell_options:
                    if p>=q or (x[p],x[q])!=(nu,nv) or relation(p,q)!=relation(u,v):continue
                    mark=(p,q,e1,cross,e2)
                    if mark in seen:continue
                    seen.add(mark)
                    choices=[k for k,h in cell_options[p] if h[3]==e1]
                    choices.extend(k for k,h in cell_options[q] if h[3]==e2)
                    direction=addvar("cut_"+"_".join(map(str,mark)),1)
                    M=nu*nv+1
                    # When both edge totals match, exactly one side of the gap is chosen.
                    left={k:M for k in choices};left[edge[p,q]]=1;left[direction]=M
                    right={k:-M for k in choices};right[edge[p,q]]=1;right[direction]=M
                    row("no-pair-upper-"+str(mark),left,None,cross-1+3*M)
                    row("no-pair-lower-"+str(mark),right,cross+1-2*M,None)
    S=43 if regular else sum((d-21)**2 for d in degrees)
    S+=int(S%2==0)
    if not disjoint:row("unavoidable-score",weight,F(6)-F(34314,5719+S))
    high_in_cell={p:[] for p in CELLS}
    local_upper=(90,96,101,105,110)
    if disjoint:
        assert all(19<=d<=23 for d in degrees)
        heavy=[e for n,e in zip(c,EDGES) if n>=10]
        assert len(heavy)==2 and not set(heavy[0])&set(heavy[1]) and max(c)>=12
    for i,d in enumerate(degrees):
        U=signed(1<<i,0);B=signed(0,1<<i)
        root_const=3+sum((p.bit_count()-1)*x[p] for p in U)
        lower=LO[d-18]
        if d==23 and 24 in degrees:lower=max(lower,104)
        row(f"red-triangles-{i}",induced(U),lower-root_const,HI[d-18]-root_const)
        blue_total=cross_total(B)
        row(f"blue-triangles-{i}",induced(B),blue_total-HI[24-d],blue_total-LO[24-d])
        if disjoint:
            # In either color the high neighbors of a vertex form an independent set.
            # A red neighbor in a cell containing this root's marked mate must be low.
            mate=next(j for e in heavy if i in e for j in e if j!=i)
            row(f"red-noadj-triangle-{i}",induced(U),None,local_upper[d-19]-root_const)
            row(f"blue-noadj-triangle-{i}",induced(B),blue_total-local_upper[23-d],None)
            for red,region in ((True,U),(False,B)):
                pool=[]
                for p in sorted(region):
                    if not x[p]:continue
                    cap=x[p] if not red or not (p>>mate&1) else 0
                    v=addvar(f"heavy_{int(red)}_{i}_{p}",cap);pool.append(v)
                    if red:high_in_cell[p].append(v)
                    # Total own-color codegrees over all i-x with x in this cell.
                    coeff=star(p,region)
                    if red:
                        const=x[p]*(p.bit_count()-1)
                    else:
                        coeff={j:-z for j,z in coeff.items()};const=x[p]*(42-d-1)
                    low=dict(coeff);low[v]=-10;row(f"inc-low-{i}-{p}",low,-const,None)
                    high=dict(coeff);high[v]=-4;row(f"inc-high-{i}-{p}",high,None,9*x[p]-const)
                row(f"high-count-{red}-{i}",{v:1 for v in pool},0,3 if red else 4)
    if disjoint:
        for p,counts in high_in_cell.items():
            if counts:row(f"exclusive-red-high-{p}",{v:1 for v in counts},0,x[p])
    for p in CELLS:
        if x[p]:
            dlow=dhigh=regular
            if not regular:dlow,dhigh=(19,23) if disjoint else (18,24)
            row(f"degrees-{p}",star(p,set(CELLS)),x[p]*(dlow-p.bit_count()),x[p]*(dhigh-p.bit_count()))
    for signs in product(range(3),repeat=4):
        I=sum(1<<i for i in ROOTS if signs[i]==1)
        J=sum(1<<i for i in ROOTS if signs[i]==2)
        U=signed(I,J)
        n=sum(x[p] for p in U)
        red_size=5-I.bit_count();blue_size=5-int(bool(J))
        row(f"induced-{I}-{J}",induced(U),comb(n,2)-turan(n,blue_size),turan(n,red_size))
        for p in CELLS:
            if not x[p]:continue
            # A red neighbour sees the clique {vertex} union (I intersect p) in red.
            # A blue neighbour sees a blue pair when some j in J is blue to vertex.
            ar=max(I.bit_count(),1+(I&p).bit_count())
            bb=1+int(bool(J&~p))
            red_limit=ramsey(5-ar,blue_size)-1
            blue_limit=ramsey(red_size,5-bb)-1
            if not J:
                red_limit-=(p&~I).bit_count()
                blue_limit-=(15&~(p|I)).bit_count()
            available=n-int(p in U)
            upper=min(available,red_limit)
            lower=max(0,available-blue_limit)
            if lower or upper<available:
                row(f"row-{p}-{I}-{J}",star(p,U),x[p]*lower,x[p]*upper)
    return x,variables,rows

def verify(variables,rows,witness):
    assert variables.keys()==witness.keys()
    assert all(type(witness[k]) is int and 0<=witness[k]<=v for k,v in variables.items())
    for label,co,lo,hi in rows:
        value=sum(v*witness[k] for k,v in co.items())
        assert (lo is None or lo<=value) and (hi is None or value<=hi),(label,value,lo,hi)

def run(degrees,t,c,regular,output,seconds,relax,cell_rows,forbidden=(),balanced=False,disjoint=False):
    import highspy as hs
    x,variables,rows=spec(degrees,t,c,regular,cell_rows,forbidden,disjoint)
    h=hs.Highs();h.setOptionValue("output_flag",False);h.setOptionValue("threads",1)
    h.setOptionValue("time_limit",seconds)
    kind=hs.HighsVarType.kContinuous if relax else hs.HighsVarType.kInteger
    xs={k:h.addVariable(lb=0,ub=ub,type=kind) for k,ub in variables.items()}
    for name,co,lo,hi in rows:
        expr=h.expr()
        for k,v in co.items():expr+=float(v)*xs[k]
        if lo is not None and lo==hi:h.addConstr(expr==float(lo))
        else:
            if lo is not None:h.addConstr(expr>=float(lo))
            if hi is not None:h.addConstr(expr<=float(hi))
    if balanced:
        objective=h.expr()
        for key,var in xs.items():
            if key.startswith("e_"):
                deviation=h.addVariable(lb=0)
                h.addConstr(deviation>=2*var-variables[key])
                h.addConstr(deviation>=variables[key]-2*var)
                objective+=deviation
        h.setObjective(objective)
    h.run()
    status=h.modelStatusToString(h.getModelStatus())
    info=dict(degrees=degrees,t=t,c=c,regular=regular,populations=x,status=status,relax=relax,cell_rows=cell_rows,pair_cuts=list(forbidden),balanced=balanced)
    if h.getModelStatus()==hs.HighsModelStatus.kOptimal and not relax:
        witness={k:round(h.val(val)) for k,val in xs.items()}
        verify(variables,rows,witness)
        info["witness"]=witness
    if disjoint:info["disjoint"]=True
    Path(output).write_text(json.dumps(info,indent=2)+"\n")
    print(status, "cells",x,"variables",len(variables),"rows",len(rows),"checked integer witness", "witness" in info)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("degrees",help="four marked degrees, comma-separated")
    parser.add_argument("t",help="four triangle codegrees in omitted-vertex order, comma-separated")
    parser.add_argument("c",help="six edge codegrees in lexicographic order, comma-separated")
    parser.add_argument("output");parser.add_argument("--regular",type=int,default=0)
    parser.add_argument("--seconds",type=float,default=25)
    parser.add_argument("--relax",action="store_true")
    parser.add_argument("--cell-rows",action="store_true")
    parser.add_argument("--cuts",help="JSON list of independently refuted local triples")
    parser.add_argument("--balanced",action="store_true")
    parser.add_argument("--disjoint",action="store_true",help="opposite marked root with no adjacent-heavy quartet anywhere")
    z=parser.parse_args()
    deg,t,c=([int(x) for x in s.split(",")] for s in (z.degrees,z.t,z.c))
    assert len(deg)==len(t)==4 and len(c)==6 and all(18<=d<=24 for d in deg)
    assert not z.regular or deg==[z.regular]*4
    run(deg,t,c,z.regular,z.output,z.seconds,z.relax,z.cell_rows,json.loads(Path(z.cuts).read_text()) if z.cuts else [],z.balanced,z.disjoint)

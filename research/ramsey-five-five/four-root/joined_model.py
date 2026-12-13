"""Two-color degree and triangle identities for the 15 cells of an opposite-edge root."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import argparse
import json
from aggregate import CELLS, EDGES, LO, spec, verify

M = {19:90, 20:96, 21:100, 22:105, 23:110}


def model(degrees, triples, pairs, hist, cell_rows, marked_maxima=False):
    N = dict(zip(range(19,24),hist))
    m = sum(d*n for d,n in N.items())//2
    assert sum(hist)==43 and 2*m==sum(d*n for d,n in N.items())
    S = sum((d-21)**2*n for d,n in N.items())
    slack = (N[21]-11*(N[19]+N[23]))//2
    assert slack>=0 and S%2 and N[21]-11*(N[19]+N[23])==2*slack
    local_max = sum(M[d]*n for d,n in N.items())
    blue_max = sum(M[42-d]*n for d,n in N.items())
    assert 2*(local_max+blue_max-slack)==3*(5719+S)
    x,variables,rows=spec(degrees,triples,pairs,0,cell_rows,(),True)
    def var(name,maximum):
        assert maximum>=0 and name not in variables
        variables[name]=maximum
        return name
    def row(name,co,lo=None,hi=None):
        rows.append((name,{k:v for k,v in co.items() if v},lo,hi))
    def eq(name,co,value=0):
        row(name,co,value,value)
    marked=Counter(degrees)
    sizes={};miss_red={};miss_blue={};hi={}
    for p in CELLS:
        for d in N:
            bound=min(x[p],N[d]-marked[d])
            assert bound>=0
            if not bound:continue
            key=(p,d);hi[key]=bound
            sizes[key]=var(f'z_{p}_{d}',bound)
            for color,dd,loss in (('r',d,miss_red),('b',42-d,miss_blue)):
                delta=M[dd]-LO[dd-18]
                loss[key]=var(f'def_{color}_{p}_{d}',min(slack,delta*bound))
                row('deficit-cap-'+loss[key],{loss[key]:1,sizes[key]:-delta},None,0)
    for p in CELLS:eq(f'cell-population-{p}',{k:1 for (q,d),k in sizes.items() if q==p},x[p])
    for d in N:eq(f'global-degree-{d}',{k:1 for (p,l),k in sizes.items() if d==l},N[d]-marked[d])
    # Red edges are counted once at cell level and once by the two degrees.
    edges={};inc={s:[] for s in sizes};block={}
    for a,b in combinations_with_replacement(sizes,2):
        p,d=a;q,g=b
        bound=comb(hi[a],2) if a==b else hi[a]*hi[b]
        if not bound:continue
        e=var(f'cross_{p}_{d}_{q}_{g}',bound);edges[a,b]=e
        if a==b:
            row('simple-'+e,{e:2,sizes[a]:1-hi[a]},None,0)
            inc[a].append((g,2,e))
        else:
            row('simple-a-'+e,{e:1,sizes[a]:-hi[b]},None,0)
            row('simple-b-'+e,{e:1,sizes[b]:-hi[a]},None,0)
            inc[a].append((g,1,e));inc[b].append((d,1,e))
        block.setdefault(tuple(sorted((p,q))),[]).append(e)
    for p,q in combinations_with_replacement(CELLS,2):
        e=f'e_{p}_{q}'
        if e in variables:eq('join-block-'+e,{e:-1,**{k:1 for k in block.get((p,q),())}})
    for (p,d),count in sizes.items():
        vals=inc[p,d]
        eq(f'group-degree-{p}-{d}',{count:-(d-p.bit_count()),**{e:n for g,n,e in vals}})
        # Total colored triangle deficit at a vertex u of degree d equals
        # M(d)+M(42-d)-C(42-d,2)+m minus the red neighbor degree sum.
        rhs=M[d]+M[42-d]-comb(42-d,2)+m-21*d
        known=sum(degrees[i]-21 for i in range(4) if p>>i&1)
        co={count:known-rhs,miss_red[p,d]:1,miss_blue[p,d]:1}
        co.update({e:n*(g-21) for g,n,e in vals})
        eq(f'group-triangle-{p}-{d}',co)
    exposed={}; root_red=[];root_blue=[]
    allowed=set()
    if marked_maxima:
        source=Path(__file__).with_name('marked-local-maxima.tsv')
        allowed={tuple(map(int,line.split())) for line in source.read_text().splitlines()}
    for i,d in enumerate(degrees):
        R={p for p in CELLS if p>>i&1}
        B=set(CELLS)-R
        mate=next(j for (v,w),c in zip(EDGES,pairs) if i in (v,w) and c>=10 for j in (v,w) if j!=i)
        for isred,region,dd,loss in ((True,R,d,root_red),(False,B,42-d,root_blue)):
            unit=var(f'marked_def_{int(isred)}_{i}',min(slack,M[dd]-LO[dd-18]))
            loss.append(unit)
            if marked_maxima and isred and dd in (19,21):
                tips=[(pairs[EDGES.index(tuple(sorted((i,j))))],triples[j]) for j in range(4) if j!=i]
                flag=tuple(sorted(4*(v-1)+t-1 if dd==19 else v for v,t in tips))
                if (dd,*flag) not in allowed:row('missing-max-flag-'+str(i),{unit:1},1,None)
            induced={f'e_{p}_{q}':1 if isred else -1 for p,q in combinations_with_replacement(sorted(region),2)
                     if f'e_{p}_{q}' in variables}
            constant=3+sum((p.bit_count()-1)*x[p] for p in region) if isred else comb(dd,2)
            eq('marked-triangles-'+unit,{unit:1,**induced},M[dd]-constant)
            use={}
            for p in sorted(region):
                old=f'heavy_{int(isred)}_{i}_{p}'
                if old not in variables:continue
                parts={}
                for (q,g),z in sizes.items():
                    if p!=q:continue
                    h=var(f'high_{int(isred)}_{i}_{p}_{g}',min(variables[old],hi[p,g]))
                    parts[h]=1;use[h]=g if isred else 42-g
                    row('within-group-'+h,{h:1,z:-1},None,0)
                    if isred:exposed.setdefault((p,g),[]).append(h)
                eq('heavy-refinement-'+old,{old:-1,**parts})
            if dd in (19,20):
                # At the maximum there are exactly four high neighbors,
                # with ambient color degree sum at least 86. Both constraints
                # become tautologies at a positive deficit.
                fixed=1 if isred else 0
                row('attain-high-count-'+unit,{unit:4,**{k:1 for k in use}},4-fixed,None)
                fixed_degree=degrees[mate] if isred else 0
                row('attain-high-sum-'+unit,{unit:86,**use},86-fixed_degree,None)
    for a,items in exposed.items():
        row('distinct-red-high-'+str(a),{sizes[a]:-1,**{k:1 for k in items}},None,0)
    red_short=var('total_red_deficit',slack)
    eq('red-deficit',{red_short:-1,**{v:1 for v in list(miss_red.values())+root_red}})
    eq('blue-deficit',{red_short:1,**{v:1 for v in list(miss_blue.values())+root_blue}},slack)
    k=var('total_red_triangles',local_max//3)
    eq('triangle-congruence',{k:3,red_short:1},local_max)
    return x,variables,rows


def main():
    ap=argparse.ArgumentParser()
    for k in ('degrees','t','c','hist'):ap.add_argument(k)
    ap.add_argument('output',type=Path);ap.add_argument('--seconds',type=float,default=30)
    ap.add_argument('--no-cell-rows',action='store_true');ap.add_argument('--verify',action='store_true')
    ap.add_argument('--marked-maxima',action='store_true')
    z=ap.parse_args()
    args=[list(map(int,v.split(','))) for v in (z.degrees,z.t,z.c,z.hist)]
    x,variables,rows=model(*args,not z.no_cell_rows,z.marked_maxima)
    if z.verify:
        w=json.loads(z.output.read_text())['witness'];verify(variables,rows,w)
        print(len(variables),'integer variables',len(rows),'exactly checked constraints');return
    import highspy as hs
    h=hs.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('time_limit',z.seconds)
    xs={k:h.addVariable(lb=0,ub=v,type=hs.HighsVarType.kInteger) for k,v in variables.items()}
    for name,co,lo,hi in rows:
        v=h.expr()
        for k,w in co.items():v+=float(w)*xs[k]
        if lo is not None and lo==hi:h.addConstr(v==float(lo))
        else:
            if lo is not None:h.addConstr(v>=float(lo))
            if hi is not None:h.addConstr(v<=float(hi))
    h.run();rec=dict(degrees=args[0],t=args[1],c=args[2],hist=args[3],cells=x,
                     status=h.modelStatusToString(h.getModelStatus()),variable_count=len(variables),row_count=len(rows))
    if h.getSolution().value_valid:
        w={k:round(h.val(v)) for k,v in xs.items()};verify(variables,rows,w);rec['witness']=w
    z.output.write_text(json.dumps(rec,indent=2)+'\n')
    print(rec['status'],len(variables),'variables',len(rows),'rows','integer witness' if 'witness' in rec else 'no verified point')

if __name__=='__main__':main()

"""Enumerate every triple-cell labeling in a low-branching anchored population."""
import json,sys
from fractions import Fraction
from itertools import combinations,product,permutations
from functools import lru_cache
from pathlib import Path
from coupled_row_loads import spec,optimize,PAIRS,DEN
from exterior_row_loads import setup,cliques

@lru_cache(None)
def move_mask(a,b,m,p,q):return sum(1<<(i*b+j) for i in range(a) for j in range(b) if m>>(p[i]*b+q[j])&1)

def canon(t,blocks):
    actions=[tuple(permutations(range(z-1))) for z in t]
    return min(tuple(move_mask(t[i]-1,t[j]-1,m,p[i],p[j]) for (i,j),m in zip(PAIRS,blocks)) for p in product(*actions))

def enumerate_cores(d,t,c,table):
    lists=[table[c[5-p],t[i],t[j]] for p,(i,j) in enumerate(PAIRS)];mx=[max(s for m,s in dom) for dom in lists];goal=(3*DEN+66)//67;slack=sum(mx)-goal
    labs=good=0;orbits={}
    for vals in product(*([v for v in dom if v[1]>=top-slack] for top,dom in zip(mx,lists))):
        if sum(s for _,s in vals)<goal:continue
        blocks=tuple(m for m,_ in vals);labs+=1
        a,_=setup(t,c,d,blocks);full=(1<<len(a))-1;b=[full^z^(1<<i) for i,z in enumerate(a)]
        if any(w for _,w in cliques(b,full)[4]):continue
        good+=1;rep=canon(t,blocks);orbits[rep]=orbits.get(rep,0)+1
    return labs,good,orbits


def tables(path):
    table={}
    for l in path.read_text().splitlines():
        n,a,b,m,lo,hi=map(int,l.split());table.setdefault((n,a,b),[]).append((m,(2*n-19)*(DEN//(lo if n>=10 else hi))))
    return table

if __name__=='__main__':
    dsource,regular,ltab,idx,out=sys.argv[1:];idx=int(idx);d,*v=map(int,Path(regular).read_text().splitlines()[idx].split());t=v[:4];c=v[4:];table=tables(Path(ltab));labs,good,orbits=enumerate_cores(d,t,c,table);print(idx,labs,good,len(orbits),flush=True);result=[]
    for blocks,count in sorted(orbits.items()):
        status,proof=optimize(spec(dsource,d,t,c,blocks));result.append({'blocks':blocks,'labelings':count,'status':status,'proof':proof});print(blocks,count,status,len(proof['terms']) if proof else 0,flush=True)
    Path(out).write_text(json.dumps({'id':idx,'d':d,'t':t,'c':c,'score_admissible_labelings':labs,'five_free_labelings':good,'orbits':result},separators=(',',':'))+'\n')

"""Optimize reciprocal score over actual edge strata admitting four red label cliques."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product
from math import lcm
from pathlib import Path
import argparse

E=tuple(combinations(range(4),2))


@lru_cache(None)
def requirements(s):
    options=[tuple(z for z in range(16) if z.bit_count()==k) for k in s]
    options[0]=((1<<s[0])-1,)
    rows={}
    for labels in product(*options):
        needs=tuple((labels[i]&labels[j]).bit_count() for i,j in E)
        rows.setdefault(needs,labels)
    minimal=[]
    for req in sorted(rows,key=lambda x:(sum(x),x)):
        if not any(all(a<=b for a,b in zip(old,req)) for old,lab in minimal):
            minimal.append((req,rows[req]))
    return minimal


def tables(path):
    roles=defaultdict(dict);scale=1
    for line in path.read_text().splitlines()[1:]:
        n,a,b,h,lo,hi=map(int,line.split());roles[n,a,b][h]=hi;scale=lcm(scale,h)
    return roles,scale


def lists(roles,scale):
    optimum={};exact={}
    for k,r in roles.items():
        n,a,b=k
        exact[k]={m:max(((2*n-19)*(scale//h),h) for h,nmatch in r.items() if nmatch==m) for m in set(r.values())}
        optimum[k]=tuple(max((v for q,v in exact[k].items() if q>=need),default=(-10**16,0)) for need in range(4))
    return optimum,exact


def best(rows,options):
    raw=sum(r[0][0] for r in rows);value=-10**18;selection=None
    for demand,labels in options:
        a,b,c,d,e,f=(r[j] for r,j in zip(rows,demand))
        score=a[0]+b[0]+c[0]+d[0]+e[0]+f[0]
        if score>value:value=score;selection=(labels,tuple(z[1] for z in (a,b,c,d,e,f)))
        if score==raw:break
    assert value>-10**15
    return raw,value,selection


def inputs(path):
    with path.open() as f:
        for line in f:
            row=tuple(map(int,line.split()))
            assert len(row)==10
            t=row[:4];yield row,tuple(z-1 for z in t),row[4:]


def main():
    p=argparse.ArgumentParser();p.add_argument('capacities',type=Path);p.add_argument('frames',type=Path);p.add_argument('out',type=Path)
    a=p.parse_args();roles,scale=tables(a.capacities);opt,_=lists(roles,scale)
    stats=Counter();loss=Counter();max_loss=(0,None);max_ratio=(0,None)
    with a.out.open('w') as log:
        print('t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 raw_score_scaled synchronized_score_scaled mask0 mask1 mask2 mask3 h01 h02 h03 h12 h13 h23',file=log)
        for frame,s,c in inputs(a.frames):
            keys=tuple((c[5-k],min(s[i],s[j]),max(s[i],s[j])) for k,(i,j) in enumerate(E))
            raw,score,(labels,hs)=best([opt[k] for k in keys],requirements(s))
            assert raw*2860>=3*scale and all(h>0 for h in hs)
            stats['frames']+=1;stats['same optimum']+=score==raw;stats['some loss']+=score<raw
            stats['fixed score still passes']+=score*2860>=3*scale
            stats['raw regular score passes']+=raw*2881>=129*scale
            stats['synchronized regular score passes']+=score*2881>=129*scale
            if score<raw:
                loss[s]+=1
                if raw-score>max_loss[0]:max_loss=(raw-score,(frame,raw,score))
                if raw>max_ratio[0] and score*2860<3*scale:max_ratio=raw,(frame,raw,score)
                print(*frame,raw,score,*labels,*reversed(hs),file=log)
    print('scale',scale)
    for k,v in stats.items():print(k,v)
    print('losses by part sizes',sorted(loss.items()))
    print('maximum score loss',max_loss)
    print('highest original score among cover failures',max_ratio)

if __name__=='__main__':main()

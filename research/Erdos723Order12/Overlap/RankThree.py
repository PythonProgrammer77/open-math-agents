"""Exact projective direction profiles and possible line traces of small 3-spaces."""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

def normalize(x):
    x=tuple(i%3 for i in x)
    c=next((i for i in x if i),0)
    return tuple(i*c%3 for i in x)
R=sorted({normalize(v) for v in product(range(3),repeat=3) if any(v)})
L=[{i for i,v in enumerate(R) if sum(x*y for x,y in zip(v,l))%3==0} for l in R]
def gen(f):
    return [R.index(normalize(f(*v))) for v in R]
G=[gen(f) for f in (lambda x,y,z:(y,x,z),lambda x,y,z:(x,z,y),lambda x,y,z:(x+y,y,z),lambda x,y,z:(2*x,y,z))]
def profiles(u):
    target=3*(u-26);seen=set()
    options=[0]+list(range(2,(u-18)//3+1))
    def seq(rest,word):
        if len(word)==13:
            if rest==0:yield tuple(word)
            return
        for k in options:
            if 0<=rest-k<=max(options)*(12-len(word)):
                yield from seq(rest-k,word+[k])
    for ks in seq(target,[]):
        if ks in seen:continue
        orbit=[ks];seen.add(ks)
        for item in orbit:
            for gen in G:
                dest=tuple(item[i] for i in gen)
                if dest not in seen:seen.add(dest);orbit.append(dest)
        n=tuple(u-24-sum(k for k,l in zip(ks,L) if v in l) for v in range(13))
        if min(n)>=0:yield ks,n,len(orbit)

def traces(ks,n):
    light=[l for k,l in zip(ks,L) if k==0]
    core=[v for v in range(13) if all(not k or v not in l for k,l in zip(ks,L))]
    constraints=[tuple(int(v not in l) for v in range(13)) for l in light]+[tuple(int(w!=v) for w in range(13)) for v in core]
    items=[v for v in range(13) if n[v]]
    patterns=[]
    def add(start,row,count,sums,charges):
        if count>=2 and (0,0,0) in sums:patterns.append(tuple(row))
        if count==13:return
        for j in range(start,len(items)):
            v=items[j]
            if row[v]>=n[v]:continue
            nc=[c+line[v] for c,line in zip(charges,constraints)]
            if max(nc,default=0)>3:continue
            ns={tuple((x+t*y)%3 for x,y in zip(s,R[v])) for s in sums for t in (1,-1)}
            row[v]+=1;add(j,row,count+1,ns,nc);row[v]-=1
    add(0,[0]*13,0,{(0,0,0)},[0]*len(constraints))
    return patterns

def check_pencils(n,patterns):
    for v in range(13):
        if not n[v]:continue
        target=tuple(m-int(i==v) for i,m in enumerate(n))
        choices=[tuple(x-int(i==v) for i,x in enumerate(t)) for t in patterns if t[v]]
        opts=[[p for p in choices if p[i]] for i in range(13)]
        @lru_cache(None)
        def fit(left,rest):
            total=sum(left)
            if not rest:return not total
            if total<rest or total>rest*12:return False
            smallest=None
            for i,count in enumerate(left):
                if count:
                    viable=[p for p in opts[i] if all(a<=b for a,b in zip(p,left))]
                    if not viable:return False
                    if smallest is None or len(viable)<len(smallest):smallest=viable
            return smallest is not None and any(fit(tuple(b-a for a,b in zip(p,left)),rest-1) for p in smallest)
        if not fit(target,13):return v
    return -1

def main(u):
    from json import dumps
    data=[]
    for ks,n,o in profiles(u):
        ts=traces(ks,n);v=check_pencils(n,ts)
        data.append(dict(k=ks,n=n,orbit=o,trace_count=len(ts),pencil_fails_at=v))
    print(u,len(data),'profiles,',sum(d['pencil_fails_at']==-1 for d in data),'survive individual pencils',flush=True)
    (Path(__file__).resolve().parent/f'rank-three-{u}.json').write_text(dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':
    for u in map(int,sys.argv[1:]):main(u)

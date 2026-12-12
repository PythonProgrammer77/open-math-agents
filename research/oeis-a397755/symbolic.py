"""Find affine templates in large starting rows with a bounded set of prime offsets."""
from functools import lru_cache
from math import isqrt
from collections import Counter
import json,sys
from pathlib import Path

@lru_cache(None)
def isprime(p): return p>=2 and all(p%q for q in range(2,isqrt(p)+1))
primes=[p for p in range(3,2500,2) if isprime(p)]
def add(x,p): return (x[0],x[1]+p)
def diff(x,y):
    a,b=x[0]-y[0],x[1]-y[1]
    return (a,b) if (a,b)>=(0,0) else (-a,-b)
def trajectory(h, positives, cutoff):
    x,d=(0,9),(1,-10-2*h)
    history=frozenset((7,))
    queries=set()
    trace=[]
    for k in range(cutoff):
        for p in primes:
            if p in history: continue
            a,b=add(d,p)
            if a: queries.add((a,b))
            if not (isprime(b) if a==0 else (a,b) in positives):break
        else: return trace
        nxt=add(d,p)
        history=history|{p}
        x,d=nxt,diff(nxt,x)
        trace.append((x,d,history,p,frozenset(queries)))
        if d==(0,0):break
    return trace
def find(positives,h,T):
    A=trajectory(0,positives,T);B=trajectory(h,positives,T)
    for i,(u,v) in enumerate(zip(A,B)):
        if u[:3]==v[:3]:
            queries=u[4]|v[4]
            return {'h':h,'steps':i+1,'prime':sorted(positives&queries),'composite':sorted(queries-positives),
                    'p':[r[3] for r in A[:i+1]],'q':[r[3] for r in B[:i+1]],'x':u[0],'d':u[1]}
if __name__=='__main__':
    results=[]
    T=int(sys.argv[1]) if len(sys.argv)>1 else 27
    for h in range(1,22):
        for c in range(-201,201,2):
            m=find(frozenset({(1,c)}),h,T)
            if m:results.append(m)
    results.sort(key=lambda m:(len(m['prime']),m['steps'],len(m['composite']),m['h']))
    print(json.dumps(dict(total=len(results),steps=Counter(r['steps'] for r in results),templates=results[:12]),indent=2))

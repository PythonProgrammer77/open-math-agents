"""Test the translation-averaged difference equations for a cyclic triangle of order 11."""
from math import comb
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
N=11
def transversals():
    f=[0]*N
    def dfs(i,cols,symbols):
        if i==N:yield tuple(f);return
        for y in range(N):
            s=(i+y)%N
            if y in cols or s in symbols:continue
            f[i]=y;yield from dfs(i+1,cols|{y},symbols|{s})
    return dfs(1,{0},{0})
def diff(f):
    r=Counter()
    for i in range(1,N):
        for j in range(1,N):
            if i!=j:r[(j-i)%N,(f[j]-f[i])%N]+=1
    assert sum(r.values())==90
    return r
def main():
    cand=list(transversals())
    print('normalized full transversals',len(cand))
    H=set(((a,b) for a in range(1,N) for b in range(1,N) if (a+b)%N))
    assert len(H)==90
    ds=[diff(f) for f in cand];assert all(set(r)<=H for r in ds)
    print('number of single-shape completions',sum(len(r)==90 for r in ds),
          'maximum distinct differences',max(map(len,ds)))
    slopes={1,5,9} # harmonic orbit of slopes 1, -2, -1/2 under the three coordinate permutations
    stats=Counter(sum(r[a,b] for a,b in H if b*pow(a,-1,N)%N in slopes) for r in ds)
    print('harmonic difference counts',dict(sorted(stats.items())))
    # Full difference vectors averaged by the linear symmetries fixing three directions.
    from itertools import permutations
    def orbit(f):
        pts=[(a,f[a],(-a-f[a])%N) for a in range(N)]
        result=set()
        for x,y,_ in permutations(range(3)):
            for s in range(1,N):
                v=[0]*N
                for p in pts:v[s*p[x]%N]=s*p[y]%N
                result.add(tuple(v))
        return sorted(result)
    by={f:r for f,r in zip(cand,ds)}
    samples=[]
    for f in cand:
        orb=orbit(f)
        if f==orb[0]:
            sz=len(orb);w=Counter()
            for h in orb:w.update(by[h])
            orbit_values=set(w[h] for h in H)
            if orbit_values=={sz}:
                samples.append((f,sz))
    print('single symmetry orbit reaches the rational mean',len(samples),'example',samples[:1])
if __name__=='__main__':main()

"""Independent enumeration of the signed support-30 inputs and remaining trace types."""
from collections import Counter,defaultdict
from itertools import product,combinations_with_replacement
from math import comb
from pathlib import Path
import sys,json
from TypePencils30 import HERE,point_options
sys.path.insert(0,str(HERE.parent/'Overlap'))
from RankThree import R,profiles


def signed_inputs(w,m):
    rays=[a for a,z in zip(R,w) if z==0]
    active=[i for i,n in enumerate(m) if n]
    def side(ids):
        for plus in product(*(range(m[i]+1) for i in ids)):
            key=tuple(sum((2*t-m[i])*((sum(x*y for x,y in zip(a,R[i]))+1)%3-1)
                          for i,t in zip(ids,plus)) for a in rays)
            yield key,plus
    mid=len(active)//2
    left=defaultdict(list)
    for k,t in side(active[:mid]):left[k].append(t)
    for k,t in side(active[mid:]):
        for u in left[tuple(-a for a in k)]:
            pos=[0]*13
            for i,b in zip(active,u+t):pos[i]=b
            yield pos+[a-b for a,b in zip(m,pos)]


def admissible(w,n):
    vals=R+[tuple(-v%3 for v in a) for a in R]
    short=[a for a,z in zip(R,w) if z==0]
    hits=[[j for j,a in enumerate(short) if sum(u*v for u,v in zip(a,x))%3] for x in vals]
    options=[((),(0,0,0),[0]*len(short))]
    for i,count in enumerate(n):
        if not count:continue
        old=options.copy()
        for t,s,h in old:
            for b in range(1,min(count,13-len(t))+1):
                if any(h[j]+b>3 for j in hits[i]):break
                c=h.copy()
                for j in hits[i]:c[j]+=b
                u=tuple((s[k]+b*vals[i][k])%3 for k in range(3))
                options.append((t+(i,)*b,u,c))
    return sorted(t for t,s,h in options if t and not any(s))


def surviving(w,n,check_thirty=True):
    blocks=admissible(w,n);signs=[i for i,c in enumerate(n) if c]
    opts={}
    for x in signs:
        pen=point_options(n,blocks,x)
        if not pen:return
        opts[x]=[Counter(p) for p in pen]
    low=[];high=[]
    count=list(map(Counter,blocks))
    for j,b in enumerate(count):
        low.append(max((n[x]*min(p[j] for p in opts[x])+k-1)//k for x,k in b.items()))
        high.append(min(n[x]*max(p[j] for p in opts[x])//k for x,k in b.items()))
    for i,j in combinations_with_replacement(signs,2):
        pairs=lambda c:comb(c[i],2) if i==j else c[i]*c[j]
        slack=pairs(n)-sum(v*pairs(c) for v,c in zip(low,count))
        if slack<0:return
        for h,c in enumerate(count):
            if z:=pairs(c):high[h]=min(high[h],low[h]+slack//z)
    if any(u>v for u,v in zip(low,high)):return
    for k,b in enumerate(count):
        if len(blocks[k])<=4 or not high[k]:continue
        for i,v in b.items():
            if v<2:continue
            need=comb(n[i],2)
            possible=1
            for j,c in enumerate(count):
                a=comb(c[i],2)
                if not a:continue
                old=possible;possible=0
                for m in range(max(low[j],int(j==k)),high[j]+1):
                    possible |= old<<(m*a)
                possible &= (1<<(need+1))-1
            if not (possible>>need&1):high[k]=0
    if any(u>v for u,v in zip(low,high)):return
    live=sorted(b for b,v in zip(blocks,high) if v)
    if check_thirty:
        assert all(2<=len(b)<=4 for b in live)
        assert all(not any((j+13)%26 in b for j in b) for b in live if len(b)>2)
        assert sum(a*b for a,b in zip(n[:13],n[13:]))==27
    return live


def main():
    expected=json.loads((HERE/'Inputs/support30.json').read_text())['instances']
    results={};total=0;signs=0
    for w,m,orb in profiles(30):
        nums=list(signed_inputs(w,m));total+=orb;signs+=len(nums)
        for n in nums:
            live=surviving(w,n)
            if live and n<=n[13:]+n[:13]:
                results[tuple(n)]=(tuple(18+3*t for t in w),live)
    assert total==2886 and signs==136 and len(results)==len(expected)==5
    for o in expected:
        assert results[tuple(o['multiplicities'])]==(tuple(o['ray_weights']),sorted(map(tuple,o['patterns'])))
    print('Independently verified 2886 assignments, six orbits, 136 balanced signings, all five signed inputs and their allowed blocks.')


if __name__=='__main__':main()

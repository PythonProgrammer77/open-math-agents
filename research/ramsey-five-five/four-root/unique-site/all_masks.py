from functools import cache
from itertools import combinations,combinations_with_replacement as mult,permutations
from collections import Counter
import json,sys
Q=range(4)
pair=list(combinations(Q,2))
typ={k:tuple(m for m in range(1,16) if m.bit_count()==k) for k in range(1,5)}
eq=tuple(range(24))
mapping=tuple(tuple(sum(1<<p[i] for i in Q if m>>i&1) for m in range(16)) for p in permutations(Q))
def mapped(seq,p):
    return tuple(sorted(mapping[p][e] for e in seq))
@cache
def mult_orbits(weights,n,group):
    out=[]
    for seq in mult(typ[weights],n):
        pseq=[mapped(seq,p) for p in group]
        if seq==min(pseq):
            out.append((seq,tuple(p for p,v in zip(group,pseq) if v==seq)))
    return out
def solvepairs(d,total):
    for x in range(min(d[0],d[1])+1):
        f=total-d[0]-d[1]+x
        if f<0: continue
        for y in range(min(d[0]-x,d[2]-f)+1):
            z=d[0]-x-y
            dd=d[2]-y-f
            ee=d[1]-x-dd
            if min(ee,z,dd)>=0:
                assert z+ee+f==d[3]
                yield [x,y,z,dd,ee,f]
@cache
def b_candidates(k,S,c,b3,b4):
    a1=len(S)
    nb2=10+k-2*b3-3*b4
    ans=[]
    for miss in mult(typ[1],k-a1-b3-2*b4):
        singles=[i for i in typ[1] for _ in range(3-S.count(i)-miss.count(i))]
        for triples in mult(typ[3],b3):
            fixed=singles+list(triples)+[15]*b4
            d=[20-v-sum(m>>i&1 for m in fixed) for i,v in enumerate(c)]
            for counts in solvepairs(d,nb2):
                B=tuple(sorted(fixed+[sum(1<<i for i in ij) for ij,n in zip(pair,counts) for _ in range(n)]))
                ans.append((B,tuple(sum(m>>i&1 and m>>j&1 for m in B) for i,j in pair)))
    return ans
def candidates(k):
    rows=[]
    for a1 in range(k+1):
      for b4 in range((k-a1)//2+1):
       for b3 in range(k-a1-2*b4+1):
        for a4 in range(max(0,3-k+a1),5+k-a1-b3-3*b4):
            a2=k-2*a1+a4; a3=16-k+a1-2*a4
            if min(a2,a3)<0:continue
            for S,g in mult_orbits(1,a1,eq):
             for Y,gg in mult_orbits(2,a2,g):
              for T,ggg in mult_orbits(3,a3,gg):
                A=tuple(sorted(S+Y+T+(15,)*a4))
                c=tuple(sum(m>>i&1 for m in A) for i in Q)
                if min(c)<10 or max(c)>13:continue
                J=tuple(sum(m>>i&1 and m>>j&1 for m in A) for i,j in pair)
                for B,JB in b_candidates(k,S,c,b3,b4):
                    blue=tuple(x+y for x,y in zip(J,JB))
                    if max(blue)>13:continue
                    h=[p for p,cod in zip(pair,blue) if cod>=10]
                    if sum(map(len,h))!=len(set(x for p in h for x in p)): continue
                    if min(mapped(B,p) for p in ggg)!=B:continue
                    rows.append((A,B,c,blue))
    return rows
if __name__=='__main__':
  for k in map(int,sys.argv[1:] or [0,1,2]):
    r=candidates(k)
    assert len(set((A,B) for A,B,c,h in r))==len(r)
    print('P',48-k,'joint',len(r),'local',len(set(t[0] for t in r)),'red spectra',Counter(tuple(sorted(c)) for A,B,c,h in r),flush=True)
    open('P%d.json'%(48-k),'w').write(json.dumps(r,separators=(',',':'))+'\n')

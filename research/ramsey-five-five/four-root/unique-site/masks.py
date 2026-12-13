from collections import Counter
from itertools import combinations,combinations_with_replacement,permutations
from itertools import product
from functools import cache
import json
Q=range(4)
E=list(combinations(Q,2))
masks=[sum(1<<x for x in pair) for pair in E]
perms=list(permutations(Q))
def change(m,perm):
    return sum(1<<perm[i] for i in Q if m & (1<<i))
@cache
def arrangements(m,n,types):
    return [tuple(sorted(vals)) for vals in combinations_with_replacement(types,n)]
def populations():
    out=[]
    for m in (3,4):
        seen=set()
        for Y in combinations_with_replacement(sorted(masks),m):
            qperms=[p for p in perms if tuple(sorted(change(e,p) for e in Y))==Y]
            if min(tuple(sorted(change(e,p) for e in Y)) for p in perms)!=Y: continue
            for T in combinations_with_replacement(Q,16-2*m):
                if min(tuple(sorted(p[i] for i in T)) for p in qperms)!=T:continue
                A=(*Y,*((15^(1<<i)) for i in T),*((15,)*m))
                c=[sum(x>>i&1 for x in A) for i in Q]
                if min(c)<10 or max(c)>13: continue
                J=[sum(x&e==e for x in A) for e in masks]
                for b01,b02 in product(range(8),repeat=2):
                    d=[17-v for v in c]
                    b03=d[0]-b01-b02
                    # b01+b02+b03+b12+b13+b23=10, b12+b13=d[1]-b01
                    b23=10-d[0]-d[1]+b01
                    b12=d[2]-b02-b23
                    b13=d[1]-b01-b12
                    b=[b01,b02,b03,b12,b13,b23]
                    assert all(sum(k for k,e in zip(b,E) if i in e)==d[i] for i in Q)
                    if min(b)<0:continue
                    blue=[a+v for a,v in zip(J,b)]
                    if max(blue)>13:continue
                    heavy=[e for e,v in zip(E,blue) if v>=10]
                    if any(set(i)&set(j) for i,j in combinations(heavy,2)):continue
                    dd=tuple((e,v) for e,v in zip(masks,b))
                    if any(tuple(b)>tuple(dict((change(e,p),v) for e,v in dd)[e] for e in masks) for p in qperms if tuple(sorted(p[i] for i in T))==T):continue
                    out.append((m,Y,T,tuple(c),tuple(b),tuple(blue)))
    return out
if __name__=='__main__':
    out=populations()
    print('multiplicity orbits',Counter(a[0] for a in out))
    for m in (3,4):
        cases=[a for a in out if a[0]==m]
        for k in (1,2,3,4,5):
            print(m,k,len(set(t[k] for t in cases)))
        print('unordered c_i counts',Counter(tuple(sorted(x[3])) for x in cases))
    open('special-p48-masks.json','w').write(json.dumps(out)+'\n')

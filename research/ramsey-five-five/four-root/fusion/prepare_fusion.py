from collections import defaultdict
from itertools import combinations,permutations,product
from pathlib import Path
import os
root=Path(os.environ.get('RAMSEY_CATALOG','../../../ramsey-degree-ledger'))
P=list(combinations(range(4),2)); table=set()
def read(s):
    n=ord(s[0])-63;A=[set() for _ in range(n)];idx=0
    for i in range(n):
        for j in range(i):
            if (ord(s[1+idx//6])-63)>>(5-idx%6)&1:A[i].add(j);A[j].add(i)
            idx+=1
    return A
for n in range(6,14):
    for word in (root/f'r35_{n}.g6').read_text().splitlines():
        H=read(word); h=sum(map(len,H))//2
        for a in range(n):
            for b in H[a]:
                A=H[b]-{a};B=H[a]-{b};O=set(range(n))-(A|B|{a,b})
                pp=sum(j in H[i] for i,j in combinations(O,2));pa=sum(j in H[i] for i in O for j in A);pb=sum(j in H[i] for i in O for j in B);ab=sum(j in H[i] for i in A for j in B)
                assert h==1+len(A)+len(B)+pp+pa+pb+ab
                for X in permutations(A):
                    for Y in permutations(B):
                        m=sum((y in H[x])<<(i*len(Y)+j) for i,x in enumerate(X) for j,y in enumerate(Y))
                        table.add((n,len(X)+1,len(Y)+1,m,h,pp,pa,pb,ab))
Path('matrix-profiles.tsv').write_text(''.join(' '.join(map(str,x))+'\n' for x in sorted(table)))
full=Path(os.environ.get('RAMSEY_FOUR_ROOT','../../../../coord/ramsey-structure/four-root'))/'link-blocks.tsv'
known={tuple(map(int,s.split())) for s in full.read_text().splitlines()[1:]}
assert {(n,ta,tb,h,pp,pa,pb,ab) for n,ta,tb,m,h,pp,pa,pb,ab in table}==known

def patterns(t):
    groups=[];n=0
    for s in t:groups.append(tuple(range(n,n+s-1))); n+=s-1
    blocks=[list(product(groups[a],groups[b])) for a,b in P]
    edges=sum(blocks,[]);idx={e:i for i,e in enumerate(edges)};N=len(edges)
    perms=[]
    for perm in product(*(permutations(g) for g in groups)):
        f=dict(zip(range(n),sum((list(q) for q in perm),[])));perms.append([idx[f[i],f[j]] for i,j in edges])
    seen=set(); result=[]
    for mask in range(1<<N):
        if mask in seen:continue
        orbit={sum(((mask>>i)&1)<<r for i,r in enumerate(per))for per in perms};seen.update(orbit)
        reds={e for i,e in enumerate(edges)if mask>>i&1}
        iff=all(any(e in reds for e in combinations(five,2)) for five in combinations(range(n),5))
        if not iff:continue
        k=0;rows=[]
        for field in blocks:rows.append((mask>>k)&((1<<len(field))-1));k+=len(field)
        result.append((mask,len(orbit),*rows))
    assert len(seen)==1<<N
    return result
S=patterns([1,2,3,4]);Path('shape1234.tsv').write_text(''.join(' '.join(map(str,x))+'\n' for x in S))
print(len(table),len(S),sum(s[1] for s in S))

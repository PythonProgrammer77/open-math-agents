"""Check a five-variable obstruction without the optimizers or their face representation."""
from itertools import combinations
from collections import Counter
from pathlib import Path
n=5
vertices=range(1<<n)
f=2080237503
def prime(mask):
    faces=[]
    for upper in vertices:
        for lower in vertices:
            if lower & ~upper:continue
            if all(mask>>x&1 for x in vertices if not (lower&~x or x&~upper)):
                faces.append((lower,upper))
    return sum(not any((a,b)!=(l,h) and not (a&~l or h&~b) for a,b in faces) for l,h in faces)
def equations(mask):
    for i,j in combinations(range(n),2):
        for root in vertices:
            if (root>>i|root>>j)&1: continue
            corners=[root,root^(1<<i),root^(1<<j),root^(1<<i)^(1<<j)]
            gaps=[x for x in corners if not mask>>x&1]
            if len(gaps)==1:yield i,j,((gaps[0]>>i)^(gaps[0]>>j))&1,root,gaps[0]
def exposed(mask,sign):
    for l in vertices:
        for h in vertices:
            if l&~h:continue
            cube=lambda a,b: all(mask>>(x^sign)&1 for x in vertices if not (a&~x or x&~b))
            if not cube(l,h):continue
            lowers=[l^(1<<i) for i in range(n) if l>>i&1]; uppers=[h^(1<<i) for i in range(n) if not h>>i&1]
            if any(cube(p,h) for p in lowers) or any(cube(l,p) for p in uppers):continue
            if any(mask>>(v^sign)&1 for v in lowers+uppers):return False
    return True
cons=list(equations(f))
feasible=[m for m in vertices if all((((m>>i)^(m>>j))&1)==p for i,j,p,_,_ in cons)]
print('compatible sign choices',feasible,'sign choices exposing every prime face',[m for m in vertices if exposed(f,m)])
pair=next((a,b) for a in cons for b in cons if a[:2]==b[:2] and a[2]!=b[2]);print('two incompatible square constraints',pair)
scores=[prime(f^(1<<i)) for i in vertices]+[prime(f^(1<<i)^(1<<j)) for i,j in combinations(vertices,2)]
print('truth mask',f,'prime count',prime(f),'neighbors',len(scores),'maximum',max(scores),'histogram',sorted(Counter(scores).items()))

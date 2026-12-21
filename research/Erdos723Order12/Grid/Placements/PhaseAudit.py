"""Independent exact tests of the rational pair conditions and the McKay profile."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json

F=Fraction
HERE=Path(__file__).resolve().parent
def orthogonal(x,y):
    return sorted(Counter((a-b)%3 for a,b in zip(x,y)).values())==[4,4,4]

def remaining(known,pool):
    return [w for w in pool if all(orthogonal(w,r) for r in known)]

def split_into_basis(words, needed):
    if not needed:
        yield ()
    for i,w in enumerate(words):
        if len(words)-i<needed:
            break
        others=[v for v in words[i+1:] if orthogonal(w,v)]
        for extra in split_into_basis(others,needed-1):
            yield (w,*extra)

def rank(ws):
 # Restriction of scalars Q(omega)/Q. Multiplication by omega sends (a,b) to (-b,a-b).
 basis={}
 for v in ws:
  a=[(1,0) if x==0 else (0,1) if x==1 else (-1,-1) for x in v]
  for col in ([n for x in a for n in x],[n for x,y in a for n in (-y,x-y)]):
   w=list(map(Fraction,col))
   for j,r in sorted(basis.items()):
    if w[j]:
     z=w[j];w=[a-z*b for a,b in zip(w,r)]
   i=next((k for k,a in enumerate(w) if a),None)
   if i is not None:basis[i]=[a/w[i] for a in w]
  if len(basis)==24:break
 return len(basis)//2

def exact_linear(A,b):
 mat=[list(map(F,r))+[F(v)] for r,v in zip(A,b)];n=len(mat[0])-1;piv=[];k=0
 for i in range(n):
  t=next((j for j in range(k,len(mat)) if mat[j][i]),None)
  if t is None:continue
  mat[k],mat[t]=mat[t],mat[k];s=mat[k][i];mat[k]=[a/s for a in mat[k]]
  for j,w in enumerate(mat):
   if j!=k and w[i]:
    s=w[i];mat[j]=[a-s*u for a,u in zip(w,mat[k])]
  piv.append(i);k+=1
 bad=any(all(x==0 for x in w[:-1]) and w[-1]!=0 for w in mat)
 return bad,len(piv),{j:mat[i][-1] for i,j in enumerate(piv)} if not bad and k==n else None

def run():
    catalogue=json.loads((HERE/'phase-catalogue.json').read_text())
    labels=json.loads((HERE/'mckay-phases.json').read_text())
    fine=[list(map(int,row.split())) for row in (HERE/'fine-labels.txt').read_text().splitlines()]
    tern=[[fine[1+12*j+i][2] for i in range(12)] for j in range(7)]
    for j in range(1,7):
        factor=121 if j==1 else 3**(j-2)
        assert Counter(tern[j])=={0:4,factor:4,2*factor:4}
    expected=[[0]*12]+[[((tern[0][0]//3**j)%3-(v//3**j)%3)%3 for v in tern[0]] for j in range(5)]
    assert labels['known']==expected
    pool=[(0,*v) for v in product(range(3),repeat=11) if v.count(0)==3 and v.count(1)==4]
    assert len(pool)==11550
    six=remaining(labels['known'],pool)
    assert sorted(six)==sorted(map(tuple,labels['candidates'])) and len(six)==3
    assert all(orthogonal(x,y) for x,y in combinations(six,2))
    outcome=Counter()
    for idx,r in enumerate(catalogue):
        known=r['rows']
        assert all(orthogonal(x,y) for x,y in combinations(known,2))
        words=remaining(known,pool)
        assert sorted(words)==sorted(map(tuple,r['completions'])) and rank(words)==r['rank']
        keys=[(i,j,e) for i,j in combinations(range(12),2) for e in range(3)]
        rhs=[48-12*sum((v[i]-v[j])%3==e for v in known) for i,j,e in keys]
        A=[[int((w[i]-w[j])%3==e) for w in words] for i,j,e in keys]
        bad,_,_=exact_linear(A,rhs)
        bases=list(split_into_basis(words,7))
        for basis in bases:
            assert all(sum(12*a for w,a in zip(words,row) if w in basis)==z for row,z in zip(A,rhs))
        assert not (bad and bases)
        status='inconsistent' if bad else 'basis' if bases else 'undecided'
        print(idx,r['ordered'],len(words),r['rank'],len(bases),status)
        outcome[status]+=1
    assert outcome=={'inconsistent':10,'basis':8,'undecided':1}
    print('Three new prototypes on McKay profiles;',outcome)
if __name__=='__main__':
    run()

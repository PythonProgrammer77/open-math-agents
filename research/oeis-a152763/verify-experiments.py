from fractions import Fraction
from collections import defaultdict
from pathlib import Path
import json,sys,math
d=Path(__file__).resolve().parent
rows=defaultdict(list)
for line in (d/'factors-2500-300000.txt').read_text().splitlines():
 k,p=map(int,line.split());rows[k].append(p)
def carries(n,p):
 r=0
 while n>=p:n//=p;r+=n%2
 return r
pos=[]
for k in range(3,2501):
 M=(1<<(k+1))-3;B=M;P=list(rows[k]);h=k.bit_length()-1
 for p in P:
  assert B%p==0
  while B%p==0:B//=p
 if 1<B<300001**2:P.append(B)
 for p in P:
  r=carries(M-1,p)
  if p**(69*h*(r+1))<=M**100:pos.append((k,p,r))
print('Integer-replay candidates, small primes and provably prime small remainder:',pos)
data=[json.loads(l) for l in (d/'expanded-factors.jsonl').read_text().splitlines()]
for row in data:
 k=row['k'];M=(1<<(k+1))-3
 f={int(p):e for p,e in row['factors'].items()}
 assert M==math.prod(p**e for p,e in f.items())*math.prod(row['unknown'])
 a=Fraction(1)
 for p,e in f.items():
  r=carries(M-1,p);a*=Fraction(r+e+1,r+1)
 assert str(a)==row['lower']
 for n,t in zip(row['unknown'],row['caps']):assert 300001**t<=n<300001**(t+1)
 assert a*2**sum(row['caps'])==Fraction(row['upper'])
 assert row['settled']==(Fraction(row['upper'])<k)
print('All',len(data),'products, digit sums, cofactor multiplicity bounds and strict decisions replayed')
print('Moderate and larger prime powers in the certified blocks:',sum(1 for row in data for p in row['factors'] if int(p)>300000))

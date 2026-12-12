import json
from fractions import Fraction
from math import gcd
P=(7,11,13)
results={}
from math import comb
for p in P:
 R=4 if p==7 else 3
 from gmpy2 import mpz
 mod=p**(4*R+4); N=6*p**R
 B=[0,1];A,F=mpz(1),mpz(3)
 for n in range(1,N):
  F2=((11*n*(n+1)+3)*F+n*n*A)//((n+1)**2)
  B.append(int((2*F2-F)//5%mod) if n%2==0 else 0);A,F=F,F2
 def v(x):
  if x%mod==0:return 4*R+4
  t=0
  while x%p==0:t+=1;x//=p
  return t
 for j in [2,4,6]:
  hist=[]
  old=0
  for r in range(1,R+1):
   q=p**r;n=q*j;core=n//2;delta=0
   for i in range(1,n,2):
    if i%q==0:continue
    u=n-i;s=i-core;e=v(i);scale=p**e;di=i//scale;ds=s//scale;du=u//scale
    z=B[i]*B[u]*(q//scale)**2
    delta+=z*(pow(di*du,-1,mod)+pow(ds*ds,-1,mod))
   vv=v((delta-old)%mod);hist.append(vv);assert vv>=3*r+1,(p,j,r,vv)
   old=delta
  results[str((p,j))]=hist
print(json.dumps(results))

from math import gcd
import json,sys
p=int(sys.argv[1]);rmax=int(sys.argv[2]);jmax=int(sys.argv[3]);N=(p**rmax)*jmax
try:
 from gmpy2 import mpz
except ImportError:mpz=int
mod=p**(3*rmax+2)
F0=mpz(1);F1=mpz(3)
B=[0,int((2*F1-F0)//5%mod)]
for n in range(1,N):
 F2=((11*n*(n+1)+3)*F1+n*n*F0)//((n+1)**2)
 B.append(int((2*F2-F1)//5%mod) if n%2==0 else 0)
 F0,F1=F1,F2
def shell(p,r,j,l):
 scale=p**(r-l);K=p**l*j;mod1=p**(l+1);unit=0
 d=scale**3
 for t in range(1,K,2):
  if t%p==0:continue
  u=K-t
  z=B[scale*t]*B[scale*u]
  if scale>1:z-=B[scale//p*t]*B[scale//p*u]
  assert z%d==0
  unit=(unit+(z//d)*pow(t*u,-1,mod1))%mod1
 return unit
out={}
for r in range(1,rmax+1):
 for j in range(2,jmax+1,2):
  S=[shell(p,r,j,l) for l in range(1,r+1)]
  out[f'{r},{j}']={'residues':S,'termwise':[z%(p**l)==0 for l,z in enumerate(S,1)],'total_numerator':sum(p**(r-l)*z for l,z in enumerate(S,1))%(p**(r+1))}
print(json.dumps(out,indent=1))

import sys, json
from pathlib import Path
P=(7,11,13)
allout={}
for p in P:
 R=5 if p==7 else 4; maxj=6 if p==7 else 4
 mod=p**(3*R+4);N=p**R*maxj
 try:from gmpy2 import mpz
 except ImportError:mpz=int
 A,C=mpz(1),mpz(3);B=[0,1]
 for n in range(1,N):
  T=((11*n*(n+1)+3)*C+n*n*A)//((n+1)**2)
  B.append(int((2*T-C)//5%mod) if n%2==0 else 0);A,C=C,T
 def T(s,l,j):
  a=p**s;q=p**l*j;M=p**(l+3);D=a**3;S=0
  for t in range(1,q,2):
   if t%p:
    u=q-t;z=B[a*t]*B[a*u]
    if s:z-=B[a//p*t]*B[a//p*u]
    assert z%D==0
    S+=(z//D)*pow(t*u,-1,M)
  return S%M
 def val(n):
  if not n:return 99
  v=0
  while n%p==0:v+=1;n//=p
  return v
 out=[]
 for j in range(2,maxj+1,2):
  ts={(s,l):T(s,l,j) for l in range(1,R+1) for s in range(R-l+1)}
  for l in range(1,R):
   raw=ts[0,l+1]-p*(ts[0,l]-ts[1,l])
   std=[val(ts[s+1,l]-ts[s,l]) for s in range(1,R-l)]
   out.append({'j':j,'l':l,'one_step':val(raw),'need':l+1,'stable':std})
 allout[str(p)]=out
 print(p,[(v['j'],v['l'],v['one_step'],v['stable']) for v in out],flush=True)
Path('lift-test.json').write_text(json.dumps(allout,indent=1))

from pathlib import Path
import json
try:from gmpy2 import mpz
except ImportError:mpz=int
def val(t,p,E):
 if t==0:return E
 v=0
 while t%p==0:t//=p;v+=1
 return v
all_results={}
for p,R in [(7,6),(11,4),(13,4),(17,3),(19,3),(23,3),(29,3)]:
 E=5*R+3;M=p**E
 F=[1,3];x,y=mpz(1),mpz(3)
 for i in range(1,p**R):
  z=((11*i*(i+1)+3)*y+i*i*x)//((i+1)**2)
  F.append(int(z%M));x,y=y,z
 last=0;ans=[]
 for r in range(1,R+1):
  q=p**r;W=0;Wunits=0
  for i in range(1,q):
   e=val(i,p,E);v=i//p**e
   term=(1 if i%2 else -1)*(2*F[i]-F[i-1])*(F[i]+2*F[i-1])*pow(v,-2,M)
   if not e:Wunits+=term
   W+=p**(2*(r-e))*term
  cur=(W-F[q]-2*F[q-1]+5)%M
  ans.append({'r':r,'defect_v':val(cur,p,E),'defect_increment_v':val((cur-last)%M,p,E),'unit_moment_v':val(Wunits%M,p,E)})
  last=cur
 all_results[str(p)]=ans;print(p,ans,flush=True)
Path('adjoint-lifts.json').write_text(json.dumps(all_results,indent=1))

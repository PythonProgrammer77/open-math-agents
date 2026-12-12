from gmpy2 import mpz
import json
out={}
for p,R in [(7,5),(11,3),(13,3)]:
 M=p**(4*R+3);x,y=mpz(1),mpz(3);F=[1,3]
 for n in range(1,6*p**R):
  t=((11*n*(n+1)+3)*y+n*n*x)//((n+1)**2);F.append(int(t%M));x,y=y,t
 A=[0]+[(F[i]+2*F[i-1])*pow(5,-1,M)%M for i in range(1,len(F))]
 B=[0]+[(2*F[i]-F[i-1])*pow(5,-1,M)%M for i in range(1,len(F))]
 def val(t):
  if t%M==0:return 4*R+3
  s=0
  while t%p==0:t//=p;s+=1
  return s
 for m in [1,2,3]:
  prev=0;rows=[]
  for r in range(1,R+1):
   q=p**r;h=q*m; total=0;unit=0;unit2=0;bad=[];minimum=r
   for s in range(1,q):
    if (h+s)%2==0:continue
    e=val(s)
    err=B[h+s]*B[h-s]-((-1)**(s-1)*F[m]*F[m-1])*B[s]*A[s]
    if val(err)<r-e:
     if len(bad)<2:bad.append([s,val(err)])
    if e==0:
     minimum=min(minimum,val(err));unit+=err*pow(s,-2,M)
     err2=B[h+s]*B[h-s]-((-1)**(s-1)*F[h]*F[h-1])*B[s]*A[s]
     unit2+=err2*pow(s,-2,M)
    total+=pow(s//p**e,-2,M)*p**(2*(r-e))*err
   rows.append(dict(r=r,first_exceptions=bad,unit_bound=minimum,unit_sum=val(unit),unit_with_live_boundary=val(unit2),increment=val((total-prev)%M)))
   prev=total
  out[str((p,m))]=rows
print(json.dumps(out))

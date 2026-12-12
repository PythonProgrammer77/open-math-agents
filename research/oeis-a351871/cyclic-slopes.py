"""Enumerate *all* primitive positive cyclic slopes of fixed period.

Pivot on a largest remaining slope. The pivot's gcd multiplier is bounded by
the row sum, independently of all slope sizes. Exact integer Schur complements
eliminate it. The final row forces its multiplier. Compare the pivot order on
back-substitution, and quotient by cyclic rotation.
"""
from functools import reduce
from math import gcd
from collections import Counter
from pathlib import Path
import json,sys,time
from symbolic import extend,stable,clause,representative
def rotations(v):return [v[i:]+v[:i] for i in range(len(v))]
def classify(h,stats):
 n=len(h);g=[(h[i]+h[(i+1)%n])//h[(i+2)%n] for i in range(n)]
 G=1;C=0
 for i,t in enumerate(g):C=G*t*t*h[(i+1)%n]-C;G*=t
 den=G-(-1)**n
 if not den or C%den:return
 d0=C//den
 stats['integral determinant']+=1
 p,q=h[0],h[1%n]
 b=((-d0*pow(q,-1,p))%p) if p>1 else 0
 c=(d0+q*b)//p
 B,C=b,c;domain={}
 for i,t in enumerate(g):
  x=h[i];y=h[(i+1)%n];d=x*c-y*b
  if not d or (b+c)%t:return
  domain=extend(domain,d,x,y,b,c,t)
  if domain is None:return
  b,c=c,t+(b+c)//t
 if (b-B)%p:return
 k=(b-B)//p
 if k<=0 or c-C!=q*k:return
 stats['consistent positive shifts']+=1
 opts=stable(domain,k)
 if opts is None:return
 for par in (0,1):
  mixed=(p*par+B)%2==0 or (q*par+C)%2==0
  subtype=clause(opts,2,2,par)
  if mixed and subtype is not None:
   v=representative(subtype)
   while p*v+B<=0 or q*v+C<=0:v+=2*k
   print('MIXED ESCAPE',h,g,p*v+B,q*v+C,k,flush=True)
   raise SystemExit(0)
 stats['stable parity check']+=1

def enumerate_period(n):
 seen=set();stats=Counter();big=(0,None);begin=time.time()
 matrix=[[int(j==(i-1)%n)+int(j==(i-2)%n) for j in range(n)] for i in range(n)]
 def visit(ids,A,K,steps):
  nonlocal big
  m=len(ids);stats['states']+=1
  if m==1:
   if A[0][0]%K:return
   values={ids[0]:1}
   for v,R,S,indices in reversed(steps):
    num=sum(a*values[k] for a,k in zip(R,indices));h=gcd(num,S)
    if num//h < max(values.values())*(S//h):return
    # Choose the least index for ties at intermediate pivots.
    if any(val*S==num and k<v for k,val in values.items()):return
    if S!=h:values={k:val*(S//h) for k,val in values.items()}
    values[v]=num//h
   h=tuple(values[k] for k in range(n));h=min(rotations(h))
   if h in seen:return
   seen.add(h);stats['words']+=1
   assert reduce(gcd,h)==1
   assert all((h[i]+h[(i+1)%n])%h[(i+2)%n]==0 for i in range(n))
   if max(h)>big[0]:big=max(h),h
   classify(h,stats)
   return
  for v in (range(m) if steps else [0]):
   low=A[v][v]//K+1;up=sum(A[v])//K
   J=[i for i in range(m) if i!=v];Js=[ids[j] for j in J];R=[A[v][j] for j in J]
   for g in range(low,up+1):
    H=g*K-A[v][v];Ne=K*H
    B=[[H*A[i][j]+A[i][v]*A[v][j] for j in J] for i in J]
    z=reduce(gcd,(k for row in B for k in row),Ne)
    if z>1:Ne//=z;B=[[k//z for k in row] for row in B]
    visit(Js,B,Ne,steps+[(ids[v],R,H,Js)])
 visit(list(range(n)),matrix,1,[])
 return dict(period=n,counts=dict(stats),maximum_slope=big[0],maximizer=big[1],seconds=round(time.time()-begin,3))
if __name__=='__main__':
 for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
  print(json.dumps(enumerate_period(n)),flush=True)

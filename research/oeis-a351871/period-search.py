"""Exact finite elimination for possible odd cycles, with pruning by linear constraints."""
from fractions import Fraction as F
from math import gcd,floor
from collections import Counter
from pathlib import Path
import sys,time
import z3
n=int(sys.argv[1]);threshold=int(sys.argv[2]);ceilcap=int(sys.argv[3]);seconds=float(sys.argv[4])
s=z3.Solver();xs=[z3.Int('a'+str(i)) for i in range(n)];stats=Counter();start=time.time()
for x in xs:s.add(x>=15,x%2==1,x<=xs[0])
s.add(xs[0]>=threshold)
zeros=[F(0)]*(n+1)
rows=[]
for i in range(n):
 r=zeros[:];r[i]=1;rows.append(r)
def val(x): return x.numerator//x.denominator
def apply(full,sel,pivot,i,others,ids):
 # pivot = row for x_i, in terms of remaining x_j, plus a constant.
 den=1-pivot[i]
 if den<=0:return None
 t=[c/den if j!=i else F(0) for j,c in enumerate(pivot)]
 new=[]
 for v in range(n):
  old=full[v];c=old[i]
  if not c:new.append(old);continue
  rr=[old[j]+c*t[j] if j!=i else F(0) for j in range(n+1)]
  new.append(rr)
 return new
def cnst(x):return z3.RealVal(str(x))
def feasible():
 result=s.check()
 if result==z3.unknown:raise RuntimeError(s.reason_unknown())
 return result==z3.sat
def check_model():
 m=s.model();a=[m.eval(x).as_long() for x in xs]
 return a,all(a[i]==(g:=gcd(a[i-1],a[i-2]))+(a[i-1]+a[i-2])//g for i in range(n))
def go(ids,full):
 if time.time()-start>seconds:raise TimeoutError
 stats['nodes']+=1
 if not ids:
  stats['exact leaves']+=1
  if feasible():
   a,ok=check_model()
   if ok:print('ODD PERIODIC WITNESS',a,flush=True);raise SystemExit
  return
 for i in [0] if len(ids)==n else ids:
  J=[j for j in ids if j!=i];u=(i-1)%n;v=(i-2)%n
  s.push();s.add(*[xs[i]>=xs[j]+int(j<i) for j in J])
  if not feasible():s.pop();continue
  M=15
  a0=full[0];U=sum(a0[j] for j in ids);V=a0[-1]
  if U: M=max(M,int((threshold-V+U-1)//U) if U.denominator==1 and V.denominator==1 else int((threshold-V)/U))
  C=sum(full[u][j]+full[v][j] for j in ids)+(full[u][-1]+full[v][-1])/max(M,1)
  lim=int(2*C)
  if lim>8:
   # The earlier rank inequalities can give much better bounds than the
   # nonnegative coefficient sum alone. Each test is a linear integer query.
   for a in (2,3,4,6,10,20,40,80,160,320):
    if 2*a>=lim:break
    s.push();s.add(xs[u]+xs[v]>a*xs[i]);possible=feasible();s.pop()
    if not possible:
     lim=2*a;break
  if lim>ceilcap:stats['range cutoff']+=1;s.pop();continue
  opts=[]
  # Enumerate the same two exhaustive cases at every pivot.
  for g in range(1,lim+1,2):
   R=[(full[u][j]+full[v][j])/F(g) for j in range(n+1)];R[-1]+=g
   opts.append((R,[g*xs[i]==xs[u]+xs[v]+g*g,xs[u]%g==0,xs[v]%g==0]))
  if lim>=2:
   for h in range(2,lim+1,2):
    for r in range(1,h,2):
     t=h-r
     if gcd(t,r)>1:continue
     # Both constraints enforce the common scale x_i-h.
     R=[c/F(r) for c in full[u]];R[-1]+=h
     opts.append((R,[xs[i]-h>lim,xs[u]==r*(xs[i]-h),xs[v]==t*(xs[i]-h)]))
  for R,cs in opts:
   new=apply(full,None,R,i,J,ids)
   if new is None:continue
   s.push();s.add(*cs)
   if feasible():go(J,new)
   s.pop()
  s.pop()
try:
 go(list(range(n)),rows);done=True
except TimeoutError:done=False
print('period',n,'maximum lower bound',threshold,'complete',done and not stats['range cutoff'],'cutoff',ceilcap,'seconds',round(time.time()-start,2),dict(stats),flush=True)

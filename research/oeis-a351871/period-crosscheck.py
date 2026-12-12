"""A second exact linear-arithmetic enumeration of odd cycles."""
import sys,time
from pathlib import Path
from math import gcd
from collections import Counter
import z3
n,cap,seconds=map(int,sys.argv[1:4]);start=time.time();s=z3.Solver();x=[z3.Int(f'x{i}') for i in range(n)];counts=Counter()
for a in x:s.add(a>=15,a%2==1,a<=x[0])
def test(*args):
 r=s.check(*args)
 if r==z3.unknown:raise RuntimeError(s.reason_unknown())
 return r==z3.sat
def bounded(i,c):return not test(x[i-1]+x[i-2]>c*x[i])
def work(ids):
 if time.time()-start>seconds:raise TimeoutError
 counts['nodes']+=1
 if not ids:
  m=s.model();a=[m.eval(t).as_long() for t in x]
  if all(a[i]==(g:=gcd(a[i-1],a[i-2]))+(a[i-1]+a[i-2])//g for i in range(n)):
   print('ODD PERIODIC WITNESS',a,flush=True);raise SystemExit
  # The positive affine equation for every processed variable has positive
  # slack. Any strictly positive solution ensures that system has full rank.
  if test(z3.Or(*[x[i]!=a[i] for i in range(n)])):raise RuntimeError('nonunique final linear cell')
  return
 def pivot(i,c):
  u,v=x[i-1],x[i-2];t=x[i];remain=[j for j in ids if j!=i]
  for g in range(1,2*c+1,2):
   s.push();s.add(g*t==u+v+g*g,u%g==0,v%g==0)
   if test():work(remain)
   s.pop()
  for h in range(2,2*c+1,2):
   for r in range(1,h,2):
    q=h-r
    if gcd(q,r)>1:continue
    s.push();s.add(t-h>2*c,u==r*(t-h),v==q*(t-h))
    if test():work(remain)
    s.pop()
 for c in (2,3):
  for i in ids:
   if bounded(i,c):pivot(i,c);return
 for top in ids:
  s.push();s.add(*[x[top]>=x[j]+int(j<top) for j in ids if j!=top])
  if test():
   choice=None
   for c in (2,3,4,6,10,16,25,40,64,100,160,250):
    if c>cap:break
    for i in [top]+[j for j in ids if j!=top]:
     if bounded(i,c):choice=(i,c);break
    if choice:break
   if choice:pivot(*choice)
   else:counts['range cutoff']+=1
  s.pop()
try:work(list(range(n)));done=True
except TimeoutError:done=False
print('period',n,'complete',done and not counts['range cutoff'],'seconds',round(time.time()-start,2),dict(counts),flush=True)

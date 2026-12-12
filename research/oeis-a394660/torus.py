"""Uniform upper bounds for coverage on a square exponent torus."""
from fractions import Fraction
from math import gcd,isqrt,lcm
import subprocess
from pathlib import Path
d=Path(__file__).resolve().parent
def factors(n):
 proc=subprocess.run(['factor',str(n)],capture_output=True,text=True,timeout=3)
 if proc.returncode:raise ValueError('incomplete factorization')
 ps=[int(x) for x in proc.stdout.split(':',1)[1].split()]
 from math import prod
 assert prod(ps)==n
 return sorted(set(ps))
def order(x,p,T):
 t=T
 for f in factors(T):
  while t%f==0 and pow(x,t//f,p)==1:t//=f
 return t
def coords(p,T):
 t=lcm(order(2,p,T),order(3,p,T))
 fs=factors(t)
 for z in range(1,p):
  g=pow(z,(p-1)//t,p)
  if any(pow(g,t//q,p)==1 for q in fs):continue
  v=1;ans={}
  for e in range(t):
   if v in (2,3):ans[v]=e
   if len(ans)==2:return (t,ans[2],ans[3])
   v=v*g%p
 raise ValueError(p)
def bound(T):
 ps=factors(gcd(2**T-1,3**T-1)); desc=[coords(p,T) for p in ps]
 gross=sum(Fraction(1,q) for q,x,y in desc)
 edges=[]
 for i,(a,u,v) in enumerate(desc):
  for j,(b,x,y) in enumerate(desc[:i]):
   if gcd(gcd(a,b),u*y-v*x)==1:edges.append((Fraction(1,a*b),i,j))
 # If the two characters are jointly onto, their two level sets intersect at
 # exactly density 1/(ab). Sorting maximizes the guaranteed tree correction.
 comp=list(range(len(ps)));loss=0
 def rep(i):
  while comp[i]!=i:i=comp[i]
  return i
 for w,i,j in sorted(edges,reverse=True):
  l,r=rep(i),rep(j)
  if l!=r:comp[l]=r;loss+=w
 print(T,'primes',len(ps),'gross',gross,'overlap_at_least',loss,'fraction_uncovered_at_least',1-gross+loss,flush=True)
for T in (60,120,180,240,360,420,504,720,840,1260,1680,2520,5040,10080,27720,55440,83160):
 try:bound(T)
 except (ValueError,subprocess.TimeoutExpired) as e:print(T,str(e),flush=True)

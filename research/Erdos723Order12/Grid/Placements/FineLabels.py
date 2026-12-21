"""Derive the binary, lifted quaternary and ternary labels from the seven-net."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from NetOverlay import BASES, ROWS, masks, binkernel
from NetChartChange import ALT

def rref(mat,p):
 a=[[v%p for v in row] for row in mat];pivs=[];i=0
 for j in range(len(a[0])):
  h=next((h for h in range(i,len(a)) if a[h][j]),None)
  if h is None:continue
  a[h],a[i]=a[i],a[h];u=pow(a[i][j],-1,p);a[i]=[x*u%p for x in a[i]]
  for h in range(len(a)):
   if h!=i and a[h][j]:
    v=a[h][j];a[h]=[(x-v*y)%p for x,y in zip(a[h],a[i])]
  pivs.append(j);i+=1
  if i==len(a):break
 ker=[]
 for j in range(len(a[0])):
  if j in pivs:continue
  u=[0]*len(a[0]);u[j]=1
  for k,h in enumerate(pivs):u[h]=-a[k][j]%p
  ker.append(u)
 return ker
def op(mat,v):
 return [sum(a*b for a,b in zip(x,v)) for x in mat]
def solve2(cols):
 echelon={}
 def reduce(x):
  a=0
  for j in sorted(echelon,reverse=True):
   if x>>j&1:
    m,t=echelon[j];x^=m;a^=t
  return x,a
 for i,v in enumerate(cols):
  r,t=reduce(v)
  if r:echelon[r.bit_length()-1]=(r,(1<<i)^t)
 return reduce
def build(base_rows,indices):
 q=12;axes=len(indices);n=10*axes
 def record(row):
  return [int(row[j]==k)-int(row[j]==10) for j in indices for k in range(10)]
 anc=record(base_rows[0]);mat=[[x-y for x,y in zip(record(r),anc)] for r in base_rows[1:]]
 cols=[sum((v%2)<<i for i,v in enumerate(col)) for col in zip(*mat)]
 B=binkernel(cols);res=solve2(cols)
 def vec(z):return [z>>j&1 for j in range(n)]
 def correction(b):
  y=op(mat,vec(b));assert all(v%2==0 for v in y)
  return res(sum(((v//2)%2)<<i for i,v in enumerate(y)))
 tors=[correction(b)[0] for b in B]
 # The pivot-free binary directions lift to modulus four; the others supply
 # independent order-two characters to complement their doubles.
 rel=binkernel(tors);free={a.bit_length()-1 for a in rel}
 v2=[vec(z) for i,z in enumerate(B) if i not in free]
 v4=[]
 for a in rel:
  z=0
  for i,b in enumerate(B):
   if a>>i&1:z^=b
  r,w=correction(z);assert not r
  v4.append([u+2*v for u,v in zip(vec(z),vec(w))])
 v3=rref(mat,3)
 for p,group in [(2,v2),(4,v4),(3,v3)]:
  assert all(all(b%p==0 for b in op(mat,v)) for v in group)
 labels=[]
 for j in range(axes):
  col=[]
  for s in range(q):
   def at(x,p):
    a=x[10*j:10*(j+1)]
    return (a[s] if s<10 else -sum(a) if s==10 else 0)%p
   d=sum(at(x,2)<<k for k,x in enumerate(v2))
   f=sum(at(x,4)<<(2*k) for k,x in enumerate(v4))
   t=sum(at(x,3)*3**k for k,x in enumerate(v3))
   col.append((d,f,t))
  labels.append(col)
 return [len(v2),len(v4),len(v3)],labels
if __name__ == '__main__':
    dims, labels = build(ROWS, tuple(range(7)))
    out = [dims, *(a for direction in labels for a in direction), *ROWS]
    print('\n'.join(' '.join(map(str,row)) for row in out))

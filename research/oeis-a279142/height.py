"""Test time-integrated corner comparisons on an independently generated Rule 137 diagram."""
from pathlib import Path
from functools import cache
import mmap
p=Path(__file__).resolve().parent;N=1024
f=(p/f'diagram-{N}.bits').open('rb');raw=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
MASK=(1<<N)-1
@cache
def stream(x,y):
 x,y=abs(x),abs(y)
 return sum((((raw[(t*N+y)*(N//8)+x//8]>>(x%8))&1)^(t%2))<<t for t in range(N))
def E(i,j):return stream(i+j,i-j)
def F(i,j):return stream(i+j+1,i-j)
def H(i,j):
 z=F(i,j)<<1;k=1
 while k<N:z^=z<<k;k*=2
 return z&MASK
for r in (3,7,15,31,63,127,255):
 q=E(r,r-1); hh=[H(r-a,r-1-b) for a,b in [(0,0),(0,1),(1,0),(1,1)]]
 assert q==hh[0]^hh[1]^hh[2]^hh[3]
 t0=2*r
 print('wall',r,'normalized endpoint lit stages', (q>>t0).bit_count(),'corner history differences', [((z^hh[0])>>t0).bit_count() for z in hh],flush=True)
 for y in (-1,0):
  for name,z in [('f',F(r,r+y)),('h',H(r,r+y))]:
   match=next(((T,L) for T in range(60) for L in (1,2,3,4,6,8,12,24,48,72,144) if N>t0+T+2*L and (((z^(z>>L))>> (t0+T))&((1<<(N-L-t0-T))-1))==0),None)
   print('offset',y,name,'periodic after',match,end='; ')
  print()
series=[{} for _ in range(3)]
for r in (7,15,31,63,127,255):
 for i in range(-6,7):
  for j in range(-6,7):
   for field,m in zip((E,F,H),series):
    z=(field(r+i,r+j)>>(2*r))&((1<<300)-1);m.setdefault((i,j),[]).append(z)
for name,m in zip(('E','F','H'),series):
 kept=[k for k,z in m.items() if len(set(z))==1]
 print(name,'universal across 6 scales',len(kept),'of',len(m),'tip row',sorted(x for x,y in kept if y==-1))

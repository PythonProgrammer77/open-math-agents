"""Validate the partial-boundary trace independently of the SAT solver."""
import json,mmap
from pathlib import Path
d=Path(__file__).resolve().parent;z=json.loads((d/'tip-countermodel.json').read_text());K,H,r,start=z['K'],z['H'],z['r'],z['start'];N=1024
f=(d/f'diagram-{N}.bits').open('rb');source=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
box=[(x,y) for x in range(-K,K+1) for y in range(x,K+1)];idx={p:i for i,p in enumerate(box)}
arr={k:[int(a,16) for a in v] for k,v in z['fields'].items()}
def at(k,t,x,y):return arr[k][t]>>idx[tuple(sorted((x,y)))]&1
def obs(k,t,x,y):
 u=2*r+x+y+int(k=='f');v=abs(x-y);return source[(N*t+v)*(N//8)+u//8]>>(u%8)&1
n=0
for s in range(H+1):
 for x,y in box:
  e=at('e',s,x,y);f0=at('f',s,x,y)
  if s==0 or s<H and x==y:
   assert (e,f0)==(obs('e',start+s,x,y),obs('f',start+s,x,y))
  if s<H and y==0 and x<0:assert e==((start+s)%2 ^ (x%2==0))
  if y<K:
   c=[at('e',s,x+i,y+j) for i,j in ((0,0),(1,0),(0,1),(1,1))]
   assert not f0 or all(c)
   if s<H:assert at('f',s+1,x,y)==(not any(c));n+=1
  if x>-K and s<H:
   q=sum(at('f',s,x-i,y-j) for i,j in ((0,0),(1,0),(0,1),(1,1)))%2
   assert at('e',s+1,x,y)==((1-e)^q);n+=1
assert at('e',H,-1,0)!=obs('e',start+H,-1,0)
print('certified finite-boundary trace',H,'transitions,',n,'per-cell updates; exact initial patch, observed previous axis and alternating dyadic wall, final differing endpoint')

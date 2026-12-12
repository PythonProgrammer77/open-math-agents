"""Bounded propagation near a dyadic tip with the observed initial patch, axis reflection and the alternating wall until the tested failure."""
import sys,mmap,time
from pathlib import Path
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d.parent/'dec11-live/z3-site'))
import z3
K,H=map(int,sys.argv[1:3]);r=31;D=18;N=1024
phase = int(sys.argv[3]) if len(sys.argv)>3 else 0
extra=sys.argv[4] if len(sys.argv)>4 else ''
start=2*r+D+phase
f=(d/f'diagram-{N}.bits').open('rb');raw=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
def obs(kind,t,x,y):
 i=r+x;j=r+y;u=i+j+(kind=='f');v=abs(i-j);return bool((raw[(t*N+v)*(N//8)+u//8]>>(u%8))&1)
def pair(i,j):return (min(i,j),max(i,j))
X={};s=z3.Solver();s.set('timeout',14000)
def at(k,t,x,y):
 u,v=pair(x,y);key=(k,t,u,v)
 if key not in X:X[key]=z3.Bool(f'{k}_{t}_{u}_{v}')
 return X[key]
coords=[(x,y) for x in range(-K,K+1) for y in range(x,K+1)]
for t in range(H+1):
 for x,y in coords:
  e=at('e',t,x,y);o=at('f',t,x,y)
  if t==0:
   s.add(e==obs('e',start,x,y),o==obs('f',start,x,y))
  # Protected diagonal up to the putative first failure. Relative line i=0.
  if t<H and y==0 and x<0:s.add(e==bool((start+t)%2 ^ int(x%2==0)))
  if 'a' in extra and t<H and x==y:s.add(e==obs('e',start+t,x,y),o==obs('f',start+t,x,y))
  if 'p' in extra and t<H and abs(x-y)<=1:
   for k in ('e','f'):
    if not (x==-1 and y==0 and k=='e'):s.add(at(k,t,x,y)==obs(k,start+t,x,y))
  if x>=-K and y<K:
   vs=[at('e',t,x+i,y+j) for i,j in ((0,0),(0,1),(1,0),(1,1))]
   s.add(z3.Implies(o,z3.And(vs)))
   if t<H:s.add(at('f',t+1,x,y)==z3.Not(z3.Or(vs)))
  if x>-K and t<H:
   vs=[at('f',t,x-i,y-j) for i,j in ((0,0),(0,1),(1,0),(1,1))]
   p=z3.Xor(z3.Xor(vs[0],vs[1]),z3.Xor(vs[2],vs[3]))
   s.add(at('e',t+1,x,y)==z3.Xor(z3.Not(e),p))
s.add(at('e',H,-1,0)!=obs('e',start+H,-1,0))
a=time.monotonic();res=s.check();print(K,H,phase,extra,res,round(time.monotonic()-a,3),flush=True)
if res==z3.sat:
 m=s.model()
 for t in range(H+1):
  mismatch=[(k,x,y) for k in ('f','e') for x,y in coords if z3.is_true(m.eval(at(k,t,x,y),True))!=obs(k,start+t,x,y)]
  if t==H or (mismatch and t<4):print(t,'differences',len(mismatch),'near tip',sorted(mismatch,key=lambda st:abs(st[1])+abs(st[2]))[:6])
 if len(sys.argv)>5:
  import json
  out={k:[hex(sum(int(z3.is_true(m.eval(at(k,t,x,y),True)))<<j for j,(x,y) in enumerate(coords))) for t in range(H+1)] for k in ('e','f')}
  data=dict(K=K,H=H,phase=phase,extra=extra,start=start,r=r,fields=out)
  (d/sys.argv[5]).write_text(json.dumps(data))

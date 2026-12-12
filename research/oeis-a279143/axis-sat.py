from pathlib import Path
import sys,mmap,collections,time
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dec11-live/z3-site'))
import z3 as z
d=Path(__file__).resolve().parent
n=512;f=(d/'diagram-512.bits').open('rb');m=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
def c(t,x,y):
 i=(t*n+abs(y))*n+abs(x);return bool(m[i//8]>>(i%8)&1)
R=int(sys.argv[1]);extra=int(sys.argv[2]) if len(sys.argv)>2 else 2
A=R+extra;L=A+3
def make(parity):
 s=z.Solver();s.set(timeout=2500)
 b={(t,x,y):z.Bool(f'b{t}_{x}_{y+L}') for t in range(-A,A+1) for x in range(L+1) for y in range(-L,L+1)}
 def v(t,x,y):return b[t,abs(x),y]
 for t in range(-A,A+1):
  for x in range(L):
   for y in range(-L+1,L):
    e,w,n,k=[v(t,i,j) for i,j in [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]]
    if (x+y+parity)%2:
     s.add(z.Implies(v(t,x,y),z.And(e,w,n,k)))
     q=z.Not(z.Or(e,w,n,k))
    else:q=z.Xor(z.Xor(z.Not(v(t,x,y)),z.Xor(e,w)),z.Xor(n,k))
    if t<A:s.add(v(t+1,x,y)==q)
 for t in range(-R,R+1):
  x=t
  if (x+parity)%2:
   s.add(z.Not(z.Or(v(t,x,0),v(t,x+1,0),v(t,x,1),v(t,x,-1))))
  else:s.add(v(t,x,0))
 return s,v
depth=int(sys.argv[3]) if len(sys.argv)>3 else 0
stats=collections.Counter();gaps=[];seen=set()
t0=time.monotonic()
for par in (0,1):
 s,v=make(par)
 for y in range(72+par,120,2):
  for u in range(y+32,y+56):
   if (y%24,u%6) in seen:continue
   seen.add((y%24,u%6))
   known=[v(tt,x,j) if c(u-1+tt,x,y+j) else z.Not(v(tt,x,j)) for tt in range(-A,A+1) for x in range(depth+1) for j in range(-L,L+1)]
   a=str(s.check(*known));stats[a]+=1
   if a!='unsat':gaps.append((u%6,y%24))
 print('interior parity',par,'counts',dict(stats),'elapsed',round(time.monotonic()-t0,1),flush=True)
print('radius',R,'extra',extra,'strip',depth,'missing phases',gaps,flush=True)

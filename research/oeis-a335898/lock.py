from pathlib import Path
from pulses import R,high
import json,sys,time
D=Path(__file__).resolve().parent
def lock(h):
 v=1<<h;V=2*v;q=R(h)+1
 start=(V+1)*q;end=(V+2)*q-3*V
 if start>=end:return None,'empty'
 # n is the real top index on an exact integer grid for both quotient streams.
 lo,hi=start,end
 product=1<<(h*(h+1)//2-1)
 minwidth=None
 for j in range(1,h+1):
  B=V*product;A=(V+1)*product
  cur=lo
  best=None;last=None;cells=0
  while cur<hi and cells<84:
   x=cur//A;y=cur//B
   if not (R(j)+1<=x<=y<=R(j)+R(j-1)):
    return None,('out-of-model',j,x-R(j),y-R(j),R(j-1))
   upto=min(hi,(x+1)*A,(y+1)*B)
   if high(j,x-R(j)) and high(j,y-R(j)):
    if last is not None and last[1]==cur:last=(last[0],upto)
    else:last=(cur,upto)
    if best is None or last[1]-last[0]>best[1]-best[0]:best=last
   else:last=None
   cur=upto;cells+=1
   if best is not None and (best[1]-best[0])*2>=A:break
  if best is None:return None,('no common active cell',j,(hi-lo)/A,cells)
  lo,hi=best
  if (end-start)>=A:
   z=(hi-lo)/A;minwidth=z if minwidth is None else min(z,minwidth)
  if j<h:product//=1<<(j+1)
 n=lo
 assert all(high(h,(n+t)//V-R(h)) and high(h,(n+t)//(V+1)-R(h)) for t in range(min(8,hi-lo)))
 return {'h':h,'start':str(n),'width':str(hi-lo),'minimum_relative_width_after_first_unit':minwidth},None
if __name__=='__main__':
 K=int(sys.argv[1]);out=D/f'lock{K}.jsonl'
 with out.open('w') as f:
  for h in range(3,K+1):
   s,reason=lock(h)
   f.write(json.dumps({'h':h,'window':s,'failure':reason})+'\n');f.flush()
   if reason or h<12 or h%10==0:
    print(h,'missing '+str(reason) if s is None else ('width '+s['width']+' minimum ratio '+str(round(s['minimum_relative_width_after_first_unit'],4))),flush=True)

"""Compute the affine closure under the dominated Rule 137 update, with overlapping translated windows and reflection at the physical axis."""
from pathlib import Path
p=Path(__file__).resolve().parent
exec((p/'hull.py').read_text().split('def xor(xs):')[0])
def bits_of(v):
 while v:
  k=v&-v;v-=k;yield k.bit_length()-1
def prod(A,B):
 C=set()
 for a in A:
  for b in B:
   m=a|b
   if m in C:C.remove(m)
   else:C.add(m)
 return C
def face_support(phase,nslots):
 # Three overlapping windows on each side share actual physical sites.
 pad=8*nslots;mn=-RX-pad;wid=q+2*pad;num=wid*(HY+2)
 def u(x,y):return abs(y)*wid+x-mn
 rows={}
 for k in range(-nslots,nslots+1):
  ph=(phase-8*k)%6; rforms=orth(ex[ph]); offs=8*k
  for form in rforms:
   v=sum(1<<u((at0%q)-RX+offs,at0//q) for at0 in bits_of(form));par=bool((bases[ph]&form).bit_count()%2)
   while v and (j:=v.bit_length()-1) in rows:
    z,h=rows[j];v^=z;par^=h
   if v:rows[v.bit_length()-1]=(v,par)
   else:assert not par
 V=[];nf=0
 for j in range(num):
  if j not in rows:V.append({1<<nf});nf+=1
  else:
   v,b=rows[j];s={0} if b else set()
   for k in bits_of(v^(1<<j)):s^=V[k]
   V.append(s)
 coeff={}
 for y in range(HY+1):
  for x in range(-RX,RX+1):
   n,e,w,s=(V[u(i,j)] for i,j in [(x,y+1),(x+1,y),(x-1,y),(x,y-1)])
   if (x+1+y)%2==0:z={0}^V[u(x,y)]^n^e^w^s
   else:z=prod(prod({0}^n,{0}^s),prod({0}^e,{0}^w))
   for mon in z:coeff[mon]=coeff.get(mon,0)|(1<<(y*q+x+RX))
 return coeff
import time
for k in range(16):
 start=time.monotonic();old=[len(bb) for bb in ex];C=[face_support(ph,2) for ph in range(6)]
 for ph,c in enumerate(C):
  nx=(ph+1)%6
  add(c.pop(0,0)^bases[nx],ex[nx])
  for z in c.values():add(z,ex[nx])
 new=[len(bb) for bb in ex]
 def survives(p,v):return not any(a>>v&1 for a in ex[p].values())
 gate=[survives(ph,6*q+RX) for ph in (0,2,4)]
 print('round',k+1,'dimensions',new,'gate on odd times fixed',gate,'sec',round(time.monotonic()-start,2),flush=True)
 if new==old or not all(gate):break

"""Find residue classes with few smooth shifts escaping the small-prime sieve."""
import math,random,sys
from pathlib import Path
d=Path(__file__).resolve().parent
rng=random.Random(394660)
def shifts(upper):
 out=[];u=1
 while u<=upper:
  v=u
  while v<=upper:out.append(v);v*=3
  u*=2
 return sorted(out)
def plans(bits, wheel, want):
 lower=2**bits;upper=3*lower//2
 ss=shifts(upper);mask=(1<<len(ss))-1
 opts=[{r:sum(1<<i for i,s in enumerate(ss) if s%p==r) for r in range(1,p)} for p in wheel]
 keep={}
 for trial in range(320):
  pick=[rng.choice(list(row)) for row in opts]
  for step in range(8):
   order=list(range(len(wheel)));rng.shuffle(order);changed=False
   for i in order:
    avail=mask
    for j,rs in enumerate(pick):
     if i!=j:avail&=~opts[j][rs]
    best=max((avail&v).bit_count() for v in opts[i].values())
    ties=[r for r,v in opts[i].items() if (avail&v).bit_count()==best]
    orig=pick[i];pick[i]=rng.choice(ties) if orig not in ties else orig;changed|=pick[i]!=orig
   if not changed:break
  avail=mask
  for row,v in zip(opts,pick):avail&=~row[v]
  crt=0;m=1
  for p,r in zip(wheel,pick):crt+=m*((r-crt)*pow(m,-1,p)%p);m*=p
  keep[crt]=(avail.bit_count(),m)
 ranked=sorted(keep,key=lambda k:(keep[k][0],k))[:want]
 print('bits',bits,'shifts',len(ss),'modulus',math.prod(wheel),'eligible', [keep[k][0] for k in ranked[:6]],flush=True)
 return [(lower,upper,keep[r][1],r,keep[r][0]) for r in ranked]
out=[]
for bits,ell in [(34,19),(39,23),(44,23),(48,29),(53,29),(60,31)]:
 out+=plans(bits,[p for p in [2,3,5,7,11,13,17,19,23,29,31] if p<=ell],12)
(d/'classes.txt').write_text(''.join(' '.join(map(str,row))+'\n' for row in out))

from pathlib import Path
exec((Path(__file__).resolve().parent/'reset.py').read_text().split("for mode in ")[0])
for P in [16,32,64,128]:
 fail=0;examples=[];needs=collections.Counter();disag=collections.Counter()
 for u in range(1,P):
  for y in range(u):
   prev=False
   for k in range(-min(4,u-1),5):
    t=u+k-1
    def force(tt,xx):
     return tuple(cell(tt,a,b) for a,b in [(xx,y),(xx+1,y),(xx,y-1),(xx,y+1)])
    l=force(t,k);r=force(t+P,k+P)
    even=(k+y)%2==0
    def outputs(inputs):
     c,e,h,j=inputs
     return [(int((w^e^h^j) if c else not(w or e or h or j))) if (not even or not w or c) and (even or not c or w) else None for w in (0,1)]
    aa=outputs(l);bb=outputs(r)
    if not prev:prev=all(a==b for a in aa if a is not None for b in bb if b is not None)
    else:prev=all(a==b for a,b in zip(aa,bb) if a is not None and b is not None)
    if k==4 and not prev:
     fail+=1;disag[l!=r]+=1
     if len(examples)<6:examples.append((u,y,l,r))
   if prev:needs[u]+=1
 print('P',P,'unresolved',fail,'of',sum(range(P)), 'x=4 forcing differed?',dict(disag),'examples',examples)

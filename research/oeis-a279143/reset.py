from pathlib import Path
import mmap,sys,collections
n=int(sys.argv[1]);lim=int(sys.argv[2])
d=Path(__file__).resolve().parent
f=(d/f'diagram-{n}.bits').open('rb');m=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
def cell(t,x,y):
 z=(t*n+abs(y))*n+abs(x);return m[z//8]>>(z%8)&1
def res(t,u,y):
 x=t+1-u;c=cell(t,x,y)
 if (x+y)%2==0:return not c
 return c or cell(t,x+1,y) or cell(t,x,y-1) or cell(t,x,y+1)
for mode in ['axis','diagonal','both','after-diagonal']:
 miss=[];largest=0;frequency=collections.Counter();example={}
 for u in range(1,lim+1):
  for y in range(u):
   if mode=='axis':roots=[u-1]
   elif mode=='diagonal':roots=[u+y-1]
   elif mode=='both':roots=[u-1,u+y-1]
   else:roots=[u+y-1]
   found=None
   for k in range(25):
    if any(0<=t<n and res(t,u,y) for r in roots for t in ([r+k] if mode=='after-diagonal' else [r+k,r-k])):
     found=k;break
   if found is None:miss.append((u,y))
   else:
    largest=max(largest,found);frequency[found]+=1;example[found]=(u,y)
 print(mode,'miss',len(miss),miss[:18],'largest',largest,'hist',sorted(frequency.items()),'worst',example.get(largest))

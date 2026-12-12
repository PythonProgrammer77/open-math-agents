from pathlib import Path
import mmap,json,sys,collections
d=Path(__file__).resolve().parent
N=1024;f=(d/'diagram-1024.bits').open('rb');m=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
def cell(t,x,y):
 i=(t*N+abs(y))*N+abs(x);return (m[i//8]>>(i%8))&1
pairs=collections.defaultdict(int);test=collections.Counter();count=collections.Counter()
for p in (64,128,256,512):
 for u in range(43,min(p,N-12-p)):
  for y in range(9,u-32):
   for k in range(-5,6):
    t=u+k;v=cell(t,k,y);w=cell(t+p,p+k,y);idx=(k,t%6,y%24)
    single=1<<(2*v+w)
    if p==512 and not (pairs[idx]&single):test[k]+=1
    if p<512:pairs[idx]|=single
    count[k]+=1
print('holdout misses',dict(test),'visits by x',min(count.values()))
for k in range(-5,6):
 cc=collections.Counter(x for (kk,t,y),x in pairs.items() if kk==k)
 print(k,'pair masks',dict(cc),'uncertain shifted',sum(c for mask,c in cc.items() if (mask&5 and mask&10)))
(d/'wall-types.json').write_text(json.dumps([[list(k),v] for k,v in pairs.items()]))

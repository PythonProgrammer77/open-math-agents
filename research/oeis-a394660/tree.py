from pathlib import Path
from functools import lru_cache
from math import gcd
import json
d=Path(__file__).resolve().parent
data=json.loads((d/'transfer.json').read_text())
def make(rows,T):
 @lru_cache(None)
 def tree(g,r):
  avail=[(p,t,e,y) for p,t,e,y in rows if (r-e)%gcd(g,t)==0]
  for i,(p,t,e,y) in enumerate(rows):
   if g%t==0 and r%t==e:return 1,i
  branches=[]
  for f in (2,3,5,7,11,13,17):
   if T//g%f==0:
    # Count the newly discharged children; resolve ties by residual density.
    kids=[r+a*g for a in range(f)]
    done=sum(any((g*f)%t==0 and u%t==e for p,t,e,y in avail) for u in kids)
    weight=sum(gcd(g*f,t)/t for p,t,e,y in avail if (g*f)%t!=0)
    branches.append((-done/f,-weight,f))
  assert branches,(r,g)
  f=min(branches)[2];cand=[tree(g*f,r+a*g) for a in range(f)]
  return 1+sum(n for n,tr in cand),[f,[tr for n,tr in cand]]
 n,tr=tree(1,0);return n,tr
for group in ('a','b'):
 n,tr=make(data['c'+group],data['t'+group]);print(group,n)
 (d/('cover-tree-'+group+'.json')).write_text(json.dumps(tr))

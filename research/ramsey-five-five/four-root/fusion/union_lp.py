"""LP separation on all signed unions with optional sampling of one partially occupied cell."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import sys
import json
from audit_fusion import HERE,PARENT,PAIRS
from aggregate import spec
sys.path.insert(0,str(PARENT.parent/'numerics'))
import numpy as np
import highspy as hs
table={tuple(r[:3]):tuple(r[3:]) for line in (HERE/'union-extrema.tsv').read_text().splitlines() if (r:=list(map(int,line.split())))}

def unions(x,limits,partial):
 faces=set()
 for i in range(4):
  for col in range(2):
   cells=[m for m in range(15) if x[m] and ((m>>i)&1)==col]
   for n in range(1,len(cells)+1):
    faces.update(combinations(cells,n))
 for U in sorted(faces):
  common=15;occupied=0
  for p in U:common&=p;occupied|=p
  r=5-common.bit_count();s=5-(occupied!=15);N=sum(x[p] for p in U)
  es={(p,q):f'e_{p}_{q}' for p,q in combinations_with_replacement(U,2) if f'e_{p}_{q}' in limits}
  label='.'.join(map(str,U))
  lo,hi=table[(r,s,N)]
  if hi<comb(N,2) or lo:yield (f'union-{label}',{v:1 for v in es.values()},lo,hi)
  if partial:
   for p in U:
    sz=x[p]
    for k in range(1,sz):
     den=sz*(sz-1);lo,hi=table[(r,s,N-sz+k)];lo*=den;hi*=den
     mult={v:k*(k-1) if a==b==p else k*(sz-1) if p in (a,b) else den for (a,b),v in es.items()}
     if lo or hi<comb(N-sz+k,2)*den:yield(f'union-{label}-{p}-{k}',mult,lo,hi)

def solve(pop,d,t,c,partial,face,matrix):
 x,limits,rows=spec([d]*4,t,c,d)
 rows.extend(unions(x,limits,partial))
 if matrix is not None:
  domain={}
  from audit_fusion import orbit
  for line in (HERE/'matrix-profiles.tsv').read_text().splitlines():
   n,a,b,m,h,pp,py,px,xy=map(int,line.split());domain.setdefault((n,a,b,m),set()).add((h,pp,px,py,xy))
  linkrows=[tuple(map(int,line.split())) for line in (PARENT/'link-blocks.tsv').read_text().splitlines()[1:]]
  for z,(i,j) in enumerate(PAIRS):
   a,b=PAIRS[5-z];allow=domain.get((c[z],t[a],t[b],matrix[5-z]),set())
   all=[w[3:]for w in linkrows if w[:3]==(c[z],t[b],t[a])]
   for index,k in enumerate(all):
    if k not in allow:limits[f'link_{i}{j}_{index}']=0
 if face:
  assert pop==8059
  patterns=[tuple(map(int,line.split()))[:10] for line in (HERE/'face883.tsv').read_text().splitlines()]
  for i,l in ((2,3),(3,2)):
   cls=[1<<i,(1<<i)|1,(1<<i)|2,15^(1<<l)]
   keys=[]
   for j in range(len(patterns)):key=f'face{i}_{j}';limits[key]=1;keys.append(key)
   rows.append((f'face{i}-choose',{k:1 for k in keys},1,1))
   for w,(p,q) in enumerate(combinations_with_replacement(cls,2)):
    expr={k:-r[w] for k,r in zip(keys,patterns) if r[w]}
    name=f'e_{min(p,q)}_{max(p,q)}'
    if name in limits:expr[name]=1
    rows.append((f'face{i}-{w}',expr,0,0))
 names=list(limits);ix={k:i for i,k in enumerate(names)}
 N=len(names);upper=np.array([limits[k] for k in names],dtype=float)
 model=hs.Highs();model.setOptionValue('output_flag',False);model.setOptionValue('threads',1)
 model.addVars(N,np.zeros(N),upper)
 starts=[];col=[];co=[];lo=[];hi=[]
 for name,ds,l,u in rows:
  starts.append(len(col));lo.append(-hs.kHighsInf if l is None else float(l));hi.append(hs.kHighsInf if u is None else float(u))
  for k,a in ds.items():
   if a:col.append(ix[k]);co.append(float(a))
 model.addRows(len(rows),np.array(lo),np.array(hi),len(col),np.array(starts,dtype=np.int32),np.array(col,dtype=np.int32),np.array(co))
 model.run();state=model.getModelStatus()
 if state==hs.HighsModelStatus.kInfeasible:
  status,exists,ray=model.getDualRay();assert exists
  for den in [100,10000,1000000]:
   yy=[F(float(v)).limit_denominator(den) for v in ray];cost={};lower=F(0);w={}
   for y,(name,ds,l,u) in zip(yy,rows):
    if y==0:continue
    rhs=l if y>0 else u
    if rhs is None:break
    lower+=y*rhs;w[name]=str(y)
    for key,a in ds.items():cost[key]=cost.get(key,0)+y*a
   else:
    bound=sum(max(0,a)*limits[k]for k,a in cost.items())
    if lower>bound:
     out=dict(population=pop,degree=d,t=t,c=c,partial=partial,face=face,matrix=matrix,multipliers=w,lower=str(lower),upper=str(bound))
     Path(f'union-certs/{pop}-{int(partial)}-{int(face)}-{int(matrix is not None)}.json').write_text(json.dumps(out,indent=1)+'\n')
     return 'CERTIFIED',len(w),str(lower-bound)
  return 'UNVERIFIED-INFEASIBLE',len(rows)
 assert state==hs.HighsModelStatus.kOptimal,(pop,model.modelStatusToString(state))
 return 'LP-FEASIBLE',len(rows)
def main():
 mode=sys.argv[1];partial='partial' in mode;face='face' in mode;fix='fixed' in mode
 wanted=set(map(int,sys.argv[2:]))
 src=(PARENT/'regular.tsv').read_text().splitlines()
 cache={int(w[0]):list(map(int,w[4].split(',')))for l in (HERE.parent/'inner-audited.tsv').read_text().splitlines() if(w:=l.split())[2]=='WITNESS'}
 cache.update({int(w[0]):list(map(int,w[-6:]))for l in (HERE/'alternatives.tsv').read_text().splitlines() if(w:=l.split())[2]=='FUSED_SURVIVOR'})
 Path('union-certs').mkdir(exist_ok=True)
 for i,line in enumerate(src[1:],1):
  d,*rest=map(int,line.split());t,c=rest[:4],rest[4:]
  if wanted and i not in wanted or not wanted and min(c)!=6:continue
  if fix and i not in cache:continue
  res=solve(i,d,t,c,partial,face,cache[i] if fix else None)
  print(i,*res,flush=True)
if __name__=='__main__':main()

"""Compatibility of common-blue neighbor counts at blue pairs and triples in each marked Q_a."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations,permutations
from pathlib import Path
import os
HERE=Path(__file__).resolve().parent
PARENT=Path(os.environ.get("RAMSEY_FOUR_ROOT",HERE/"../../../../coord/ramsey-structure/four-root"))
CATALOGS=Path(os.environ.get("RAMSEY_CATALOG",HERE/"../../../ramsey-degree-ledger"))
PAIRS=tuple(combinations(range(4),2))
def graphs(n):
 for word in (CATALOGS/f"r35_{n}.g6").read_bytes().splitlines():
  assert word[0]-63==n
  adj=[0]*n
  for j in range(n):
   for i in range(j):
    k=j*(j-1)//2+i
    if (word[1+k//6]-63)>>(5-k%6)&1:
     adj[i]|=1<<j;adj[j]|=1<<i
  yield adj
GOAL=F(3,67)

def donors():
 data=defaultdict(set)
 for n in range(6,14):
  for gid,G in enumerate(graphs(n),1):
   h=sum(x.bit_count() for x in G)//2
   for a,b in permutations(range(n),2):
    if not G[a]>>b&1:continue
    # Q_a consists of root a and its triple class. It is exactly N_L(b).
    Q0=G[b];Q1=G[a];sizes=(Q0.bit_count(),Q1.bit_count())
    hits=[]
    for Q in (Q0,Q1):
     z=Q
     for v in range(n):
      if Q>>v&1:z|=G[v]
     hits.append(n-z.bit_count())
    data[n,*sizes].add((h,*hits))
 return data

def bound(T,C,source,central_h=None,cuts=True):
 groups=[]
 for i,n in enumerate(C):
  a,b=PAIRS[5-i];bucket={}
  for h,aa,bb in source[n,T[a],T[b]]:
   if n==6 and central_h is not None and h!=central_h:continue
   tau=tuple(dict([(a,aa),(b,bb)]).get(l,0) if T[l] in (2,3) else 0 for l in range(4))
   w=F(2*n-19,h)
   if not cuts:tau=(0,)*4
   if tau not in bucket or w>bucket[tau]:bucket[tau]=w
  if not bucket:return None
  groups.append([(u,w,a,b) for u,w in bucket.items()])
 groups.sort(key=len)
 left=[F(0)]*7
 for i in range(5,-1,-1):left[i]=left[i+1]+max(w for _,w,_,_ in groups[i])
 best=None;loads=[[] for i in range(4)]
 def dfs(k,acc):
  nonlocal best
  if best is not None and acc+left[k]<=best:return
  if k==6:best=acc;return
  for uu,w,a,b in groups[k]:
   valid=True
   for v in (a,b):
    if T[v] not in (2,3):continue
    paircap,globalcap=(8,13) if T[v]==2 else (3,4)
    if any(t+uu[v]>paircap for t in loads[v]) or sum(loads[v])+uu[v]>globalcap:valid=False;break
   if not valid:continue
   for v in (a,b):loads[v].append(uu[v])
   dfs(k+1,acc+w)
   for v in (a,b):loads[v].pop()
 dfs(0,F(0))
 return best

def main():
 source=donors();counts=defaultdict(int)
 for i,line in enumerate((PARENT/'regular.tsv').read_text().splitlines()[1:],1):
  d,*rest=map(int,line.split());T,C=rest[:4],rest[4:]
  if d!=22 or min(C)!=6:continue
  j=C.index(6);a,b=PAIRS[5-j]
  for h in sorted({l[0] for l in source[6,T[a],T[b]]}):
   old=bound(T,C,source,h,False);new=bound(T,C,source,h,True)
   print(i,h,old,new,('PRIOR' if old<GOAL else 'NEW' if new is None or new<GOAL else 'OPEN'),flush=True)
if __name__=='__main__':main()

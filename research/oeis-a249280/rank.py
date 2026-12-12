"""Compute a longest-path rank and an independently replayable certificate."""
import sys,collections
from pathlib import Path
r,target=map(int,sys.argv[1:3]);d=Path(__file__).resolve().parent
n=19**r;first=19**(r-1);incoming=[[] for _ in range(n)];out=bytearray(n);rank=bytearray(n)
def edge(code,q):
 ss=[0]*r
 for j in range(r-1,-1,-1):code,ss[j]=divmod(code,19)
 lo=[];hi=[];l=0
 for s in ss:l,x=divmod(s+l,10);lo.append(x)
 for s in reversed(ss):q,x=divmod(s+q,10);hi.append(x)
 hi=hi[::-1] if not q else [q]+hi[:0:-1]
 m=sum(1<<z for z in set(lo+hi))
 y=0
 for a,b in zip(lo,hi):y=y*19+a+b
 return None if m & target == target else y
for x in range(first,n):
 for q in (0,1):
  y=edge(x,q)
  if y is not None:incoming[y].append(x);out[x]+=1
todo=collections.deque(x for x in range(first,n) if not out[x]);done=0
while todo:
 y=todo.popleft();done+=1
 for x in incoming[y]:
  if rank[x]<rank[y]+1:rank[x]=rank[y]+1
  out[x]-=1
  if not out[x]:todo.append(x)
print('columns',r,'target mask',target,'states',n-first,'processed',done,'longest avoiding edges',max(rank))
assert done==n-first
(d/f'rank-{r}-{target}.bin').write_bytes(rank)
for x in range(first,n):
 for q in (0,1):
  y=edge(x,q);assert y is None or rank[y]<rank[x]
print('all ranks independently satisfy strict decrease')

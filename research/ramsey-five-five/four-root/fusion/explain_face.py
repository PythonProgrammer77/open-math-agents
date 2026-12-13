"""Describe an elementary propagation contradiction directly from a precolored full-face input."""
from itertools import combinations
from pathlib import Path
import sys
def members(m):return [i for i in range(m.bit_length()) if m>>i&1]
def main(path):
 lines=Path(path).read_text().splitlines();n,d=map(int,lines[0].split());words=lines[2:]
 edge=[{(i,j) for j in range(n) for i in range(j) if words[i][j]==str(cl)} for cl in (0,1)]
 rows=[[sum(1<<y for y in range(n) if (min(x,y),max(x,y)) in es) for x in range(n)] for es in edge]
 def bad(i,j,cl):
  R=rows[cl];near=R[i]&R[j];lim= d if cl else n-1-d
  for u in (i,j):
   if R[u].bit_count()>=lim:return 'degree',u,lim,members(R[u])
  if near.bit_count()>13:return 'edge-common',(i,j),members(near)
  alln=members(near)
  for z in alln:
   for a,b in ((i,j),(j,i)):
    prev=R[a]&R[z]
    if prev.bit_count()>=13:return 'edge-common',(a,z),members(prev|1<<b)
   deeper=near&R[z]
   if deeper.bit_count()>4:return 'triangle-common',(i,j,z),members(deeper)
   for w in members(deeper):
    if deeper&R[w]:return 'five',(i,j,z,w,members(deeper&R[w])[0])
    for a,b in ((i,j),(j,i)):
     prev=R[a]&R[z]&R[w]
     if prev.bit_count()>=4:return 'triangle-common',(a,z,w),members(prev|1<<b)
  return None
 for step in range(400):
  found=False
  for i,j in combinations(range(n),2):
   if (i,j) in edge[0] or (i,j) in edge[1]:continue
   deny=[bad(i,j,cl) for cl in (0,1)]
   if all(deny):print('contradiction',i,j,'blue',deny[0],'red',deny[1]);return
   if any(deny):
    cl=int(deny[0] is not None);print('force',i,j,cl,'because',deny[1-cl])
    edge[cl].add((i,j));rows[cl][i]|=1<<j;rows[cl][j]|=1<<i;found=True
    break
  if not found:print('unresolved');return
if __name__=='__main__':main(sys.argv[1])

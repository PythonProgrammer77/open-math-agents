from fractions import Fraction
from itertools import combinations
from pathlib import Path
from face_input import make

def decode(word):
 n=ord(word[0])-63;idx=0;G=[[0]*n for _ in range(n)]
 for b in range(n):
  for a in range(b):
   G[b][a]=G[a][b]=((ord(word[1+idx//6])-63)>>(5-idx%6))&1;idx+=1
 return G
def verify(w):
 f,h,nj,nk,nb,vol,HJ,HK,status,*masks=map(int,w.split())
 assert status==10
 F=decode(Path('r44_15.g6').read_text().splitlines()[f-1])
 G=[[0]*22 for _ in range(22)]
 def assign(a,b,v):G[a][b]=G[b][a]=int(v)
 for p in range(6):assign(0,1+p,1)
 side=[0,1,0,0,1,1]
 for x,y in combinations(range(6),2):assign(1+x,1+y,side[x]!=side[y] and not(h==8 and (x,y)==(2,4)))
 for x,y in combinations(range(15),2):assign(7+x,7+y,F[x][y])
 for x,bits in enumerate(masks):
  for y in range(15):assign(1+x,7+y,(bits>>y)&1)
 for s in combinations(range(22),4):assert any(not G[x][y] for x,y in combinations(s,2))
 for s in combinations(range(22),5):assert any(G[x][y] for x,y in combinations(s,2))
 assert nj==masks[0].bit_count() and nk==masks[1].bit_count() and nb==(masks[0]&masks[1]).bit_count()
 ranks=[]
 for j in (1,2):
  L=[x for x in range(22) if G[j][x]]
  ranks.append(sum(G[a][b] for a,b in combinations(L,2)))
 assert ranks[0]<=HJ and ranks[1]<=HK
 e=sum(map(sum,G))//2;s=sum(k.bit_count() for k in masks);assert s>=vol and 101<=e<=114
 return [f,h,*ranks,e,s],masks

def make_pair(one,two,h):
 m1=one[1];m2=two[1];base=make(one[0][0],m1[0],m1[1],two[0][0],m2[0],m2[1],h).splitlines()
 flags=list(map(int,base[1].split()));adj=[list(r) for r in base[2:]];groups={q:[i+4 for i,s in enumerate(flags) if s==q] for q in range(15)}
 V=[0,1,*groups[14],*groups[13]]
 for i,masks in ((2,m1),(3,m2)):
  ix={s:0 for s in groups}
  for x in range(15):
   pattern=(1<<i)|((masks[0]>>x)&1)|(((masks[1]>>x)&1)<<1)
   v=groups[pattern][ix[pattern]];ix[pattern]+=1
   for u,m in zip(V,masks):
    col=str((m>>x)&1);assert adj[u][v] in ('?',col)
    adj[u][v]=adj[v][u]=col
 # Exact incidences to D, inherited from regular degree 22 at every C vertex.
 for v in V:
  unknown=[z for z,c in enumerate(adj[v]) if c=='?'];k=22-adj[v].count('1')
  if not 0<=k<=len(unknown):return None
  if k in (0,len(unknown)):
   for u in unknown:adj[v][u]=adj[u][v]=str(int(k>0))
 return '\n'.join(base[:2]+[''.join(r)for r in adj])+'\n'
if __name__=='__main__':
 import sys
 rows=[verify(line) for line in Path(sys.argv[1]).read_text().splitlines() if line.split()[8]=='10']
 for r in rows:print(*r[0],*r[1])
 if len(sys.argv)>2:
  a,b=rows[int(sys.argv[2])],rows[int(sys.argv[3])];text=make_pair(a,b,a[0][1]);assert text
  Path(sys.argv[4]).write_text(text)

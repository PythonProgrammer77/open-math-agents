from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
import json
Z=(0,)*12
FIRST=(0,0,0,0,1,1,1,1,2,2,2,2)
def masks(w):return tuple(sum(1<<i for i,v in enumerate(w) if v==a) for a in range(3))
def orth(x,y):
 return ((x[0]&y[0])|(x[1]&y[1])|(x[2]&y[2])).bit_count()==4 and ((x[0]&y[1])|(x[1]&y[2])|(x[2]&y[0])).bit_count()==4
def words():
 for zeros in combinations(range(1,12),3):
  free=set(range(1,12))-set(zeros)
  for ones in combinations(free,4):
   v=tuple(0 if i==0 or i in zeros else 1 if i in ones else 2 for i in range(12))
   yield v
def key(B):return tuple(sorted(sum(row[i]*3**j for j,row in enumerate(B[1:])) for i in range(12)))
def orbit(B):
 out=set();k=len(B)
 for r in range(k):
  res=[tuple((x-y)%3 for x,y in zip(b,B[r])) for i,b in enumerate(B) if i!=r]
  for col in set(zip(*res)):
   rows=[tuple((x-a)%3 for x in b) for b,a in zip(res,col)]
   for det in (1,-1):
    dr=rows if det==1 else [tuple(-x%3 for x in b) for b in rows]
    for rr in permutations(dr):
     out.add(key([Z,*rr]))
 return out
def dimensions(vs):
 p=1000000009;omega=pow(2,(p-1)//3,p);assert omega!=1 and pow(omega,3,p)==1
 roots=[1,omega,omega*omega%p];basis={}
 for v in vs:
  t=[roots[x] for x in v]
  for i,row in sorted(basis.items()):
   if t[i]:
    z=t[i];t=[(a-z*b)%p for a,b in zip(t,row)]
  k=next((i for i,a in enumerate(t) if a),None)
  if k is not None:
   c=pow(t[k],-1,p);basis[k]=[a*c%p for a in t]
 return len(basis)
def classes():
 W=list(words());wm=list(map(masks,W));S=[i for i,m in enumerate(wm) if orth(m,masks(FIRST))]
 seen={};reps=[];tallies=Counter();tot=0
 def rec(B,available,ties):
  nonlocal tot
  if len(B)==5:
   tot+=1;k=key(B)
   if k not in seen:
    o=orbit(B);assert all(v not in seen for v in o);h=len(reps)
    seen.update({v:h for v in o})
    vv=[W[i] for i in available]
    reps.append(dict(rows=B,completions=vv,rank=dimensions(vv),ordered=len(o)))
   tallies[seen[k]]+=1
   return
  for i in available:
   v=W[i]
   if any(v[j]>v[j+1] for j in ties):continue
   new=[a for a in available if orth(wm[a],wm[i])]
   rec(B+[v],new,[j for j in ties if v[j]==v[j+1]])
 rec([Z,FIRST],S,[j for j in range(1,11) if FIRST[j]==FIRST[j+1]])
 assert tot==11298 and all(tallies[i]==r['ordered'] for i,r in enumerate(reps))
 print('classes',len(reps),'ordered',tot,'count,rank distribution',Counter((len(r['completions']),r['rank']) for r in reps),flush=True)
 saved=json.loads(Path(__file__).with_name('phase-catalogue.json').read_text())
 assert json.loads(json.dumps(reps)) == saved
if __name__=='__main__':classes()

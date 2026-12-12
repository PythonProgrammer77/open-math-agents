"""Try balanced two-edge exchanges in exact static assignments."""
from pathlib import Path
from math import isqrt
from collections import deque
import json
p=Path(__file__).resolve().parent

def search(model,budget=16000):
 n=model['n']; first=tuple([0]+[model['edges'].get(str(i),0) for i in range(1,n+1)]); V={int(x) for x in model['edges']}; U=set(model['omitted']);t=model['terminal'];pr={r for r in range(2,2*n) if all(r%i for i in range(2,isqrt(r)+1))};adj={x:{y for y in V if x!=y and x+y in pr} for x in V}; lower={x:max([0]+[u for u in U if u+x in pr]) for x in V};
 def blocks(s):
  left=set(V);out=[]
  for x in [n]+sorted(V):
   if x not in left:continue
   P=[]
   while x in left:left.remove(x);P.append(x);x=s[x]
   out.append(P)
  return out
 queue=deque([first]);known={first};best=blocks(first);exam=0
 while queue and exam<budget:
  s=queue.popleft();parts=blocks(s);exam+=1
  if len(parts)<len(best):best=parts
  if len(best)==1:break
  active=sorted(V-{t});
  for a in active:
   for b in sorted(adj[s[a]]- {t}):
    if b<=a or s[b] not in adj[a] or s[a]<=lower[b] or s[b]<=lower[a]:continue
    h=list(s);h[b],h[a]=s[a],s[b];key=tuple(h)
    if key in known:continue
    if any(h[x]<y and h[y]<x for x in (a,b) for y in adj[x]):continue
    known.add(key);queue.append(key)
 return {'n':n,'assignments_examined':exam,'exhausted_component':not queue,'best_component_count':len(best),'components':best}
results=[search(json.loads(f.read_text())) for f in sorted(p.glob('relaxed-*.json'))]; (p/'swaps.json').write_text(json.dumps(results,indent=1)); print([(r['n'],r['assignments_examined'],r['exhausted_component'],r['best_component_count']) for r in results]);

from math import isqrt
from pathlib import Path
import json

def test(n):
    prime = {k for k in range(2,2*n+1) if all(k%j for j in range(2,isqrt(k)+1))}
    adj={x:{y for y in range(1,n+1) if y!=x and x+y in prime} for x in range(1,n+1)}
    top=max(k for k in prime if k<2*n); survivors=[];tested=0
    for t in range(1,n):
        for u in range(1,n):
            if t==u or t+u in prime:continue
            absent={u}
            if 1<=top-u<=n:absent.add(top-u)
            if n in absent or t in absent:continue
            tested+=1
            known={n,t}|adj[t]
            # Every already forced vertex also forces its largest neighbor below n.
            changed=True
            while changed:
                old=len(known);known |= {max(adj[x]-{n}) for x in known if adj[x]-{n}};changed=len(known)>old
            if known&absent:continue
            opts={x:set() for x in known-{t}}
            for x in opts:
                low=max([1,t if x in adj[t] else 1]+[v+1 for v in absent if v in adj[x]])
                opts[x]={y for y in adj[x]-absent if low<=y<n}
            assigned={}
            def augment(x,seen):
                for y in opts[x]-seen:
                    seen.add(y)
                    if y not in assigned or augment(assigned[y],seen):assigned[y]=x;return True
                return False
            if all(augment(x,set()) for x in sorted(opts,key=lambda v:len(opts[v]))):survivors.append([t,u])
    return {'n':n,'tested':tested,'survivors':len(survivors),'first':survivors[:3]}
if __name__=='__main__':
    records=[test(n) for n in list(range(4,36))+[48,64,80]];Path(__file__).with_name('hall-test.json').write_text(json.dumps(records,indent=1)); print([(r['n'],r['first']) for r in records if r['first']][:5]);print(records[-1])

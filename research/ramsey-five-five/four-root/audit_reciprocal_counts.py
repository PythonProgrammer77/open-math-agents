"""Independent Burnside census for the square and four-label score thresholds in both regimes."""
from functools import lru_cache
from itertools import combinations, permutations, product
from collections import Counter,defaultdict
from pathlib import Path
import argparse
E=tuple(combinations(range(4),2));SCALE=5354228880
def rows(file,header=True):
    with file.open() as f:
        if header:next(f)
        for l in f:yield tuple(map(int,l.split()))
@lru_cache(maxsize=None)
def assignments(cycles,cap):
    choices=[tuple(range(l,h+1)) for n,l,h in cycles];out=Counter()
    for v in product(*choices):
        if sum(d*z[0] for z,d in zip(cycles,v))>cap:continue
        s=sum((d-21)**2*z[0] for z,d in zip(cycles,v))
        ex=sum(z[0] for z,d in zip(cycles,v) if d==24)
        out[s+(s%2==0),ex<=1]+=1
    return tuple(out.items())
def run(directory,loss):
    roles=defaultdict(list)
    for n,a,b,h in rows(directory/'link-roles.tsv'):
        roles[n,a,b].append((2*n-19)*(SCALE//h))
    shapes=set()
    for d,x,e,y,f,z,_ in rows(directory/'four-root-h24.tsv'):shapes.add(tuple(sorted(((d,x+1),(e,y+1),(f,z+1)))))
    maxima={q[:10]:q[10:12] for q in rows(loss)}
    actions=[]
    for p in permutations(range(4)):
        q=tuple(E.index(tuple(sorted((p[i],p[j])))) for i,j in E)
        rest=set(range(4));cs=[]
        while rest:
            start=next(iter(rest));cl=[];u=start
            while u in rest:rest.remove(u);cl.append(u);u=p[u]
            cs.append(cl)
        actions.append((p,q,cs))
    count=Counter();fail=[{},{}]
    for idx,rec in enumerate(rows(directory/'frames.tsv',False),1):
        t,c=rec[:4],rec[4:]
        raw=sum(max(roles[v,*sorted((t[i],t[j]))]) for v,(i,j) in zip(c,reversed(E)))
        u,low=maxima.get(rec,(raw,raw));assert raw==u and low<=raw
        ranges=[]
        for i in range(4):
            sig=tuple(sorted((c[E.index(tuple(sorted((i,j))))],t[j]) for j in range(4) if j!=i))
            ranges.append((max(18,sum(v-w for v,w in sig)),24 if sig in shapes else 23))
        cap=min(96,43+sum(c)-sum(t));burn=Counter();group=0
        for p,q,cs in actions:
            if tuple(t[i] for i in p)!=t or tuple(c[e] for e in q)!=c:continue
            group+=1
            cycles=tuple(sorted((len(cl),max(ranges[i][0] for i in cl),min(ranges[i][1] for i in cl)) for cl in cs))
            burn.update(dict(assignments(cycles,cap)))
        for s,y in burn:
            n,rem=divmod(burn[s,y],group);assert not rem
            if not n or raw*(5719+s)<6*s*SCALE:continue
            for check in range(1+int(y)):
                count[check,'total']+=n
                if low*(5719+s)>=6*s*SCALE:count[check,'labels']+=n
                else:fail[check][idx,s]=fail[check].get((idx,s),0)+n
    for j,file in enumerate(('reciprocal-pending.tsv','reciprocal-24-pending.tsv')):
        reference={(r[0],r[11]):r[12] for r in rows(directory/file)}
        assert reference==fail[j]
        print('apply independent degree-24 set:',bool(j),'input',count[j,'total'],'matched',count[j,'labels'],
              'excluded',sum(reference.values()),'frames',len({key[0] for key in reference}))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('score_loss',type=Path);a=ap.parse_args()
    run(Path(__file__).resolve().parent,a.score_loss)

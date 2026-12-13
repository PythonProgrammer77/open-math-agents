"""Degree projections where two 111-edge donors share a labeled critical thirteen."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse,sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from link_roles import graph6
from marked_frames import automorphisms


def points(m):return [i for i in range(m.bit_length()) if m>>i&1]

def isomorphisms(g,h,tip):
    n=len(g);image=[-1]*n;image[tip]=0
    def visit(used):
        if len(used)==n:yield tuple(image);return
        best=None
        for i in range(n):
            if image[i]>=0:continue
            candidates=[j for j,r in enumerate(h) if j not in used and r.bit_count()==g[i].bit_count() and all(z<0 or ((g[i]>>w)&1)==((h[j]>>z)&1) for w,z in enumerate(image))]
            if best is None or len(candidates)<len(best[1]):best=(i,candidates)
        i,options=best
        for j in options:image[i]=j;yield from visit(used|{j});image[i]=-1
    yield from visit({0})


def main(src,out):
    crit=[sum(1<<j for j in range(13) if (j-i)%13 in (1,5,8,12)) for i in range(13)];U=points(((1<<13)-1)^crit[0]^1);counts=Counter()
    color=lambda v,w: (crit[U[v]]>>U[w])&1
    sets=[s for s in range(256) if s.bit_count() in (4,5) and not any(all(not color(i,j) for i,j in combinations(q,2)) for q in combinations(points(s),3))]
    four=[s for s in sets if s.bit_count()==4];five=[s for s in sets if s.bit_count()==5];families=[(a,b) for a,b in combinations(five,2) if (a&b).bit_count()==4];assert len(families)==2
    for raw in src.read_text().splitlines():
        g=graph6(raw);a,b=[i for i,r in enumerate(g) if r.bit_count()==13]
        for x,y in ((a,b),(b,a)):
            N=points(g[x]);h=[sum(1<<k for k,v in enumerate(N) if (g[u]>>v)&1) for u in N];isos=list(isomorphisms(h,crit,N.index(y)));assert len(isos)==4
            for iso in isos:
                inverse={j:N[i] for i,j in enumerate(iso)};counts[tuple(g[inverse[u]].bit_count() for u in U)]+=1
    assert sum(counts.values())==456
    bound={q:(8*min((q&s).bit_count() for s in four)+sum(2*min((q&a).bit_count(),(q&b).bit_count()) for a,b in families),8*max((q&s).bit_count() for s in four)+sum(2*max((q&a).bit_count(),(q&b).bit_count()) for a,b in families)) for q in range(1,256)}
    targets=Counter()
    for a,ma in counts.items():
        for b,mb in counts.items():targets[tuple(u+v-14 for u,v in zip(a,b))]+=ma*mb
    cuts=sorted(bound,key=lambda q:(q.bit_count(),q));passing=Counter();first=Counter()
    for target,freq in targets.items():
        if sum(target)!=52:raise ValueError(target)
        for s in cuts:
            total=sum(target[i] for i in points(s));lo,hi=bound[s]
            if not lo<=total<=hi:first[s]+=freq;break
        else:passing[target]=freq
    print('labeled half roles 456; distinct vectors',len(counts),'ordered pairs',sum(targets.values()),'distinct target vectors',len(targets),'passing pair multiplicity',sum(passing.values()),'surviving targets',len(passing));print('excluded by subset order',dict(sorted(Counter({i:sum(n for s,n in first.items() if s.bit_count()==i) for i in range(1,9)}).items())))
    out.write_text(json.dumps({'half_roles':[[a,n] for a,n in sorted(counts.items())],'targets':[[a,n,int(a in passing)] for a,n in sorted(targets.items())]},separators=(',',':'))+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('donors',type=Path);p.add_argument('out',type=Path);a=p.parse_args();main(a.donors,a.out)

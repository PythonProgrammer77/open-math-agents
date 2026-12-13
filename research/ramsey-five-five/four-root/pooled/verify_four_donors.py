"""Standard-library replay of the finite four-donor family exclusion."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,permutations,product
from pathlib import Path
import argparse,json
from verify_independent_high_examples import decode,check

E4=list(combinations(range(4),2));E3=list(combinations(range(3),2))


@lru_cache(None)
def view(deg,marks):
    alternatives=[]
    for perm in permutations(range(3)):
        remap={tuple(sorted((perm[i],perm[j]))):p for p,(i,j) in enumerate(E3)}
        values=[0]*3
        for xy,i in remap.items():values[i]=marks[E3.index(xy)]
        alternatives.append(tuple(deg[i] for i in perm)+tuple(values))
    return min(alternatives)


def rooted(graph):
    total=Counter()
    for vs in combinations(range(len(graph)),3):
        if all(vs[j] in graph[vs[i]] for i,j in E3):
            degrees=tuple(len(graph[v]) for v in vs)
            tri=tuple(len(graph[vs[i]]&graph[vs[j]]) for i,j in E3)
            total[view(degrees,tri)]+=1
    return total


def main():
    p=argparse.ArgumentParser();p.add_argument('certificate',nargs='?',type=Path,default=Path('four-donor-family-abstract-dual.json'));a=p.parse_args()
    data=json.loads(a.certificate.read_text());prices={tuple(k):Fraction(v) for k,v in data['prices']}
    types=set();codes=set();donor_charge=[]
    for m,txt in data['donors']:
        assert check(txt)[0]==m and len(decode(txt))==21
        graph=decode(txt);codes.update(map(len,graph));rows=rooted(graph);types.update(rows)
        charge=sum(prices.get(('v',)+k,0)*n for k,n in rows.items());donor_charge.append((m,str(charge)))
        assert prices.get(('count',m),0)<=charge
    spec=prices.get(('special',),0);assert spec<=0
    assert len(types)==48
    low=sorted(c for c in codes if c<10);big=sorted(c for c in codes if c>=10)
    neighbors=[tuple(j for j in range(4) if j!=i) for i in range(4)]
    indexes=[tuple(E4.index(tuple(sorted((i,j)))) for j in ns) for i,ns in enumerate(neighbors)]
    opposite=[tuple(next(z for z in ns if z not in (ns[a],ns[b])) for a,b in E3) for ns in neighbors]
    masks=[s for s in range(64) if all(sum((s>>i)&1 for i,e in enumerate(E4) if v in e)<=1 for v in range(4))]
    checked=0;max_charge=None
    for t in product((1,2,3,4),repeat=4):
        tri=[tuple(t[i] for i in order) for order in opposite]
        for mask in masks:
            for c in product(*(big if (mask>>j)&1 else low for j in range(6))):
                marks=tuple(view(tuple(c[i] for i in ids),tt) for ids,tt in zip(indexes,tri))
                missing=[i for i,r in enumerate(marks) if r not in types]
                if len(missing)>1:continue
                for special_vertex in (missing if missing else range(-1,4)):
                    cost=sum(prices.get(('v',)+r,0) for i,r in enumerate(marks) if i!=special_vertex)
                    if special_vertex>=0:cost+=spec
                    assert cost<=0,(c,t,special_vertex,cost)
                    max_charge=cost if max_charge is None else max(cost,max_charge);checked+=1
    target=64*prices.get(('count',100),0)+20*prices.get(('count',99),0)+266*spec
    assert target>0 and str(target)==data['target']
    print('ordinary views',len(types),'allowed fully labeled quartet assignments',checked,'highest charge',max_charge)
    print('donor charges',donor_charge,'special price',spec,'positive overall target',target)


if __name__=='__main__':main()

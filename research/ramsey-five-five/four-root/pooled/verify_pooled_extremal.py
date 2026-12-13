"""Check a pooled extremal-root witness with sets and rational arithmetic."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse,json
from verify_independent_high_examples import decode,check


def group(d):return 0 if d<10 else 1 if d<12 else 2


def graphs(c):
    if c==0:return [[]]
    if c==1:return [[set()]]
    if c==2:return [[set(),set()],[{1},{0}]]
    return [decode(line) for line in Path(f'r35_{c}.g6').read_text().splitlines()]


def iso(a,b):
    if len(a)!=len(b):return False
    fp=lambda rows:[(len(adj),tuple(sorted(len(rows[w]) for w in adj))) for adj in rows]
    ax,bx=fp(a),fp(b)
    if sorted(ax)!=sorted(bx):return False
    order=sorted(range(len(a)),key=lambda v:ax.count(ax[v]))
    def more(mapping,unused):
        if not unused:return True
        v=order[len(mapping)]
        for w in unused:
            if ax[v]==bx[w] and all((i in a[v])==(j in b[w]) for i,j in mapping):
                if more(mapping+[(v,w)],unused-{w}):return True
        return False
    return more([],set(range(len(a))))


def same(left,right):
    assert all(left[k]==right[k] for k in set(left)|set(right))


def main():
    p=argparse.ArgumentParser();p.add_argument('witness',type=Path);a=p.parse_args()
    data=json.loads(a.witness.read_text());assert data['exact_H']
    raw=[(meta,Fraction(val)) for meta,val in data['values']];assert all(val>0 for _,val in raw)
    star_h=Counter();edge_h=Counter();xspec=Counter();sstar=defaultdict(Counter);sflag=defaultdict(Counter)
    occupancy=Counter();quartet_occupancy=Counter();catalog_occupancy=Counter()
    tri_degree=Counter();tri_base=Counter();tri_count=Counter();tri_bases=Counter()
    flag_F=Counter();flag_triples=Counter();Fcount=Counter();special_f=Counter()
    H={};N_Q=0
    for m,v in raw:
        if m[0]!='H':continue
        _,c,i=m;g=graphs(c)[i-1];H[c,i]=g;edge_h[c,i]+=v
        for x,adj in enumerate(g):
            q=len(adj);tri_degree[q]+=v
            if group(c):tri_base[q,group(c)]+=v
            for y in adj:
                if x<y:
                    a1,a2=sorted((len(adj),len(g[y])))
                    catalog_occupancy[c if c>=10 else 0,a1,a2]+=v
    edges=list(combinations(range(4),2))
    for m,v in raw:
        typ=m[0]
        if typ=='H':continue
        if typ=='P':
            _,d,c,i=m;assert (c,i) in H;xspec[c,i]+=v;sstar[d][c,i]+=v
        if typ=='Q':
            _,ts,cs=m;assert len(ts)==4 and len(cs)==6 and min(ts)>=1 and max(ts)<=4
            high=[e for e,c in zip(edges,cs) if c];assert len({z for pair in high for z in pair})==2*len(high)
            for pair,c in zip(edges,cs):
                x,y=sorted(ts[z] for z in range(4) if z not in pair)
                quartet_occupancy[c,x,y]+=v
            N_Q+=v
        if typ=='F':
            _,e,txt=m;assert check(txt)[0]==e and e in (99,100);Fcount[e]+=v;g=decode(txt)
            assert len(g)==21
            for adj in g:
                ns=sorted(adj)
                sub=[{j for j,y in enumerate(ns) if y in g[x]} for x in ns]
                candidates=[key for key,h in H.items() if key[0]==len(adj) and iso(sub,h)]
                assert len(candidates)==1;c,i=candidates[0];star_h[c,i]+=v
            for x,y in combinations(range(21),2):
                if y in g[x]:
                    assert not (len(g[x])>=10 and len(g[y])>=10)
                    zs=g[x]&g[y];t=len(zs);k=sum(len(g[z])>=12 for z in zs)
                    b=max(group(len(g[x])),group(len(g[y])));assert not b or k==0
                    flag_F[t,b,k]+=v
        if typ=='U':
            _,d,t,b,k=m;assert d in (20,22) and 0<=t<=4 and 0<=k<=t and (b==0 or b in (1,2) and k==0)
            sflag[d][t,b,k]+=v;flag_F[t,b,k]+=v
        if typ=='T':
            _,t,b,fs=m;assert 0<=t<=4 and len(fs)==3 and sum(f[1] for f in fs)<=t
            assert sorted(f[0] for f in fs)==([0,0,0] if b==0 else [0,b,b])
            assert b in (0,1,2) and all(0<=k<=t and (not b0 or not k) for b0,k in fs)
            for b0,k in fs:flag_triples[t,b0,k]+=v
            tri_count[t]+=v
            if b:tri_bases[t,b]+=v
    color=data.get('color')
    if color:
        expected={int(k):n for k,n in data['roots'].items()};assert color in ('red','blue')
        assert sum(expected.values())==42 and 22<=expected[100]<=42
        assert Fcount==expected
        assert all(v.denominator==1 for m,v in raw)
    else:assert Fcount=={99:20,100:64}
    same(Counter({k:2*x for k,x in edge_h.items()}),star_h+xspec)
    assert all(xspec[k]<=edge_h[k] for k in xspec)
    same(quartet_occupancy,catalog_occupancy);same(tri_degree,Counter({k:3*n for k,n in tri_count.items()}))
    same(tri_base,tri_bases);same(flag_F,flag_triples)
    ds=(20,22) if not color else (20,) if color=='red' else (22,)
    for d in ds:
        t0=data['t20'] if d==20 else 200-data['t20'];ss=sstar[d];flags=sflag[d]
        assert sum(ss.values())==d and sum(v*c for (c,i),v in ss.items())==2*t0
        assert sum(v for (c,i),v in ss.items() if c>=10)<=4
        for t in range(5):
            val=sum(v*sum(len(ast)==t for ast in H[c,i]) for (c,i),v in ss.items())
            assert val==2*sum(v for (t1,b,k),v in flags.items() if t1==t)
            for b in (1,2):
                val=sum(v*sum(len(ast)==t for ast in H[c,i]) for (c,i),v in ss.items() if group(c)==b)
                assert val==sum(v for (t1,b1,k),v in flags.items() if (t1,b1)==(t,b))
        mass=sum(v*sum(map(len,H[c,i]))/2 for (c,i),v in ss.items() if c>=12)
        assert mass==sum(v*k for (t,b,k),v in flags.items())
    if color:
        d=ds[0];assert sum(edge_h.values())==(21*42+d)//2
        expected=sum(size*count for size,count in Fcount.items())+(data['t20'] if d==20 else 200-data['t20'])
        assert 3*sum(tri_count.values())==expected
        assert set(sstar)==set(ds) and set(sflag)==set(ds)
    else:assert sum(edge_h.values())==903 and sum(tri_count.values())==2860
    for k in range(5):
        marked=sum(val*(s*(s-1)//2) for (t,b,s),val in flag_F.items() if t==k)
        assert marked<=k*(k-1)//2*tri_count[k]
    print('edge mass',sum(edge_h.values()),'triangle mass',sum(tri_count.values()),'quartet mass',N_Q,'root masses',dict(Fcount))
    print('exact empirical links',len(edge_h),'minimum forbidden-adjacent and flag constraints passed')
    print('triangles by valency',[(t,str(tri_count[t])) for t in range(5)])


if __name__=='__main__':main()

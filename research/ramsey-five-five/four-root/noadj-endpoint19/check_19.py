"""Verify degree-19 extremal links and exact exterior multiplicities around their heavy quartet."""
from base64 import b64decode
from collections import Counter
from hashlib import sha256
from itertools import combinations,combinations_with_replacement,permutations,product
from pathlib import Path
import argparse,tarfile
HERE=Path(__file__).resolve().parent
PAIRS=tuple(combinations(range(4),2))
MATCH=(((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))
LARGE=(7,11,13,14,15)

def decoded(row):
    edges=[set() for _ in range(19)]
    for v in range(19):
        for u in range(v):
            p=v*(v-1)//2+u
            if (ord(row[1+p//6])-63)&(32>>(p%6)):
                edges[u].add(v);edges[v].add(u)
    return edges

def check_catalog(archive,records):
    trans=bytes.maketrans(bytes(range(63,127)),b'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/')
    pair_bits={(i,j):1<<(191-j*(j-1)//2-i) for i,j in combinations(range(19),2)}
    stars=[sum(v for pair,v in pair_bits.items() if i in pair) for i in range(19)]
    got=[];digest=sha256()
    with tarfile.open(archive,'r|gz') as tf:
        for member in tf:
            if member.name=='r45extreme/r4519.90.g6':break
        else:raise ValueError('90-edge order-19 member missing')
        with tf.extractfile(member) as stream:
            for k,row in enumerate(stream,1):
                digest.update(row);g=row.rstrip(b'\n');assert len(g)==30 and g[0]==82
                v=int.from_bytes(b64decode(g[1:].translate(trans)+b'AAA'),'big')
                assert v.bit_count()==90
                heavy=[i for i,mask in enumerate(stars) if (v&mask).bit_count()>=10]
                if len(heavy)<=4 and all(not(v&pair_bits[a,b]) for a,b in combinations(heavy,2)):
                    assert len(heavy)==4;got.append((k,g.decode()))
    assert k==5887380 and got==records
    assert digest.hexdigest()=='c6d7437608a6ff87c969ea1628fead0f885a55cc2c788d458f9eded6c237d8a0'
    print(f'complete 19-vertex 90-edge stratum, {k} graphs, all {len(got)} independent-high links have four high vertices; member sha256 {digest.hexdigest()}',flush=True)

def dimensions(g):
    q=[i for i,nb in enumerate(g) if len(nb)>=10];assert len(q)==4 and all(v not in g[u] for u,v in combinations(q,2))
    c=tuple(len(g[x]) for x in q)
    f=[sum(1<<i for i,v in enumerate(q) if x in g[v]) for x in range(19) if x not in q]
    assert 0 not in f
    return c,tuple(3-f.count(1<<i) for i in range(4)),tuple(sum((z>>i)&(z>>j)&1 for z in f) for i,j in PAIRS)

def pairs_possible(d,cap):
    d0,d1,d2,d3=d
    if sum(d)%2:return False
    k=(d0+d1+d2-d3)//2
    a=max(0,k-d2);b=min(cap[0],cap[5]+k-d2)
    c=max(0,k-d1);e=min(cap[1],cap[4]+k-d1)
    lo=max(a+c,d0-cap[2],k-cap[3]);hi=min(b+e,d0,k)
    return a<=b and c<=e and lo<=hi

def check_one(c,scap,cap,D):
    B=23;b=[D[i]-1-c[i] for i in range(4)];W=sum(b)
    if min(*cap,*scap,*b)<0 or W<B:return False
    # 2 times the number of quadruply occupied rows plus the number of triply
    # occupied rows cannot exceed this excess over the minimum total load.
    gamma=W-2*B+sum(scap)
    if gamma<0:return False
    singles_by_total={}
    def small(rem,available,rows):
        pair_total=sum(rem)-rows
        single_total=rows-pair_total
        if not 0<=single_total<=sum(scap) or not 0<=pair_total<=sum(available):return False
        if single_total not in singles_by_total:
            singles_by_total[single_total]=[s for s in product(*(range(x+1) for x in scap)) if sum(s)==single_total]
        for s in singles_by_total[single_total]:
            d=[r-v for r,v in zip(rem,s)]
            if min(d)>=0 and pairs_possible(d,available):return True
        return False
    def grow(j,rem,available,rows,left):
        if j==len(LARGE):return small(rem,available,rows)
        m=LARGE[j];verts=[u for u in range(4) if m>>u&1];edges=[t for t,(u,v) in enumerate(PAIRS) if m>>u&1 and m>>v&1]
        cost=m.bit_count()-2
        limit=min(rows,left//cost,*(rem[u] for u in verts),*(available[e] for e in edges))
        for n in range(limit+1):
            if grow(j+1,[r-n*(u in verts) for u,r in enumerate(rem)],[r-n*(e in edges) for e,r in enumerate(available)],rows-n,left-cost*n):return True
        return False
    return grow(0,b,cap,B,gamma)

def accepts(dim,D):
    c,scap,J=dim
    for match in MATCH:
        cap=[(13 if pair in match else 9)-42+D[i]+D[j]-J[t] for t,pair in enumerate(PAIRS) for i,j in [pair]]
        if check_one(c,scap,cap,D):return True
    return False

def main():
    p=argparse.ArgumentParser();p.add_argument('--archive',type=Path);p.add_argument('--all-profiles',action='store_true');a=p.parse_args()
    records=[(int(i),g) for i,g in (x.split() for x in (HERE/'catalog-201.tsv').read_text().splitlines())]
    if a.archive:check_catalog(a.archive,records)
    dims=[dimensions(decoded(g)) for _,g in records]
    if a.all_profiles:profiles=list(combinations_with_replacement(range(19,24),4))
    else:profiles=[(21,21,21,21),(21,21,21,22),(21,21,21,23),(21,21,22,22)]
    for D in profiles:
        perms=sorted(set(permutations(D)));ids=[i for (i,_),d in zip(records,dims) if any(accepts(d,r) for r in perms)]
        print(sum(D),','.join(map(str,D)),len(ids),','.join(map(str,ids)) or '-',flush=True)
if __name__=='__main__':main()

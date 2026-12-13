"""Verify a projected graph for each of the 468,378 four-clique frames."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from hashlib import sha256
import argparse

EDGES=tuple(combinations(range(4),2))

@lru_cache(maxsize=None)
def relabel(n,m,word):
    return {sum(((word>>(p[i]*m+q[j]))&1)<<(i*m+j) for i in range(n) for j in range(m))
            for p in permutations(range(n)) for q in permutations(range(m))}

def domains(source,hashes):
    possible=defaultdict(set)
    for line in hashes.read_text().splitlines():
        n,count,h=line.split();n=int(n);f=source/f'r35_{n}.g6'
        raw=b'A?\nA_\n' if n==2 and not f.is_file() else f.read_bytes()
        assert sha256(raw).hexdigest()==h and len(raw.splitlines())==int(count)
        for word in raw.splitlines():
            rows=[set() for _ in range(n)]
            bits=''.join(f'{c-63:06b}' for c in word[1:])
            for (b,a),v in zip(((b,a) for b in range(n) for a in range(b)),bits):
                if v=='1':rows[a].add(b);rows[b].add(a)
            for i,j in combinations(range(n),2):
                if j not in rows[i]:continue
                for a,b in ((i,j),(j,i)):
                    u=sorted(rows[a]-{b});v=sorted(rows[b]-{a})
                    mask=sum((y in rows[x])<<(p*len(v)+q) for p,x in enumerate(u) for q,y in enumerate(v))
                    possible[n,len(u)+1,len(v)+1].update(relabel(len(u),len(v),mask))
    signature={}
    for k,D in possible.items():
        maxima=tuple(v for v in sorted(D) if not any((v|w)==w for w in D if w!=v))
        signature[k]=k[1],k[2],maxima
    return signature

def checked(t,masks):
    groups=[];order=4
    for n in t:groups.append(list(range(order,order+n-1)));order+=n-1
    red=[0]*order
    def add(i,j):red[i]|=1<<j;red[j]|=1<<i
    for i,j in EDGES:add(i,j)
    for i,U in enumerate(groups):
        for v in U:
            for j in range(4):
                if j!=i:add(v,j)
    for (i,j),mat in zip(EDGES,masks):
        for r,v in enumerate(groups[i]):
            for s,w in enumerate(groups[j]):
                if mat>>(r*len(groups[j])+s)&1:add(v,w)
    def clique(G,S,k):
        while S.bit_count()>=k:
            bit=S&-S;i=bit.bit_length()-1;S-=bit
            if k==1 or clique(G,S&G[i],k-1):return True
        return False
    allv=(1<<order)-1
    assert not clique(red,allv,5)
    assert not clique([allv^row^(1<<i) for i,row in enumerate(red)],allv,5)

def run(source,frames,keys):
    root=Path(__file__).resolve().parent;sigs=domains(source,root/'matching-catalog-check.txt')
    code={v:i for i,v in enumerate(sorted(set(sigs.values())))}
    def classify(t,c):return tuple(code[sigs[c[5-p],t[a],t[b]]] for p,(a,b) in enumerate(EDGES))
    weights=defaultdict(Counter)
    with frames.open() as inp:
        next(inp)
        for line in inp:
            b,*v=map(int,line.split());t=v[:4];c=v[4:10];k=classify(t,c)
            weights[k][2*b]+=1;weights[k][2*b+1]+=v[-1]
    with keys.open() as inp:
        next(inp);n=0
        for line in inp:
            v=list(map(int,line.split()));t=v[:4];c=v[4:10];m=v[16:];k=classify(t,c)
            got=weights.pop(k)
            assert [got[i] for i in range(4)]==v[10:14] and v[14]==1
            for p,(a,b) in enumerate(EDGES):assert m[p] in sigs[c[5-p],t[a],t[b]][2]
            checked(t,m);n+=1
    assert not weights
    print(n,'projected graph witnesses, each checked in both colors; every input frame covered')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('frames',type=Path);p.add_argument('keys',type=Path);a=p.parse_args()
    run(a.catalog,a.frames,a.keys)

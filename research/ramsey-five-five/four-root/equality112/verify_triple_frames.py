"""Reconstruct the five alignment orbits and all 111-edge donors using the earlier physical verifier."""
import argparse,json,sys
from functools import lru_cache
from itertools import combinations,permutations,product
from pathlib import Path

def main(certificate,folder):
    sys.path.insert(0,str(certificate))
    from verify_112_host import recover, read_graph, isomorphisms
    hs=[[(j-i)%13 in (1,5,8,12) for j in range(13)] for i in range(13)]
    common=[j for j in range(13) if hs[0][j]]
    stab={tuple(common.index(p[j]) for j in common) for p in isomorphisms(hs,hs,[int(j==0) for j in range(13)],[int(j==0) for j in range(13)])}
    perms=set(permutations(range(4)))
    coset=lambda f: frozenset(tuple(f[h[j]] for j in range(4)) for h in stab)
    domain={coset(f) for f in perms};assert len(stab)==4 and len(domain)==6
    space=set(product(domain,repeat=3));graphs=[read_graph(w) for w in (certificate/'edges-111.g6').read_text().splitlines()]
    @lru_cache(None)
    def roles(key):
        out={}
        for i,g in enumerate(graphs):
            for mask in recover(hs,g,key):assert mask not in out;out[mask]=i
        return out
    for idx,rec in enumerate(json.loads((folder/'frames.json').read_text())):
        triple=rec['frame'];orb=set()
        for z in perms:
            sets=[coset(tuple(z[v] for v in s)) for s in triple]
            orb.update(permutations(sets))
        assert orb<=space and len(orb)==6*rec['multiplicity'];space-=orb
        fields=iter(map(int,(folder/f'frame{idx}.txt').read_text().split()))
        fixed=[next(fields) for _ in range(31)];assert len(fixed)==31
        for a,b in combinations(triple,2):
            key=tuple(a.index(t) for t in b);n=next(fields);found={next(fields):next(fields) for _ in range(n)}
            assert len(found)==n and found==roles(key)
        assert next(fields,None) is None
    assert not space
    print('PASS all 216 labeled orientation triples, five disjoint orbits; every crossing mask and donor ID independently recovered')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('host_certificate',type=Path);p.add_argument('frames',type=Path);a=p.parse_args();main(a.host_certificate.resolve(),a.frames)

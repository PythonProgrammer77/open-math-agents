"""Check every eligible tip edge and the full core for the graph-only witnesses."""
from itertools import permutations
from pathlib import Path
import argparse,json
from cap_orbits import E,audit_witness,label_demands


def adjsets(raw):
    n=raw[0]-63;g=[0]*n
    for v in range(n):
        for u in range(v):
            k=v*(v-1)//2+u
            if (raw[1+k//6]-63)>>(5-k%6)&1:g[v]|=1<<u;g[u]|=1<<v
    return g


def matching(rows,available):
    if not rows:return 0
    vals=[matching(rows[1:],available)]
    for col in range(3):
        if rows[0]&(1<<col)&available:
            vals.append(1+matching(rows[1:],available^(1<<col)))
    return max(vals)


def masks(G,a,b):
    result=set()
    for x in range(len(G)):
        if G[x].bit_count()!=a+1:continue
        for y in range(len(G)):
            if not (G[x]>>y&1) or G[y].bit_count()!=b+1:continue
            A=[v for v in range(len(G)) if v!=y and G[x]>>v&1]
            B=[v for v in range(len(G)) if v!=x and G[y]>>v&1]
            for p in permutations(A):
                for q in permutations(B):
                    result.add(sum((G[v]>>w&1)<<(i*b+j) for i,v in enumerate(p) for j,w in enumerate(q)))
    return result


def main():
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('examples',type=Path);a=p.parse_args()
    demands=label_demands()
    for r in json.loads(a.examples.read_text()):
        s=tuple(r['s']);cap=r['cap'];assert not any(all(v<=w for v,w in zip(req,cap)) for req in demands[s])
        red=[]
        for (i,j),source,lim in zip(E,r['sources'],cap):
            n=source['order'];raw=(a.catalog/f'r35_{n}.g6').read_bytes().splitlines()[source['index']-1]
            assert raw.decode()==source['graph6']
            H=adjsets(raw);domain=masks(H,s[i],s[j]);m=source['matrix'];assert m in domain
            best=max(matching(tuple((v>>(x*s[j]))&((1<<s[j])-1) for x in range(s[i])),(1<<s[j])-1) for v in domain)
            assert best==source['maximum_matching']<=lim
            for x in range(s[i]):
                for y in range(s[j]):
                    if m>>(x*s[j]+y)&1:red.append(((i,x),(j,y)))
        audit_witness(s,cap,red);print(s,'all six graph-only maxima, actual selected matrices and blue-five-free projection verified')

if __name__=='__main__':main()

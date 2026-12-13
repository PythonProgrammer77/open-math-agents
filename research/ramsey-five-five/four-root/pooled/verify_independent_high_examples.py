"""Directly check all four- and five-subsets of each exhibited root graph."""
from itertools import combinations
from pathlib import Path
import argparse


def decode(raw):
    n=ord(raw[0])-63
    bits=''.join(f'{ord(c)-63:06b}' for c in raw[1:])
    adj=[set() for _ in range(n)]
    pos=0
    for v in range(n):
        for u in range(v):
            if bits[pos]=='1':adj[u].add(v);adj[v].add(u)
            pos+=1
    return adj


def encode(adj):
    n=len(adj)
    bits=''.join('1' if u in adj[v] else '0' for v in range(n) for u in range(v))
    bits+='0'*(-len(bits)%6)
    return chr(63+n)+''.join(chr(63+int(bits[i:i+6],2)) for i in range(0,len(bits),6))


def check(raw):
    adj=decode(raw);V=range(len(adj));degrees=list(map(len,adj))
    assert not any(all(b in adj[a] for a,b in combinations(vs,2)) for vs in combinations(V,4))
    assert not any(all(b not in adj[a] for a,b in combinations(vs,2)) for vs in combinations(V,5))
    heavy=[v for v in V if degrees[v]>=10]
    assert all(b not in adj[a] for a,b in combinations(heavy,2))
    return sum(degrees)//2,sorted(degrees[v] for v in heavy)


def main():
    p=argparse.ArgumentParser();p.add_argument('file',type=Path,nargs='?',default=Path('independent-high-examples.g6'))
    p.add_argument('--extract',action='store_true');a=p.parse_args()
    if a.extract:
        examples=[]
        for name in ['10-11-13-13','11-11-12-13']:
            log=Path('tight21-weaker')/(name+'.log')
            true={int(x) for row in log.read_text().splitlines() if row.startswith('v ') for x in row.split()[1:] if int(x)>0}
            adj=[set() for _ in range(21)]
            for var,(u,v) in enumerate(combinations(range(21),2),2):
                if var in true:adj[u].add(v);adj[v].add(u)
            expr=encode(adj);assert check(expr)[0]==100;examples.append(expr)
        a.file.write_text('\n'.join(examples)+'\n')
    for raw in a.file.read_text().splitlines():
        edges,heavy=check(raw);print('order',ord(raw[0])-63,'edges',edges,'independent high degrees',heavy)


if __name__=='__main__':main()

"""Extract all labeled bipartite blocks with joint secondary-clique degree costs."""
from pathlib import Path
from itertools import permutations
from collections import defaultdict
import sys
from clique_blocks import graph6


def generate(directory):
    output=set()
    for c in range(6,14):
        for w in (directory/f'r35_{c}.g6').read_text().splitlines():
            G=graph6(w);h=sum(map(len,G))//2
            for x,u0 in enumerate(G):
                for y in u0:
                    a=u0-{y};b=G[y]-{x};rest=set(range(c))-a-b-{x,y}
                    def budget(a,b):
                        if len(a)!=3:return 0
                        return sum(max(0,len(G[v]&a)-1) for v in b)+sum(a<=G[v] for v in rest)
                    z1,z2=budget(a,b),budget(b,a)
                    for aa in permutations(a):
                        for bb in permutations(b):
                            m=sum(1<<(i*len(b)+j) for i,v in enumerate(aa) for j,z in enumerate(bb) if z in G[v]);output.add((c,len(a)+1,len(b)+1,m,h,z1,z2))
    return sorted(output)
if __name__=='__main__':
    for z in generate(Path(sys.argv[1])):print(*z)

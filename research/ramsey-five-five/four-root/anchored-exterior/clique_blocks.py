"""Local crossing blocks at a red four-clique from the small (3,5) catalogs."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, combinations
from pathlib import Path
import sys


def graph6(word):
    n=ord(word[0])-63
    adj=[set() for i in range(n)]
    for j in range(n):
        for i in range(j):
            k=j*(j-1)//2+i
            if (ord(word[1+k//6])-63)>>(5-k%6)&1:
                adj[i].add(j)
                adj[j].add(i)
    return adj


@lru_cache(None)
def labelled(n,m,mask):
    result=set()
    for p in permutations(range(n)):
        for q in permutations(range(m)):
            result.add(sum(1<<(i*m+j) for i in range(n) for j in range(m) if mask>>(p[i]*m+q[j])&1))
    return result


def get_blocks(directory):
    groups=defaultdict(set)
    groups[2,0,0]={0}
    for n in range(3,14):
        lines=(directory/f'r35_{n}.g6').read_text().splitlines()
        for word in lines:
            adj=graph6(word)
            for i,u in enumerate(adj):
                for j in u:
                    left=sorted(u-{j});right=sorted(adj[j]-{i})
                    assert set(left).isdisjoint(right)
                    mask=sum(1<<(x*len(right)+y) for x,p in enumerate(left) for y,q in enumerate(right) if q in adj[p])
                    groups[n,len(left),len(right)].update(labelled(len(left),len(right),mask))
    return groups


def maximal(options):
    big=sorted(options,key=int.bit_count,reverse=True)
    result=[]
    for v in big:
        if not any(v&~w==0 for w in result):result.append(v)
    return sorted(result)


if __name__=='__main__':
    groups=get_blocks(Path(sys.argv[1]))
    for (n,l,r),options in sorted(groups.items()):
        print(n,l,r,len(options),','.join(map(str,sorted(options))),sep='\t')
        if l==r==3:
            best=maximal(options)
            print(n,l,r,len(options),len(best),sorted({v.bit_count() for v in best}),file=sys.stderr)

"""Exterior partitions for a supplied 30-point linear space, using exact cover on points."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import sys
HERE=Path(__file__).resolve().parent

def geometry(blocks,n=30):
    blocks=[frozenset(b) for b in blocks]
    assert n in (30,31)
    assert Counter(map(len,blocks))==({2:27,3:64,4:36} if n==30 else {2:24,3:61,4:43})
    assert Counter(p for b in blocks for p in b)==Counter({p:13 for p in range(n)})
    assert Counter(tuple(sorted(p)) for b in blocks for p in combinations(b,2))==Counter(combinations(range(n),2))
    pairs=[(i,j) for i,j in combinations(range(len(blocks)),2) if blocks[i].isdisjoint(blocks[j])]
    assert len(pairs)==(5661 if n==30 else 5710)
    return blocks,pairs

def partitions(blocks,n=30):
    masks=[sum(1<<i for i in b) for b in blocks]
    options=[[j for j,m in enumerate(masks) if m>>i&1] for i in range(n)]
    def dfs(left,taken):
        if not left:
            if len(taken)<=13:yield tuple(sorted(taken))
            return
        if len(taken)+(left.bit_count()+3)//4>13:return
        lists=([j for j in col if masks[j]&left==masks[j]] for i,col in enumerate(options) if (left>>i)&1)
        for j in min(lists,key=len):
            yield from dfs(left^masks[j],taken+(j,))
    return dfs(2**n-1,())

def main():
    data=json.loads((HERE/'Inputs/support30.json').read_text())
    for idx in range(5):
        blocks,pairs=geometry(data['instances'][idx]['example_blocks'])
        arr=list(partitions(blocks))
        assert len(set(arr))==len(arr)
        covered=Counter(pair for a in arr for pair in combinations(a,2))
        missing=[q for q in pairs if not covered[q]]
        print(idx,len(arr),dict(sorted(Counter(map(len,arr)).items())),'uncovered',len(missing),'first',missing[:1],flush=True)
        if len(sys.argv)>1:
            dest=Path(sys.argv[1]);(dest/f'part30-{idx}.txt').write_text('\n'.join(' '.join(map(str,a)) for a in arr)+'\n')
if __name__=='__main__':main()

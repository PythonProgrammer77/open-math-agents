"""Triangle flags at a red root that attains its 19- or 21-vertex local maximum."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
from link_roles import graph6


def flags(critical19,sequences21):
    observed = set()
    for line in critical19.read_text().splitlines():
        _, word = line.split()
        G=graph6(word); degree=[s.bit_count() for s in G]
        assert len(G)==19 and sum(degree)==180
        for a,b,c in combinations(range(19),3):
            if G[a]>>b&1 and G[a]>>c&1 and G[b]>>c&1:
                mark=sorted((degree[v],(G[i]&G[j]).bit_count()) for v,i,j in ((a,b,c),(b,c,a),(c,a,b)))
                observed.add((19,*(4*(d-1)+t-1 for d,t in mark)))
    permitted=set()
    for line in sequences21.read_text().splitlines()[1:]:
        s=line.split()
        if s[1]!='realized':continue
        actual=graph6(s[5]);counts=Counter(v.bit_count() for v in actual)
        assert counts[8]==int(s[2]) and counts[9]==int(s[3]) and sum(k*v for k,v in counts.items())==200
        for a,b,c in combinations((v.bit_count() for v in actual),3):
            permitted.add((21,*sorted((a,b,c))))
    return sorted(observed|permitted)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('critical19',type=Path);p.add_argument('sequences21',type=Path);a=p.parse_args()
    for v in flags(a.critical19,a.sequences21):print(*v)

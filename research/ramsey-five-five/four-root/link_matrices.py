from pathlib import Path
from itertools import permutations,combinations
from collections import defaultdict
import hashlib
import sys
root=Path(sys.argv[1])
source={int(a):(int(b),c) for a,b,c in (x.split() for x in Path('catalog-check.txt').read_text().splitlines())}
result=defaultdict(set)
for n,(count,checksum) in source.items():
    p=root/f'r35_{n}.g6'
    assert hashlib.sha256(p.read_bytes()).hexdigest()==checksum
    words=p.read_text().splitlines();assert len(words)==count
    for s in words:
        G=[set() for _ in range(n)];k=0
        for i in range(n):
            for j in range(i):
                if (ord(s[1+k//6])-63)>>(5-k%6)&1:G[i].add(j);G[j].add(i)
                k+=1
        assert all(not (G[a]&G[b]) for a in range(n) for b in G[a])
        assert all(any(b in G[a] for a,b in combinations(t,2)) for t in combinations(range(n),5))
        e=sum(map(len,G))//2
        for a in range(n):
            for b in G[a]:
                u=G[b]-{a};v=G[a]-{b}
                for U in permutations(u):
                    for V in permutations(v):
                        m=sum((y in G[x])<<(i*len(v)+j) for i,x in enumerate(U) for j,y in enumerate(V))
                        result[n,len(u)+1,len(v)+1,m].add(e)
out=Path('link-matrices.tsv')
out.write_text(''.join(' '.join(map(str,(*key,min(values),max(values))))+'\n' for key,values in sorted(result.items())))
print(len(result),hashlib.sha256(out.read_bytes()).hexdigest())

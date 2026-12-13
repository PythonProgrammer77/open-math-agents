"""Check the published high-edge catalogues on order 12 and an explicit sharp projection."""
from itertools import combinations
from pathlib import Path
import argparse,tarfile,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from link_roles import graph6

def monochromatic(g,q,color):
    return all((g[i]>>j)&1==color for i,j in combinations(q,2))

def root_pairs(g):
    red4=[q for q in combinations(range(12),4) if monochromatic(g,q,0)]
    return [set(p) for p in combinations(range(12),2) if all(set(p).intersection(q) for q in red4)]

def main(archive,record):
    with tarfile.open(archive) as tar:
        for m in (46,47,48):
            lines=tar.extractfile(f'r45extreme/r4512.{m}.g6').read().decode().splitlines()
            for text in lines:
                g=graph6(text)
                assert sum(w.bit_count() for w in g)==2*m
                assert not root_pairs(g)
            print(m,'published blue graphs',len(lines),'with a two-vertex cover of all red four-cliques',0)
    _,word,x,y,b=record.read_text().splitlines()[-1].split();x,y,b=map(int,(x,y,b))
    g=graph6(word)+[x|(b<<11),y|(b<<10)]
    for i in range(10):g[i]|=((x>>i&1)<<10)|((y>>i&1)<<11)
    assert sum(w.bit_count() for w in g)==90
    assert not any(monochromatic(g,t,1) for t in combinations(range(12),4))
    options=root_pairs(g);p,q=next((u,v) for u,v in combinations(options,2) if u.isdisjoint(v))
    g+= [0]*4
    def blue(i,j):g[i]|=1<<j;g[j]|=1<<i
    for i in range(12,16):
        for j in (p if i%2 else q):blue(i,j)
        for j in range(12,i):blue(i,j)
    for five in combinations(range(16),5):assert not any(monochromatic(g,five,c) for c in (0,1))
    print('literal clean 16-vertex projection at 45 edges with four common vertices, two blue neighbors each',sorted(p),sorted(q))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('published_tar',type=Path);a.add_argument('record',type=Path);v=a.parse_args();main(v.published_tar,v.record)

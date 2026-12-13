"""Exact red edge counts in the four undecided blocks of a marked edge's link.
Tips are ordered. P sees neither tip in red. X and Y see respectively only
the first and the second tip in red. The classes X,Y are independent.
"""
from pathlib import Path
from itertools import permutations
import sys
from link_roles import graph6

def members(row):
    return [i for i in range(row.bit_length()) if row>>i&1]
def count(g,a,b):
    n=sum((g[i]&b).bit_count() for i in members(a))
    return n//2 if a==b else n
def generate(source, start=6):
    out=set()
    for n in range(start,14):
        filename=source/f"r35_{n}.g6"
        words=filename.read_text().splitlines() if n!=2 or filename.exists() else ["A?","A_"]
        for line in words:
            g=graph6(line)
            for a,b in permutations(range(n),2):
                if not g[a]>>b&1:continue
                X=g[a]^(1<<b);Y=g[b]^(1<<a)
                assert not X&Y and count(g,X,X)==count(g,Y,Y)==0
                P=((1<<n)-1)^(X|Y|(1<<a)|(1<<b))
                ds=(count(g,P,P),count(g,P,X),count(g,P,Y),count(g,X,Y))
                h=1+X.bit_count()+Y.bit_count()+sum(ds)
                assert 2*h==sum(row.bit_count() for row in g)
                out.add((n,1+X.bit_count(),1+Y.bit_count(),h,*ds))
    print("codegree deg_first deg_second h PP PX PY XY")
    for item in sorted(out):print(*item)
if __name__=="__main__":generate(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 6)

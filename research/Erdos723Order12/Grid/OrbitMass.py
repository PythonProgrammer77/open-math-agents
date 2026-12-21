"""Audit the independent orbit mass for the ten three-point fibers of support thirty."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json,re,sys

def check(designs,histogram,source):
    profile=json.loads(source.read_text())['instances'][0]
    tag=profile['point_labels']
    expected=Counter(tuple(sorted(tag[x] for x in b)) for b in profile['example_blocks'])
    lines=0
    with designs.open() as data:
        for row in data:
            nums=list(map(int,row.split()));bs=nums[5:];assert len(bs)==127
            types=Counter();pairs=0
            for block in bs:
                pts=[i for i in range(30) if block>>i&1]
                types[tuple(sorted(tag[i] for i in pts))]+=1
                for i,j in combinations(pts,2):
                    k=j*(j-1)//2+i;assert not pairs>>k&1;pairs|=1<<k
            assert types==expected and pairs==(1<<435)-1
            lines+=1
    m=[(int(n),int(a)) for n,a in re.findall(r'(\d+) graphs? : groupsize=(\d+)',histogram.read_text())]
    assert sum(n for n,_ in m)==lines==63739
    mass=sum(Fraction(n*24*6**10,a) for n,a in m)
    assert mass==12**6*72**4
    print(lines,'distinct incidence graphs; labeled orbit mass',mass)
if __name__=='__main__':
    check(*(Path(p) for p in sys.argv[1:]))

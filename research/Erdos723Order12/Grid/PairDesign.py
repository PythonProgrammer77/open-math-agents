"""Ordinary pair-shortening certificate forcing a two-design under sparsity below forty."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json,sys
from MarkedPairSparse import marked_words


def kraw(n,i,j):
    return sum((-1)**r*2**(j-r)*comb(i,r)*comb(n-i,j-r)
               for r in range(max(0,j-n+i),min(i,j)+1))


def create(n,h,d):
    from flint import fmpq_mat
    matrix=fmpq_mat([[kraw(n,3*r,j) for j in range(d+1)] for r in range(d+1)])
    values=fmpq_mat([[3**(2*d)*comb(h-r,d)] for r in range(d+1)])
    solution=matrix.solve(values);assert all(a[0].denominator==1 for a in solution.tolist())
    return [int(a[0]) for a in solution.tolist()]


def check(c):
    n,h,d=155,51,38
    assert len(c)==39 and c[-1]==1
    assert all(sum(z*kraw(n,3*r,j) for j,z in enumerate(c))==3**76*comb(h-r,d) for r in range(52))
    short=Counter();punct=Counter()
    for (s,o,p,wt),v in marked_words().items():
        if not (s or o or p):short[wt]+=v
        punct[wt-int(o!=0)-int(p!=0)]+=v
    assert punct[38]==0
    val=sum(comb(h-r,d)*short[3*r] for r in range(14))-sum(c[j]*punct[j] for j in range(38))
    assert val==2*109690952800
    assert 109690952800*comb(157,2)//comb(40,2)==1722147958960
    print('syndrome-one 2-design: lambda 109690952800, replication 438763811200, words 1722147958960')


if __name__=='__main__':
    path=Path(__file__).with_name('pair-design-certificate.json')
    if '--derive' in sys.argv:path.write_text(json.dumps(create(155,51,38),separators=(',',':'))+'\n')
    check(json.loads(path.read_text()))

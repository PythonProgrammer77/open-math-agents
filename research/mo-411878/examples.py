"""Independent first-hit check by counting surviving paths forward."""
from collections import Counter
from math import comb
from itertools import product

def kernel(a, b, n):
    if (a+b) % 2:
        return 0
    i, j = n + (a+b)//2, n + (a-b)//2
    return 0 if min(i, j) < 0 else comb(2*n, i)*comb(2*n, j)

def check(a, b, last):
    dirs = [(1,0), (-1,0), (0,1), (0,-1)]
    paths = Counter({(a,b):1})
    f = []
    for n in range(last+1):
        h = kernel(a,b,n) - sum(g*kernel(0,0,n-k) for k,g in enumerate(f))
        actual = paths.pop((0,0),0)
        if h != actual:
            raise ValueError((a,b,n,h,actual))
        f.append(h)
        if n < last:
            nxt = Counter()
            for (x,y),w in paths.items():
                for (i,j),(u,v) in product(dirs, repeat=2):
                    nxt[x+i-u,y+j-v] += w
            paths = nxt

for a,b in product(range(-4,5), repeat=2):
    check(a,b,10)
print('All 891 counts match for -4 <= a,b <= 4 and 0 <= n <= 10.')

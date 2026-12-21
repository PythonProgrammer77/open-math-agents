"""Count admissible signatures of thirteen rays and bound small radial fibers."""
from collections import Counter
from itertools import combinations_with_replacement
from math import ceil

TYPES = [s for s in combinations_with_replacement(range(13),3)
         if sum(s)==12 and len({n%3 for n in s})==1]


def fiber_bounds():
    bounds = Counter()
    def extend(index, remaining, minimum, poly):
        if not remaining:
            if minimum not in (18,24,27,30,33,36,39): return
            bounds[minimum] = max(bounds[minimum], sum(poly))
            return
        for i in range(index,len(TYPES)):
            weights = [12-n for n in TYPES[i]]
            cost = min(weights)
            if minimum+cost>39: continue
            shifted = [0]*40
            for w in weights:
                for j in range(40-w): shifted[j+w] += poly[j]
            extend(i,remaining-1,minimum+cost,shifted)
    extend(0,13,0,[1]+[0]*39)
    return dict(sorted(bounds.items()))


def sparse_branch():
    # All three line-shift inequalities include the positive pencil center.
    allowed = [(p,n) for p in range(13) for n in range(13-p)
               if (p-n)%3==0 and 2*p+n<=9 and p+2*n<=12]
    layer = {(0,0,0):1}
    for i in range(13):
        nxt = Counter()
        for (a,b,t),v in layer.items():
            for p,n in allowed:
                u = t + (p+2*n==12)
                if u<=1 and a+b+p+n<=39: nxt[a+p,b+n,u] += v
        layer = nxt
    counts = Counter()
    for (a,b,t),k in layer.items():
        if a+b==39 and (a+1)%3==1: counts[a+1] += k
    return sorted(counts)


if __name__=='__main__':
    forced = 746240+3*sum([720968,268662,212092,150352])
    print('positive-center incidences and maximum-center lower bound',forced,ceil(forced/157))
    print('unconditional radial lift bounds by reduced cost',fiber_bounds())
    print('positive counts passing the marked-ray inequalities under H',sparse_branch())

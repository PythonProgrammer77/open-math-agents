"""MO 324534. Exact determinant, existence, and polynomial-time orbit counts."""
from math import comb, gcd
from functools import lru_cache
from itertools import product
from collections import defaultdict


def determinant(w, v):
    """Cycle formula. Each vertex is visited once."""
    n = len(v)
    seen = set()
    result = 0
    for start in range(n):
        i, distance = start, {}
        total = 0
        while i not in seen:
            distance[i] = total
            seen.add(i)
            total += w-v[i]
            i = (i+w-v[i]) % n
        if i in distance:
            if result:
                return 0
            result, rem = divmod(total-distance[i], n)
            assert rem == 0
    return result


def possible(n,w):
    assert 2 <= w <= n
    return (n+w-1)//w <= n//(w-1)


@lru_cache(None)
def labelled(d,w):
    """Count length-d words with one cycle of winding one, even for w > d."""
    if d < w-1:
        return 0
    traces = [None]
    # Terms stored as (winding exponent, coefficient).
    for j in range(1,d+1):
        a = j*(w-1)
        traces.append([((a+i)//d, d*comb(j,i)) for i in range((-a)%d, j+1, d)])
    Q = [{0:1}]
    total = 0
    for a in range(1,d+1):
        acc = defaultdict(int)
        for j in range(1,a+1):
            for e, x in traces[j]:
                for f,y in Q[a-j].items():
                    acc[e+f] -= x*y
        assert all(z%a==0 for z in acc.values())
        Q.append({e:z//a for e,z in acc.items() if z})
        total -= (1 << (d-a))*sum(e*z for e,z in Q[-1].items() if e and a%e==0)
    return total


def orbits(n,w):
    """Burnside's lemma for rotation classes of length n."""
    assert 2 <= w <= n
    total = sum(labelled(gcd(n,k),w) for k in range(n))
    assert total%n == 0
    return total//n


def direct(w,v):
    """Independent check with the actual full block matrix and Bareiss elimination."""
    n = len(v)
    X = [i for i,bit in enumerate(v) if bit]
    r = len(X)
    rows = [[int((j-i)%n<w) for j in range(n)] + [int(x==i) for x in X]
            for i in range(n)]
    rows += [[int(j==(x+w-1)%n) for j in range(n)] + [int(x==y) for y in X]
             for x in X]
    sign = previous = 1
    for k in range(n+r-1):
        piv = next((i for i in range(k,n+r) if rows[i][k]),None)
        if piv is None:
            return 0
        if k != piv:
            rows[k],rows[piv] = rows[piv],rows[k]
            sign *= -1
        p = rows[k][k]
        for i in range(k+1,n+r):
            for j in range(k+1,n+r):
                rows[i][j] = (rows[i][j]*p-rows[i][k]*rows[k][j])//previous
        previous = p
    return sign*rows[-1][-1]


def test(stop=12):
    checks = matrices = 0
    for n in range(2,stop+1):
        counts = []
        for w in range(2,n+1):
            nlabel = norbit = 0
            for v in product([0,1],repeat=n):
                d = determinant(w,v)
                checks += 1
                if n <= 9:
                    assert d==direct(w,v), (w,v,d)
                    matrices += 1
                if d==1:
                    assert any(v)
                    nlabel += 1
                    norbit += all(v<=v[i:]+v[:i] for i in range(1,n))
            assert bool(nlabel)==possible(n,w)
            assert nlabel==labelled(n,w), (n,w,nlabel,labelled(n,w))
            assert norbit==orbits(n,w), (n,w,norbit,orbits(n,w))
            counts.append(norbit)
        print(n,counts,sum(counts))
    print('Verified',checks,'word and width pairs, including',matrices,'direct determinants.')


if __name__=='__main__':
    test()
    for n in [15,20,30,50,100]:
        print(n,'total',sum(orbits(n,w) for w in range(2,n+1)))

"""Direct bijection for MO 385374. Rows and columns are zero-based internally."""
from functools import lru_cache
from itertools import chain

@lru_cache(None)
def schedule(shape):
    """A fixed sequence of comparisons independent of the entries."""
    h = len(shape)
    return tuple(((i, a), (j, b))
                 for k in range(1, h-1)
                 for j in range(h-1, k, -1)
                 for b in range(shape[j])
                 for i in range(k-1, -1, -1)
                 for a in range(shape[i]-1, -1, -1))

def valid(t):
    return (sorted(chain.from_iterable(t)) == list(range(1, sum(map(len,t))+1))
            and all(r and all(a<b for a,b in zip(r,r[1:])) for r in t)
            and all(len(r)>=len(s) and all(a<b for a,b in zip(r,s))
                    for r,s in zip(t,t[1:])))

def phi(t, inverse=False):
    if not valid(t):
        raise ValueError('Expected a standard Young tableau')
    r = list(map(list,t))
    steps = schedule(tuple(map(len,r)))
    for (i,a),(j,b) in (reversed(steps) if inverse else steps):
        if abs(r[i][a]-r[j][b])==1:
            r[i][a],r[j][b] = r[j][b],r[i][a]
    return tuple(map(tuple,r))

def stats(t):
    n = sum(map(len,t))
    rows = [0]*(n+1)
    for i,r in enumerate(t):
        for v in r:
            rows[v] = i
    s = sum(n-i for i in range(1,n) if rows[i+1]>rows[i])
    natural = sum(n-i for i in range(1,n) if rows[i+1]<rows[i])
    return s,natural,sum(rows)

def tableaux(n):
    if n == 0:
        yield ()
        return
    for t in tableaux(n-1):
        for i,r in enumerate(t):
            if i==0 or len(r)<len(t[i-1]):
                yield t[:i]+(r+(n,),)+t[i+1:]
        yield t+((n,),)

if __name__=='__main__':
    total = 0
    for n in range(12):
        count = 0
        for t in tableaux(n):
            u = phi(t)
            assert valid(u) and phi(u,True)==t
            s,_,b = stats(t)
            assert stats(u)[1]+b==s
            if n==6 and t!=u and tuple(map(len,t))==(3,2,1):
                print('example',t,'->',u,stats(t),stats(u))
            count += 1
        print(n,count)
        total += count
    print('total',total)

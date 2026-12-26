"""Three independent integer computations for MathOverflow 453695."""
from math import comb, prod

def row_sums(d, N):
    table = []
    for n in range(N):
        table.append([sum(comb(j+p+d, p+1)*v
                          for p, v in enumerate(table[n-j-1]))
                      for j in range(n)]+[1])
    return [sum(row) for row in table]

def compositions(n):
    if not n:
        yield ()
    for a in range(1,n+1):
        for rest in compositions(n-a):
            yield (a,)+rest

def closed(d,n):
    return sum(prod(comb(r+s+d-2,s) for r,s in zip(c,c[1:]))
               for c in compositions(n))

def animals(N):
    # S(q) = sum_{k>=1} q^(k+1) / (1-q^k-q^(k+1)).
    s = [0]*(N+1)
    for k in range(1,N):
        u = [0]*(N+1)
        u[k+1] = 1
        for j in range(k+1,N+1):
            u[j] += u[j-k]+u[j-k-1]
            s[j] += u[j]
    # G(q) = q / ((1-q)(1-S(q))).
    g = [0]*(N+1)
    for j in range(1,N+1):
        g[j] = 1+sum(s[i]*g[j-i] for i in range(1,j+1))
    # q = x(1+q)^2, then apply Lagrange inversion.
    for n in range(1,N+1):
        v = sum(j*g[j]*comb(2*n,n-j) for j in range(1,n+1))
        assert v%n == 0
        yield v//n

if __name__ == '__main__':
    N = 100
    a,b = row_sums(1,N),row_sums(2,N)
    assert a==[comb(2*n,n)//(n+1) for n in range(1,N+1)]
    assert b==list(animals(N))
    assert b[:12]==[1,3,11,44,184,790,3450,15242,67895,304267,1369761,6188002]
    for n in range(1,16):
        assert a[n-1]==closed(1,n) and b[n-1]==closed(2,n)
    print('Verified both recurrences through size 100, composition sums through size 15.')
    print('First twelve A059715 terms:', b[:12])

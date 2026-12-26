"""Finite and infinite pinning on a square torus. The direct check uses NumPy."""
from math import pi, sin, log, sqrt, tanh, asinh, expm1, fsum, inf


def green(n):
    def term(k):
        s = sin(pi*k/n)
        return 1/(tanh(n*asinh(s))*s*sqrt(1+s*s))
    return (1-1/n**2)/12 + fsum(term(k) for k in range(1,n))/(4*n)


def secular(n, strength=inf):
    assert n>=3 and strength>0
    modes = [4*n*n*sin(pi*i/n)**2 for i in range(n)]
    d = [x+y for i,x in enumerate(modes) for j,y in enumerate(modes) if i or j]
    D = 1/strength + fsum(1/a for a in d)
    assert abs(D-(green(n)+1/strength)) < 1e-12
    lo,hi = 0,min(d)/4
    for _ in range(70):
        t = (lo+hi)/2
        if t*(1/strength + fsum(1/(a-t) for a in d)) < 1:
            lo = t
        else:
            hi = t
    assert -1e-13 <= 1-t*D <= 1/(12*D**2)+1e-13
    return t/(n*n)


def direct(n,strength):
    import numpy as np
    b = 2*np.eye(n)-np.roll(np.eye(n),1,axis=0)-np.roll(np.eye(n),-1,axis=0)
    L = np.kron(b,np.eye(n))+np.kron(np.eye(n),b)
    if strength == inf:
        L = L[1:,1:]
    else:
        L[0,0] += strength
    return np.linalg.eigvalsh(L)[0]


if __name__ == '__main__':
    C = 1/12+(0.5772156649015329+log(sqrt(2)/pi))/(2*pi)+fsum(
        1/(pi*j*expm1(2*pi*j)) for j in range(1,20))
    print("Green constant:",C)
    count = 0
    for n in range(3,17):
        for s in (.01,.2,1,10,inf):
            assert abs(secular(n,s)-direct(n,s)) < 2e-12
            count += 1
    print(count,"direct eigenvalue checks passed.")
    for n in [8,16,32,64,128,256]:
        print(n, "Green remainder",green(n)-log(n)/(2*pi),
              "N^2 times grounded eigenvalue", n*n*secular(n))

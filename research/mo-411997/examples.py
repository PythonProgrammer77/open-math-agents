"""Rational boxes. Return (exact count, leading coefficient, error bound)."""
from math import gcd, lcm, prod, comb, factorial, floor, ceil
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from functools import cache

@cache
def residues(w):
    D = lcm(*w)
    return Counter(sum(x*r for x,r in zip(w,v))
                   for v in product(*(range(D//x) for x in w)))

def formula(a,c,m):
    k=len(a)
    assert k>=2 and k==len(c) and all(a) and all(0<t<1 for t in c) and m>0
    p=k-1
    w=tuple(map(abs,a))
    D,g,W=lcm(*w),gcd(*w),sum(w)
    d=[floor(m*t) for t in c]
    A=sum(-x*t for x,t in zip(a,c) if x<0)
    B=sum(x*t for x,t in zip(a,c) if x>0)
    base=sum(-x*z for x,z in zip(a,d) if x<0)
    hist=residues(w)
    exact=terms=0
    main=Q(0)
    for h in range(ceil(-A),floor(B)+1):
        if h*m%g:
            continue
        for F in product([0,1],repeat=k):
            sign=(-1)**sum(F)
            r=h*m+base-sum(x*(z+1)*u for x,z,u in zip(w,d,F))
            theta=h+A-sum(x*t*u for x,t,u in zip(w,c,F))
            main+=sign*max(0,theta)**p
            for b,v in hist.items():
                q,rem=divmod(r-b,D)
                if rem==0:
                    terms+=v
                    if q>=0:
                        exact+=sign*v*comb(q+p,p)
    coeff=main*Q(g,factorial(p)*prod(w))
    M=Q(2*W,D)
    E=M+2*k
    bound=Q(terms*p,factorial(p))*E*(M+E)**(p-1)*m**(p-1)
    return exact,coeff,bound

def brute(a,c,m):
    return sum(sum(x*y for x,y in zip(a,v))%m==0 for v in
               product(*(range(floor(m*t)+1) for t in c)))

if __name__=='__main__':
    checks=0
    for a in [(1,1),(1,-1),(2,2),(-4,-2),(2,-3),(3,2,-1),
              (2,4,6),(-2,1,-2),(2,1,-1,1),(-1,-1,-1,-1)]:
        labels={}
        for b in [(Q(1,3),),(Q(1,2),),(Q(3,4),Q(2,5)),(Q(1,3),Q(2,3),Q(1,2))]:
            c=tuple(b[i%len(b)] for i in range(len(a)))
            for m in range(1,25):
                actual,lead,bound=formula(a,c,m)
                assert actual==brute(a,c,m)
                assert abs(actual-lead*m**(len(a)-1))<=bound
                assert lead==labels.setdefault((c,gcd(m,*a)),lead)
                assert lead>0 or actual in (1,2)
                checks+=1
    print(checks, 'systems passed')
    for m in (1000000,1000001):
        print(m,formula((2,2),(Q(1,3),Q(1,3)),m)[:2])

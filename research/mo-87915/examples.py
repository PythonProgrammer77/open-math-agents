"""Enumerate the normalized quadrilaterals and the orbits without markings."""
from math import gcd
from itertools import combinations
from fractions import Fraction

def visible(t,n):
    corners=[(0,0),(1,0),(t,n),(t+1,n)]
    return all(gcd(a-c,b-d)==1 for (a,b),(c,d) in combinations(corners,2))

def product(n):
    result=Fraction(n)
    r=n
    p=2
    while p*p<=r:
        if r%p==0:
            result*=Fraction(p-3,p)
            while r%p==0:
                r//=p
        p+=1
    if r>1:
        result*=Fraction(r-3,r)
    return result

def check(n):
    marked=[t for t in range(n) if visible(t,n)]
    assert len(marked)==product(n)
    if n==1:
        return
    unmarked=set()
    for t in marked:
        u=pow(t,-1,n)
        unmarked.add(min(t,(-t)%n,u,(-u)%n))
    fixed=sum((t*t+1)%n==0 for t in range(n))
    assert 4*len(unmarked)==len(marked)+fixed

if __name__=='__main__':
    for n in range(1,1002,2):
        check(n)
    print("501 odd areas checked, through 1001")

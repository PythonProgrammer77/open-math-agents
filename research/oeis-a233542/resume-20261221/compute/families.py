"""Deterministic, overlapping stress families. Recreate with Python 3.9+."""
from math import isqrt, factorial, prod, gcd
from collections import defaultdict
from random import Random
L,R=32769,3_000_000_000
cases=defaultdict(set)
def add(n,key):
    if L<=n<=R: cases[n].add(key)
def around(n,key):
    for t in [0,1,-1,2,-2,4,-4,8,-8,16,-16]: add(n+t,key)
primes=[p for p in range(2,isqrt(R)+1) if p<4 or (p%2 and all(p%d for d in range(3,isqrt(p)+1,2)))]
gen=Random(233542)
hcs=[]
def highly(v=1,d=1,i=0,a=32):
    hcs.append((v,d))
    for e in range(1,a+1):
        v*=primes[i]
        if v>R:break
        highly(v,d*(e+1),i+1,e)
highly()
best=0
for n,d in sorted(hcs):
    if d>best: best=d;add(n,'HC');around(n,'HCnear')
for i in range(2,14):
    around(factorial(i),'factorial')
    around(prod(primes[:i]),'primorial')
for p in primes:
    if p<=2000 or gen.randrange(85)==0:add(p*p,'primepow')
    n=p*p*p
    while n<=R:
        add(n,'primepow')
        if p<=13: around(n,'primepowNear')
        n*=p
# Probe both sides of dyadic endpoints subject to the lower cutoff.
for j in range(15,32):around(1<<j,'dyadic')
for r in [*range(181,401),*range(401,1000,7),*range(1000,5000,89),*range(5000,isqrt(R),1747)]:
    add(r*r,'square')
    around(r*r,'nearSquare')
    add(r*r+r,'nearSquare')
    add(r*r+2*r//3,'nearSquare')
# Simultaneous prescribed square / nonsquare pattern for small odd primes.
def crt(pattern):
    n,m=0,1
    for p,b in zip(primes[1:],pattern):
        n+=m*(((b-n)*pow(m,-1,p))%p)
        m*=p
    return n,m
for size,draws in ((5,3500),(6,1000),(7,60),(8,10)):
    for kind in ('square','avoid','force','mix'):
        for i in range(draws):
            residues=[]
            for j,p in enumerate(primes[1:1+size]):
                if kind=='square': b=gen.randrange(1,p)**2%p
                elif kind=='avoid': b=gen.choice([r for r in range(1,p) if pow(r,(p-1)//2,p)==p-1])
                elif kind=='force': b=((i+j+1)**2)%p
                else:b=gen.randrange(0,p)
                residues.append(b)
            n,m=crt(residues)
            n+=max(0,(L-n+m-1)//m)*m
            n+=gen.randrange(1+(i%5)**3)*m
            add(n,'CRT_'+kind)
# Force a smooth totient by setting n=k²+m with a 7-smooth m.
def smooth(v=1,j=0):
    if j==4:
        if v>=L-500 and v<3_000_000:
            for k in [1,2,3,5,8,13,21,34]:add(v+k*k,'smooth_m')
        return
    while v<3_000_000: smooth(v,j+1);v*=primes[j]
smooth()
# b jumps and small scales near previous extremizers.
for r in range(180,600):
    if r%((r*r+1).bit_length()-1)==0:
        for t in range(-24,25):add(r*r+t,'bjump')
for v in [32769,34889,36186,39977,41209,65536,131072,262144,524288,1048576]:
    for i in range(-100,101): add(v+i,'local')
for v in [630076,8250233,10553102,91895999,187435094,774468739]:around(v,'leastK')
for v in sorted(cases):print(v,','.join(sorted(cases[v])))

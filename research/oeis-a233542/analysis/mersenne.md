# A sparse family of exact witnesses for A233542

Using 40 published Mersenne primes, the construction below gives **11,463,996,416 distinct inputs $n>2^{262}$** for which the prescribed totient product minus one is prime. This is a finite family of widely separated inputs. The calculation uses the [GIMPS list](https://www.mersenne.org/primes/) as an external source of primality results. [GIMPS documents the independent Lucas–Lehmer confirmations of its entry with exponent 136,279,841](https://www.mersenne.org/primes/press/M136279841.html).

## Construction

Take any odd exponent $e\ge521$ such that $2^e-1$ is prime. Choose $d$ as the product of any subset of the five Fermat primes $3,5,17,257,65537$, allowing the empty product. These small primes can be verified by trial division through their square roots. Write $\varphi(d)=2^a$. Then $0\le a\le31$ and $d\le 2^{32}-1$.

Choose an integer $j$ in either of the two intervals

$$
 1\le j\le\left\lfloor\frac{e-93}4\right\rfloor,\qquad
 \left\lceil\frac{e+66}4\right\rceil\le j\le\left\lfloor\frac{e-30}2\right\rfloor.
$$

Set

$$
 t=2j,\qquad s=e+2-t-a,\qquad
 k=2^j,\qquad m=2^s d,\qquad n=2^t+2^s d .
$$

We have $s\ge1$. By coprimality of $d$ and $2$,

$$
 \varphi(k^2)\varphi(m)-1=2^{t-1}2^{s-1+a}-1=2^e-1.
$$

Thus $(k,m)$ gives the required witness. Moreover $k^2m=2^{e+2-a}d\ge2^{e+2}$, giving $n\ge2\sqrt{k^2m}\ge2^{(e+4)/2}>2^{262}$.

## Distinctness across all parameters

The first interval guarantees $s-t\ge64$ and the second guarantees $t-s\ge64$. The binary digits of $2^s d$ occupy positions between $s$ and $s+31$, including position $s$. The bit at position $t$ is separated from this block by at least 32 zero bits. There are no carries. Any two set bits inside the block have distance at most 31, so the division into two groups of bits is unique.

For $d>1$ the block has at least two set bits because $d$ is odd. The isolated bit determines $t$, and the other group determines $s$ and $d$. For $d=1$ there are exactly two set bits, and $s=e+2-t$ is odd while $t$ is even. Hence we can recover $t,s,d$ in every case. They determine $j=t/2$, $a$ from $\varphi(d)$, and $e=s+t+a-2$. Thus distinct parameter choices give distinct inputs.

## Reproducing the count

Each exponent gives 32 choices of $d$ and the two disjoint ranges for $j$. This Python calculation sums their sizes using the 40 exponents from 521 through 136,279,841 on the [GIMPS list](https://www.mersenne.org/primes/). It also verifies the small Fermat prime and product facts used in the construction.

~~~python
from math import isqrt, prod

fermat = [3, 5, 17, 257, 65537]
assert all(p % r != 0 for p in fermat for r in range(2, isqrt(p) + 1))
assert prod(fermat) == 2**32 - 1
assert prod(p - 1 for p in fermat) == 2**31

exponents = [
    521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941,
    11213, 19937, 21701, 23209, 44497, 86243, 110503, 132049,
    216091, 756839, 859433, 1257787, 1398269, 2976221, 3021377,
    6972593, 13466917, 20996011, 24036583, 25964951, 30402457,
    32582657, 37156667, 42643801, 43112609, 57885161, 74207281,
    77232917, 82589933, 136279841,
]
assert len(set(exponents)) == 40

def count(e):
    low_count = (e - 93) // 4
    high_count = (e - 30) // 2 - (e + 69) // 4 + 1
    return 32 * (low_count + high_count)

assert sum(map(count, exponents)) == 11_463_996_416
~~~

"""Independently reproduce both Lean witness tables and the factorial constants."""
from pathlib import Path
from math import factorial, isqrt
from re import search

ROOT = Path(__file__).resolve().parent
N = 100_001
phi = list(range(N))
smallest = [0] * N
primes = []
for p in range(2, N):
    if phi[p] != p:
        continue
    primes.append(p)
    for j in range(p, N, p):
        phi[j] -= phi[j] // p
        if not smallest[j]:
            smallest[j] = p

def prime(x):
    if x < N:
        return x >= 2 and smallest[x] == x
    for p in primes:
        if p*p > x:
            return True
        if x % p == 0:
            return False
    raise ValueError(x)

values = []
for n in range(N):
    divisor = smallest[n] if smallest[n] != n else 0
    k = 0
    if n > 5:
        possible = ((phi[t*t] * phi[n-t*t] - 1, t)
                    for t in range(1, isqrt(n-1) + 1))
        # Choose the least successful prime value, breaking ties by k.
        result, k = next((q,t) for q,t in sorted(possible) if prime(q))
        assert result < (2701 if n <= 32768 else 6401)**2
    assert phi[n] < 2**17 and divisor < 512 and k < 512
    values.append(phi[n] + (divisor << 17) + (k << 26))

def tree(a, b, rows):
    if b == a+1:
        return hex(sum(v << (35*j) for j,v in enumerate(rows[512*a:512*b])))
    mid = (a+b)//2
    return f'(if i < {mid} then {tree(a,mid,rows)} else {tree(mid,b,rows)})'

step = ROOT.parent / 'proofs' / 'oeis-a233542.R2.H1.lean'
for count, size, table, wheel in [
    (100001, 6400, ROOT/'Entries.lean', ROOT/'Trial.lean'),
    (32769, 2700, step, step)
]:
    expected = tree(0, (count+511)//512, values[:count])
    assert search(r"def words .*? :=\n  (.*)\n", table.read_text())[1] == expected
    assert search(r"def wheel .*? := (.*)\n", wheel.read_text())[1] == hex(factorial(size))
    print(f'Matched every row through {count-1} and {size}!.')

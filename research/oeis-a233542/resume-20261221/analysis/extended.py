"""Additional input count from the fixed q and 300 rows of exact.py."""
from exact import table, verify
from math import isqrt

def trial_primes(limit):
    prime = bytearray([1]) * (limit+1)
    prime[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            length = 1 + (limit - p*p)//p
            prime[p*p::p] = bytes(length)
    return [p for p in range(2, limit+1) if prime[p]]

def count():
    rows = table()
    primes = trial_primes(isqrt((1971 << 30) + 1))
    def prime(n):
        for p in primes:
            if p*p > n:
                return True
            if n % p == 0:
                return False
        return True

    coeff = [1]+[0]*3080
    chosen = 0
    for u, choices in rows.items():
        exponents = choices + tuple(r for r in range(11,31) if prime((u << r) + 1))
        chosen += len(exponents)
        next_coeff = [0]*3081
        for r in exponents:
            for i in range(r,3081):
                next_coeff[i] += coeff[i-r]
        coeff = next_coeff
    odd = sum(coeff)
    restricted = sum(c*(1+min(271,(3081-b)//2)) for b,c in enumerate(coeff))
    all_inputs = sum(c*(1+(3081-b)//2+(b % 2)) for b,c in enumerate(coeff))
    print('r limit', 30, 'total exponent choices', chosen)
    for name,val in [('k = 1',odd), ('j up to 271',restricted), ('all',all_inputs)]:
        print(name, val.bit_length()-1, val)
    assert chosen == 1921 and restricted > 2**784
    return all_inputs

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    verify()
    count()

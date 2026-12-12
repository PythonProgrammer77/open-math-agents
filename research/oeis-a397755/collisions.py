"""Exact finite suffix sharing for the prescribed greedy walk."""
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path
import json, sys

limit = int(sys.argv[1])
cap = max(100_000, limit * 10)
prime = bytearray(b'\1') * (cap + 1)
prime[:2] = b'\0\0'
for divisor in range(2, isqrt(cap) + 1):
    if prime[divisor]:
        count = (cap - divisor*divisor) // divisor + 1
        prime[divisor*divisor::divisor] = bytes(count)
primes = [p for p in range(3, cap, 2) if prime[p]]
entries = {}
suffix_counts = Counter()
best_fraction = []
unmatched = []
longest = (0,)
first_merge = []
sample = []
expected = {int(l.split()[0]): int(l.split()[1]) for l in Path(__file__).with_name('bfile').read_text().splitlines() if l and l[0].isdigit()}

def walk(n):
    U = set()
    x, d = 2*n-1, 2
    out = []
    while d:
        for i, p in enumerate(primes):
            if d+p > cap: raise ValueError(('sieve', n, d, p))
            if i not in U and not prime[d+p]: break
        else: raise ValueError(('exhausted',n))
        U.add(i)
        out.append((x,d,p))
        x,d = d+p,abs(d+p-x)
    return out

for n in range(1,limit+1):
    path = walk(n)
    if n in expected:
        assert expected[n] == 1+2*len(path), (n,len(path),expected[n])
    suffix = 0
    shared = 0
    previous = None
    for length, (x,d,p) in enumerate(reversed(path),1):
        key = (x,d,p,suffix)
        entry = entries.get(key)
        if entry is None:
            suffix = len(entries)+1
            entries[key] = (suffix,n)
        else:
            suffix, previous = entry
            shared = length
    suffix_counts.update({k: int(shared>=k) for k in (1,2,3,4,6,10,20)})
    if shared:
        best_fraction.append(shared / len(path))
        first_merge.append(len(path)-shared)
        if shared>longest[0]: longest=(shared,n,previous,len(path))
        if n>10 and len(path)-shared<=3 and len(sample)<15:
            sample.append((n,previous,len(path)-shared,shared))
    elif len(unmatched)<50: unmatched.append(n)
print(json.dumps(dict(limit=limit,unique_suffixes=len(entries),rows_with_at_least_n_shared=dict(suffix_counts),unmatched_examples=unmatched,longest=longest,early_examples=sample,share_half=sum(f>=.5 for f in best_fraction),merge_in_first_ten=sum(i<=10 for i in first_merge)),indent=2))

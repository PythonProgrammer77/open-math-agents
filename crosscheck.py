from itertools import combinations_with_replacement
from collections import Counter
from math import comb
from pathlib import Path
from random import Random
import subprocess

work = Path(__file__).resolve().parent
binary = work / "verify_rats"

def step(s):
    return ''.join(sorted(str(int(s) + int(s[::-1])))).lstrip('0')

def ordered(limit):
    for length in range(1, limit + 1):
        for digits in combinations_with_replacement('123456789', length):
            yield ''.join(digits)

rng = Random(164338)
samples = list(ordered(9))
for _ in range(10000):
    digits = rng.choices('123456789', k=rng.randint(10, 125))
    samples.append(''.join(sorted(digits)))
for digit in '123456789':
    for k in range(1, 125):
        samples.append(''.join(sorted(digit*k + '19')))
encoded = subprocess.run([str(binary), '--step'], input='\n'.join(samples) + '\n',
                         text=True, capture_output=True, check=True).stdout.splitlines()
assert len(encoded) == len(samples)
for s, t in zip(samples, encoded):
    assert step(s) == t, (s, t, step(s))

x = '12334444'
classified = {}
for _ in range(161):
    classified[x] = 'creeper'
    x = step(x)
totals = Counter()
for s in ordered(9):
    x, path = s, set()
    while x not in classified and x not in path:
        path.add(x)
        x = step(x)
    outcome = classified.get(x, 'cycle')
    for z in path:
        classified[z] = outcome
    totals[outcome] += 1
assert sum(totals.values()) == comb(18, 9)-1
expected = subprocess.check_output([str(binary), '9'], text=True).splitlines()[-1]
assert f"reach_creeper={totals['creeper']} reach_cycle={totals['cycle']} " in expected
print(f'{len(samples)} optimized transitions agree with independent integer reversal/addition and digit sorting.')
print(f"Independent orbit classification through nine sorted digits: {dict(totals)}.")

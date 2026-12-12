"""Independent scalar check. No parity jump or window-file input."""
import sys
limit = int(sys.argv[1])
p = 1
bounds = []
for t in range(1, limit + 1):
    p *= 5
    q = 1 << (p.bit_length() - 1)
    bounds.append(3 * t * p // (5 * (p - q)))
budgets = [0] * (max(bounds) + 1)
for t, bound in enumerate(bounds, 1):
    budgets[bound] = t
for i in reversed(range(len(budgets) - 1)):
    budgets[i] = max(budgets[i], budgets[i + 1])
tested = 0
for start in range(3, len(budgets), 2):
    if not start % 3 or not start % 5:
        continue
    tested += 1
    x = start
    for period in range(1, budgets[start] + 1):
        y = 5 * x - 3
        x = y // (y & -y)
        if x == start:
            raise RuntimeError((start, period))
        if x < start:
            break
print('scalar scan complete; period', limit, 'minimum bound', max(bounds), 'candidates', tested)

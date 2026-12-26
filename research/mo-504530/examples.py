"""One-pass card trick. Cards 1..n, internal list indices start at 0."""
from itertools import combinations
from random import Random


def scan(n, cards, last):
    present = set(cards)
    best = 0
    peak = 0
    score = 0
    for c in range(1,n+1):
        score += 1 if c in present else -1
        if score > best or (last and score == best):
            peak = c
            best = score
    return peak


def assistant(n, row):
    """Return the zero-based position to turn down in the original row."""
    if not (len(row)*2 > n and len(set(row)) == len(row)
            and all(1 <= c <= n for c in row)):
        raise ValueError("Use distinct cards from 1..n, with more than half chosen.")
    return row.index(scan(n, row, last=False))


def magician(n, visible):
    """Receive only the visible cards in any order. Return a card label."""
    return 1 + scan(n, visible, last=True)


def check(n, row):
    i = assistant(n, row)
    answer = magician(n,row[:i]+row[i+1:])
    assert answer == row[i]
    return i+1, answer


if __name__ == "__main__":
    count = 0
    for n in range(1,18):
        for m in range(n//2+1,n+1):
            for subset in combinations(range(1,n+1),m):
                check(n,subset)
                count += 1
    print("Majority subsets checked:",count)
    rng = Random(504530)
    for _ in range(10000):
        row = rng.sample(range(1,53),27)
        check(52,row)
    print("Checked 10000 shuffled 27-card deals. Final example:")
    print(row)
    print("Position from left (starting at 1), card number:",check(52,row))

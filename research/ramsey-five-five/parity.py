"""Find necessary parity constraints on a Seidel cut from coherent eight-sets."""

from itertools import combinations
from pathlib import Path
import sys


def decode(text):
    n = ord(text[0]) - 63
    rows = [0] * n
    bits = (ord(ch) - 63 for ch in text[1:])
    stream = (value >> shift & 1 for value in bits for shift in reversed(range(6)))
    for j in range(n):
        for i in range(j):
            if next(stream):
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return rows


def subsets_of_clique(rows, available, size, chosen):
    if size == 0:
        yield chosen
        return
    while available.bit_count() >= size:
        bit = available & -available
        available ^= bit
        i = bit.bit_length() - 1
        yield from subsets_of_clique(rows, available & rows[i], size - 1, chosen | bit)


def balanced_eights(rows):
    n = len(rows)
    universe = (1 << n) - 1
    result = []
    for root in range(n):
        later = universe & -(1 << (root + 1))
        for color in (0, 1):
            triangle = [
                row ^ rows[root] ^ (-(rows[root] >> v & 1)) ^ (color - 1)
                for v, row in enumerate(rows)
            ]
            for group in subsets_of_clique(triangle, later, 7, 0):
                pattern = (rows[root] ^ -color) & group
                if pattern.bit_count() == 4:
                    result.append(group | (1 << root))
    return result


def rank(vectors):
    basis = {}
    for value in vectors:
        while value:
            top = value.bit_length()
            if top not in basis:
                basis[top] = value
                break
            value ^= basis[top]
    return len(basis)


if __name__ == "__main__":
    for record in Path(sys.argv[1]).read_text().splitlines():
        graph = decode(record)
        blocks = balanced_eights(graph)
        print(f"{len(blocks)} balanced eight-sets, rank {rank(blocks)}")
        for k in range(1, int(sys.argv[2])+1):
            histogram = {}
            for missing in combinations(range(len(graph)), k):
                exc = sum(1 << i for i in missing)
                nullity = len(graph) - k - rank(row for row in blocks if not row & exc)
                histogram[nullity] = histogram.get(nullity, 0) + 1
            print(f"{k} deleted, nullity counts {histogram}")

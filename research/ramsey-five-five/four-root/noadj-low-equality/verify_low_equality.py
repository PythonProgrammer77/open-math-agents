"""Build all CNFs for the independent-heavy 20-vertex equality link and replay their proofs."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import subprocess

HERE = Path(__file__).resolve().parent

class CNF:
    def __init__(self):
        self.nvars = 1
        self.clauses = [(1,)]

    def var(self):
        self.nvars += 1
        return self.nvars

    def add(self, *lits):
        if 1 not in lits:
            self.clauses.append(tuple(k for k in lits if k != -1))

    def thresholds(self, wires, upto):
        before = [1] + [-1] * upto
        for i, bit in enumerate(wires, 1):
            after = [1]
            for k in range(1, min(i, upto) + 1):
                a, b = before[k], before[k - 1]
                out = self.var()
                self.add(-a, out)
                self.add(-b, -bit, out)
                self.add(-out, a, b)
                self.add(-out, a, bit)
                after.append(out)
            before = after + [-1] * (upto + 1 - len(after))
        return before

    def bounds(self, wires, lo, hi):
        fixed = wires.count(1)
        free = [v for v in wires if abs(v) != 1]
        lo, hi = max(0, lo - fixed), min(len(free), hi - fixed)
        if lo > hi:
            self.add()
            return
        levels = self.thresholds(free, hi + 1)
        if lo:
            self.add(levels[lo])
        if hi < len(free):
            self.add(-levels[hi + 1])

    def both(self, a, b):
        if -1 in (a, b):
            return -1
        if a == 1:
            return b
        if b == 1:
            return a
        v = self.var()
        self.add(-v, a)
        self.add(-v, b)
        self.add(v, -a, -b)
        return v

    def lex(self, left, right):
        equal = 1
        for a, b in zip(left, right):
            self.add(-equal, -a, b)
            nxt = self.var()
            self.add(-equal, -a, -b, nxt)
            self.add(-equal, a, b, nxt)
            equal = nxt

    def save(self, path):
        with path.open('w') as f:
            print('p cnf', self.nvars, len(self.clauses), file=f)
            for clause in self.clauses:
                print(*clause, 0, file=f)

def decode(data):
    n = data[0] - 63
    g = [set() for _ in range(n)]
    for v in range(n):
        for u in range(v):
            p = v * (v - 1) // 2 + u
            if (data[1 + p // 6] - 63) & (32 >> (p % 6)):
                g[u].add(v)
                g[v].add(u)
    return g

def automorphisms(g, perm=()):
    x = len(perm)
    if x == len(g):
        yield perm
        return
    for y in range(len(g)):
        if y not in perm and len(g[x]) == len(g[y]) and all((j in g[x]) == (v in g[y]) for j, v in enumerate(perm)):
            yield from automorphisms(g, perm + (y,))

def build(core, target=96):
    f = CNF()
    c = len(core)
    q = range(4)
    s = range(4, 20)
    link = range(4, 4 + c)
    e = {}
    for u, v in combinations(range(20), 2):
        if v < 4:
            bit = -1
        elif u == 0:
            bit = 1 if v in link else -1
        elif u in link and v in link:
            bit = 1 if v - 4 in core[u - 4] else -1
        else:
            bit = f.var()
        e[u, v] = e[v, u] = bit

    for size, sign in ((4, -1), (5, 1)):
        for seq in combinations(range(20), size):
            f.add(*(sign * e[u, v] for u, v in combinations(seq, 2)))
    for u in s:
        f.bounds([e[u, v] for v in range(20) if v != u], 9, 9)
        for omit in q:
            f.add(*(e[u, v] for v in q if v != omit))
    for v in range(1, 4):
        f.bounds([e[v, u] for u in s], 10, c)
        if c == 12 and target == 96:
            f.add(*(-e[v, u] for u in link))
    total = 2 * target - 144
    f.bounds([e[v, u] for v in q for u in s], total, total)
    if target == 95:
        full_rows = [f.both(f.both(e[0, w], e[1, w]), f.both(e[2, w], e[3, w])) for w in s]
        f.bounds(full_rows, 0, 2)

    for group in (range(1, 4), range(4 + c, 20)):
        for u, v in zip(group, list(group)[1:]):
            f.lex([e[u, w] for w in link], [e[v, w] for w in link])
    leading = [e[1, w] for w in link]
    for perm in automorphisms(core):
        moved = [leading[j] for j in perm]
        if moved != leading:
            f.lex(leading, moved)

    # A neighbor of a vertex of degree d in its triangle-free link has at most
    # eight nonneighbors there, since those form a (3,4)-graph. It has at most
    # four neighbors there, which form an independent set.
    for v in range(1, 4):
        deg = f.thresholds([e[v, z] for z in s], 13)
        for w in s:
            common = [f.both(e[v, z], e[w, z]) for z in range(20) if z != v and z != w]
            shared = f.thresholds(common, 5)
            f.add(-e[v, w], -shared[5])
            for d in range(10, c + 1):
                f.add(-e[v, w], -deg[d], shared[d-9])
    return f

def digest(data):
    return sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--catalog', type=Path, required=True)
    p.add_argument('--target', type=int, choices=(95, 96), default=96)
    p.add_argument('--checker', type=Path, required=True)
    p.add_argument('--build-proofs', type=Path, help='optional path to CaDiCaL when regenerating the proof archive')
    args = p.parse_args()
    manifest_path = HERE / ('manifest.json' if args.target == 96 else 'manifest-95.json')
    manifest = json.loads(manifest_path.read_text()) if not args.build_proofs else {'catalog': {}, 'cases': {}}
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        cnf = tmp / 'case.cnf'
        proof = tmp / 'case.drat'
        for c in (13, 12):
            raw = (args.catalog / f'r35_{c}.g6').read_bytes()
            if args.build_proofs:
                manifest['catalog'][str(c)] = digest(raw)
            else:
                assert digest(raw) == manifest['catalog'][str(c)]
            rows = raw.splitlines()
            assert len(rows) == {13: 1, 12: 12}[c]
            for idx, row in enumerate(rows, 1):
                tag = ('' if args.target == 96 else '95-') + f'{c}-{idx}'
                f = build(decode(row), args.target)
                f.save(cnf)
                path = HERE / 'proofs' / (tag + '.drat.gz')
                if args.build_proofs:
                    run = subprocess.run([str(args.build_proofs.resolve()), '-q', str(cnf), str(proof)], capture_output=True)
                    assert run.returncode == 20, (tag, run.returncode)
                    path.write_bytes(gzip.compress(proof.read_bytes(), mtime=0))
                    manifest['cases'][tag] = [digest(cnf.read_bytes()), digest(proof.read_bytes())]
                else:
                    proof.write_bytes(gzip.decompress(path.read_bytes()))
                assert [digest(cnf.read_bytes()), digest(proof.read_bytes())] == manifest['cases'][tag]
                run = subprocess.run([str(args.checker.resolve()), str(cnf), str(proof)], capture_output=True)
                assert run.returncode == 0 and b's VERIFIED' in run.stdout, (tag, run.returncode)
                print(f'{tag} VERIFIED, {f.nvars} variables, {len(f.clauses)} clauses', flush=True)
        assert len(manifest['cases']) == 13
        if args.build_proofs:
            manifest_path.write_text(json.dumps(manifest, indent=2)+'\n')
        print('All 13 marked donor cases verified.')
if __name__ == '__main__':
    main()

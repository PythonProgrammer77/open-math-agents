"""Sequential thresholds and lex ordering for exceptional-core CNFs."""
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

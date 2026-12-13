"""Count separately colored triangle deficits using distinct high-degree neighbors."""
from collections import Counter
from pathlib import Path


def maximum_roots(n22, n23, distinct):
    supply = 2 * n22 + 4 * n23
    if distinct and n22 < 2:
        return 4 * n23
    return supply


def run(folder):
    counts = {}
    out = ['n19 n20 n21 n22 n23 red_edges total_deficit red_deficits']
    for use19, distinct in ((False, False), (True, False), (False, True), (True, True)):
        stages = Counter()
        for line in (folder / 'histogram-frontier.tsv').read_text().splitlines()[1:]:
            *values, allowed, status = line.split()
            if status != 'OPEN':
                continue
            n19, n20, n21, n22, n23, m, slack = map(int, values)
            red_min = n20 + use19 * n19 - maximum_roots(n22, n23, distinct)
            blue_min = n22 + use19 * n23 - maximum_roots(n20, n19, distinct)
            red = [v for v in map(int, allowed.split(',')) if red_min <= v <= slack - blue_min]
            if red:
                stages[n19 + n23] += 1
                if use19 and distinct:
                    out.append(' '.join(values + [','.join(map(str, red))]))
        counts[use19, distinct] = sum(stages.values())
        print('include degree 19', use19, 'enforce distinct receivers', distinct,
              'survivors', sum(stages.values()), 'by far count', sorted(stages.items()))
    assert counts == {(False,False):363, (True,False):350, (False,True):357, (True,True):343}
    (folder / 'receiver-survivors.tsv').write_text('\n'.join(out)+'\n')


if __name__ == '__main__':
    run(Path(__file__).resolve().parent)

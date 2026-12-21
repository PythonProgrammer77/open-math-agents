"""Rebuild the signed 25-point trace, then find or check separately colored exterior pencils."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def complete_trace(skeleton):
    blocks = [frozenset(b) for b in skeleton['blocks']]
    classes = skeleton['classes']
    positives = set(range(13))
    negatives = set(range(13, 25))
    assert len(classes) == 12
    assert all(0 <= p < 12 for b in blocks for p in b)
    for i, group in enumerate(classes):
        assert len(group) == len(set(group)) == 4
        assert Counter(p for j in group for p in blocks[j]) == Counter(set(range(12)) - {i})
    lines = [frozenset({12, i, 13+i}) for i in range(12)]
    for j, b in enumerate(blocks):
        ns = {i+13 for i, group in enumerate(classes) if j in group}
        assert len(b) == len(ns)+1
        lines.append(b | ns)
    for p, q in combinations(sorted(negatives), 2):
        joint = sum(p in L and q in L for L in lines)
        assert joint <= 1
        if joint == 0:
            lines.append(frozenset({p, q}))
    for p in sorted(positives):
        missing = 13-sum(p in L for L in lines)
        assert missing >= 0
        lines.extend([frozenset({p})]*missing)
    assert len(lines) == 157
    assert Counter(p for L in lines for p in L) == Counter({p:13 for p in range(25)})
    assert Counter(e for L in lines for e in combinations(sorted(L), 2)) == Counter(combinations(range(25), 2))
    assert Counter(len(L & positives)-len(L & negatives) for L in lines) == {1:109,-2:48}
    return lines


def check_coloring(lines, root, colors):
    B = lines[root]
    k = 13-len(B)
    assert len(colors) == k
    eligible = {j for j, L in enumerate(lines) if L.isdisjoint(B)}
    assert Counter(j for color in colors for j in color) == Counter(eligible)
    for color in colors:
        assert len(color) == 12
        assert Counter(p for j in [root,*color] for p in lines[j]) == Counter(range(25))


def color(lines, root, budget):
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    B = lines[root]
    k = 13-len(B)
    nontrivial = [j for j,L in enumerate(lines) if len(L)>1 and L.isdisjoint(B)]
    singleton = [j for j,L in enumerate(lines) if len(L)==1 and L.isdisjoint(B)]
    pool = IDPool()
    v = {(j,c):pool.id((j,c)) for j in nontrivial for c in range(k)}
    with Solver(name='cadical195') as sat:
        for j in nontrivial:
            sat.append_formula(CardEnc.equals([v[j,c] for c in range(k)],1,vpool=pool,encoding=EncType.seqcounter))
        for c in range(k):
            for p in set(range(25))-B:
                row = [v[j,c] for j in nontrivial if p in lines[j]]
                sat.append_formula(CardEnc.atmost(row,1,vpool=pool,encoding=EncType.pairwise))
            masks = [v[j,c] for j in nontrivial if min(lines[j])>=13]
            sat.append_formula(CardEnc.equals(masks,4-int(min(B)>=13),vpool=pool,encoding=EncType.seqcounter))
        pivot = min(set(range(13,25))-B)
        incident = [j for j in nontrivial if pivot in lines[j]]
        assert len(incident) == k
        for c,j in enumerate(incident): sat.add_clause([v[j,c]])
        sat.conf_budget(budget)
        ok = sat.solve_limited()
        if ok is not True: return ('infeasible' if ok is False else 'budget'),None
        assignment = set(sat.get_model())
    colors = [[j for j in nontrivial if v[j,c] in assignment] for c in range(k)]
    for p in set(range(13))-B:
        copies = [j for j in singleton if p in lines[j]]
        empty = [c for c in range(k) if all(p not in lines[j] for j in colors[c])]
        assert len(copies) == len(empty)
        for c, j in zip(empty, copies): colors[c].append(j)
    check_coloring(lines, root, colors)
    return 'verified', colors


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--skeleton',type=Path,default=HERE/'balanced-skeleton.json')
    parser.add_argument('--certificate',type=Path)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--budget',type=int,default=10000)
    parser.add_argument('roots',type=int,nargs='*')
    args = parser.parse_args()
    lines = complete_trace(json.loads(args.skeleton.read_text()))
    print('trace sizes',sorted(Counter(map(len,lines)).items()),flush=True)
    if args.check:
        entries = json.loads(args.certificate.read_text())
        for root, colors in entries.items(): check_coloring(lines,int(root),colors)
        print('independently checked root resolutions',len(entries))
    elif args.roots:
        entries = json.loads(args.certificate.read_text()) if args.certificate.exists() else {}
        for root in args.roots:
            if str(root) in entries: continue
            status, colors = color(lines,root,args.budget)
            print(root,status,flush=True)
            if colors is not None:
                entries[str(root)] = colors
                args.certificate.write_text(json.dumps(entries,separators=(',',':'))+'\n')

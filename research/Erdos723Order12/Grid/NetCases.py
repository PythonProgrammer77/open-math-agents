"""Verify the full Boolean closure, ternary probes and line counts of four labeled nets."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json

from NetComplement import block_form
from NetOverlay import AFF, BLOCKS, ONE, ZERO, binkernel, binary_span, forms, masks
from NetOverlay import neg, norm, relation, short_sources, signs, ternary_basis, ternary_reduce
from NetTransversal import count_halves, labeled_rows

def check(basis, seeds, name, directory, extra=None):
    rows, targets = labeled_rows(basis)
    flags = []
    generators = []
    for j, direction in enumerate(zip(*rows)):
        blocks = []
        for label in sorted(set(direction)):
            cells = sum(1<<i for i,v in enumerate(direction) if v == label)
            center = 1<<(144+j)
            residue = targets[label]%3
            generators.append((cells | (center if residue==1 else 0), center if residue==2 else 0))
            blocks.append(cells)
        flags.extend(blocks[1:])
    assert len(binkernel(flags+[AFF])) == 6
    widths = Counter(relation(z) for z in binary_span(basis))
    assert min(widths.keys()-{0}) >= 5
    two = set()
    for j, blocks in enumerate(BLOCKS):
        for p,q in combinations(blocks,2):
            w = (p|q,1<<(144+j))
            two.update((w,neg(w)))
    for z in binary_span(basis)[1:]:
        columns = [signs(j,m) for j,m in enumerate(masks(z))]
        assert all(w == ZERO or norm(w)>=40 or w in two for w in forms([ONE]+columns))
    joint = ternary_basis(generators)
    hits = Counter(norm(w) for w in seeds if ternary_reduce(w,joint) == ZERO)
    def save(tag, rs, t):
        if directory:
            directory.mkdir(parents=True,exist_ok=True)
            (directory/(tag+'.dat')).write_text(str(len(t))+'\n'+' '.join(map(str,t))+'\n'+
                      '\n'.join(' '.join(map(str,row)) for row in rs)+'\n')
    save(name,rows,targets)
    if extra:
        extended = [r+(len(targets)+next(j for j,l in enumerate(extra) if l>>i&1),)
                    for i,r in enumerate(rows)]
        save(name+'-eight',extended,targets+[1]*12)
    return block_form(basis),len(joint),dict(hits),count_halves(rows,targets)[0]

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--export',type=Path)
    args=parser.parse_args()
    root=Path(__file__).resolve().parent
    seeds=short_sources()
    tests=json.loads((root/'seven-quadratic-profiles.json').read_text())
    expected={(0,0):54,(0,64):56,(2,-32):54}
    for obj in tests:
        b=[int(z,16) for z in obj['bases']]
        tag=tuple(obj['type'])
        outcome=check(b,seeds,'quadratic-'+str(tag[0])+'-'+str(tag[1]),args.export)
        shape,rank,hits,lines=outcome
        assert shape[1:3] == tag and rank == expected[tag] and not hits and lines == 0
        print(tag,outcome)
    w=json.loads((root/'balanced-eighth.json').read_text())
    answer=check([int(z,16) for z in w['bases']],seeds,'balanced',args.export,
                 [int(z,16) for z in w['cover']])
    assert answer[1:] == (50,{36:9,37:6},12)
    print('Balanced eighth',answer)

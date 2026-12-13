"""Join all certified regular exclusions by immutable population record, including overlaps."""
from collections import Counter
from hashlib import sha256
from fractions import Fraction
from pathlib import Path
import argparse
import json
import lzma


def census(base, fusion, exterior, inner, ledger):
    manifest = json.loads((exterior / 'manifest.json').read_text())
    source = base / 'regular.tsv'
    assert sha256(source.read_bytes()).hexdigest() == manifest['regular_sha256']
    rows = [list(map(int, row.split())) for row in source.read_text().splitlines()[1:]]
    intervals = (base / 'propagation.tsv').read_text().splitlines()[1:]
    matrices = lzma.open(inner, 'rt').read().splitlines()
    exterior_ids = set(manifest['dual_ids'])
    joint_ids=set(manifest.get("joint_additional_ids", ()))
    joint_seen=set()
    for d in (20,22):
        path=exterior/f"joint-core-{d}.tsv"
        if path.exists():
            for line in path.read_text().splitlines():
                number,deg,status,*_=line.split()
                assert int(deg)==d and rows[int(number)-1][0]==d
                if status=="EXCLUDED":joint_seen.add(int(number))
    assert joint_ids<=joint_seen
    secondary = (exterior / 'secondary-budget.tsv').read_text().splitlines()[1:]
    fusion_ids = {int(row.split()[0]) for row in fusion.read_text().splitlines() if ' certified exclusion ' in row}
    assert len(fusion_ids) == 14 and len(rows) == len(intervals) == len(matrices) == len(secondary) == 13867
    load_rows=lzma.open(fusion.parent/'triple-load-all.tsv.xz','rt').read().splitlines()
    assert len(load_rows)==len(rows)
    load_ids=set()
    for i,row in enumerate(load_rows,1):
        index,d,result,weight,*_=row.split();assert int(index)==i and rows[i-1][0]==int(d)
        cut=weight=='NONE' or Fraction(weight)<Fraction(3,67)
        assert cut==(result=='EXCLUDED')
        if cut:load_ids.add(i)
    assert len(load_ids)==220
    counts, degrees, sec = Counter(), Counter(), set()
    with ledger.open('w') as output:
        print('id d t0 t1 t2 t3 c01 c02 c03 c12 c13 c23 interval shared_matrix fused exterior secondary joint_secondary triple_load excluded',file=output)
        for i, (record, interval, matrix, bound) in enumerate(zip(rows, intervals, matrices, secondary), 1):
            exact = list(map(int, interval.split()))
            assert exact[:-1] == record
            number, d, status, *_ = matrix.split()
            assert (int(number), int(d)) == (i,record[0]) and status in ('UNSAT','WITNESS')
            num,sd,a,b,result = bound.split()
            assert (int(num),int(sd)) == (i,record[0]) and int(b)>0
            cut = a == "NONE" or 67 * int(a) < 3 * int(b)
            assert cut == (result == "EXCLUDED")
            if cut: sec.add(i)
            flags = (exact[-1]<0, status=='UNSAT', i in fusion_ids, i in exterior_ids, i in sec, i in joint_ids, i in load_ids)
            counts[record[0],flags] += 1
            degrees[record[0]] += 1
            print(i,*record,*map(int,flags),int(any(flags)),file=output)
    assert sec == set(manifest['secondary_ids']) and degrees == {20:2095,22:11772}
    print('degree initial interval matrix fusion exterior secondary joint_secondary triple_load unique_excluded remaining')
    for d, total in sorted(degrees.items()):
        cells={flags:v for (n,flags),v in counts.items() if n==d}
        details=[sum(v for f,v in cells.items() if f[j]) for j in range(7)]
        alive=cells.get((False,)*7,0)
        print(d,total,*details,total-alive,alive)
    print('The exclusion columns overlap. Rows are marked populations up to root permutation.')

if __name__ == '__main__':
    root=Path(__file__).resolve().parent
    cmd=argparse.ArgumentParser()
    cmd.add_argument('--root',type=Path,default=root)
    cmd.add_argument('--fusion',type=Path,default=root/'fusion'/'verify-cases.log')
    cmd.add_argument('--exterior',type=Path,default=root/'anchored-exterior')
    cmd.add_argument('--inner',type=Path,default=root/'inner-audited.tsv.xz')
    cmd.add_argument('--output',type=Path,default=root/'remaining-cases.tsv')
    args=cmd.parse_args()
    census(args.root,args.fusion,args.exterior,args.inner,args.output)

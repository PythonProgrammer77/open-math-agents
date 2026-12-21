"""Check affine signature-fiber transition at each of the 84 known new axes."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
from NetOverlay import AFF,BASES,BLOCKS,FULL,LINES,ROWS,binary_span,masks
from NetRelations import nullity

ALT=[int(h,16) for h in ('db3c14f0a14c48','f1540f6bca557c00','f065bcc69a5556448',
                         '155170f07039fe9bb6','26667269dbea0173f2','40080e990d9cf58c0b')]


def test(bases):
    minima=Counter()
    for z in binary_span(bases)[1:]:
        m=masks(z)
        # Drop directions with constant bits by normalizing the constants away.
        used=[j for j,s in enumerate(m) if s not in (0,4095)]
        sig=[tuple((m[j]>>row[j])&1 for j in used) for row in ROWS]
        best=14
        for j,d in enumerate(BLOCKS):
            for symbol,line in enumerate(d):
                counts=Counter(sig[p] for p in range(144) if line>>p&1)
                top=max(counts.values())
                best=min(best,12-top+int(j in used))
                # Realize the minimizing flip, including any originally full directions.
                flip=max(counts,key=counts.get)
                change={k for k,v in zip(used,flip) if v}|{k for k in range(7) if m[k]==4095}
                assert len(change)%2==0
                selected=[v^(4095 if k in change else 0) for k,v in enumerate(m)]
                assert not (selected[j]>>symbol)&1
                active=0
                for p,row in enumerate(ROWS):
                    if line>>p&1:
                        degree=sum((mask>>a)&1 for mask,a in zip(selected,row))
                        assert degree in (0,2,4,6)
                        active+=int(degree>0)
                active+=int(selected[j].bit_count() not in (0,12))
                assert active==12-top+int(j in used)
        minima[best]+=1
    return dict(sorted(minima.items()))


def four_pencils():
    known=[w[0] for w in LINES]+[FULL^AFF]
    ranks=Counter()
    for axis in known[:-1]:
        off=FULL^axis
        groups=[]
        for p in range(157):
            if axis>>p&1:
                group=[l&off for l in known if l!=axis and l>>p&1]
                assert len(group) in (6,12)
                groups.append(group[:-1] if len(group)==12 else group)
        for subset in combinations(range(13),4):
            ranks[nullity([a for j in subset for a in groups[j]]+[off])]+=1
    assert ranks=={0:60060}
    return ranks


def field_control(q):
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Enumerators'))
    from PositiveControls import plane
    lines=plane(q)
    # The low binary digit is an additive character in these field representations.
    used=(0,1,q)
    defects=Counter()
    for direction in range(q+1):
        for a in range(q):
            axis=lines[q*direction+a]
            patterns=Counter()
            for p in range(q*q):
                if axis>>p&1:
                    x,y=divmod(p,q)
                    pat=(y&1,(x^y)&1,x&1)
                    patterns[pat]+=1
            pattern=max(patterns,key=patterns.get)
            selected=[lines[q*j+b] for j,sign in zip(used,pattern) for b in range(q) if b%2!=sign]
            assert axis not in selected
            degrees=[sum((l>>p)&1 for l in selected) for p in range(q*q+q+1) if axis>>p&1]
            assert all(n%2==0 for n in degrees)
            surviving=sum(n not in (0,q) for n in degrees)
            assert surviving==q-max(patterns.values())+int(direction in used)
            defects[surviving]+=1
    return defects


if __name__=='__main__':
    assert test(BASES)=={8:2,9:30,10:31}
    assert test(ALT)=={8:5,9:21,10:36,11:1}
    print('Four-pencil tests for the 84 new axes:',dict(four_pencils()))
    for q in (4,8,16):
        print('Order',q,'chart-change control',dict(field_control(q)))

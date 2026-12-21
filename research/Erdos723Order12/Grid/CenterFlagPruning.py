"""Exact marked-point pencil and line-translation pruning for short nonsparse words."""
from functools import lru_cache
from math import gcd, lcm
from fractions import Fraction
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
LOW = json.loads((HERE.parent/'Enumerators'/'flags40.json').read_text())['layers']
FLAGS = {}
for row in LOW:
    _,a,b = row['counts']
    for negated in (False, True):
        aa,bb = (b,a) if negated else (a,b)
        FLAGS[aa,bb] = {(j,i) if negated else (i,j) for _,i,j in row['types']}


def initial(ban):
    result = {}
    for (a,b), shapes in FLAGS.items():
        if not shapes or a+b < 18 or (a,b) in ((1,24),(24,1)):
            continue
        for x in range(3):
            numbers = (157-a-b,a,b)
            if numbers[x] == 0 or ban(a,b,x):
                continue
            faces=set()
            for i,j in shapes:
                loc=(13-i-j,i,j)
                for on in (0,1):
                    if 0 <= loc[x]-on <= numbers[x]-1:
                        faces.add((on,i,j))
            if faces:
                result[a,b,x] = faces
    return result


def translate(word, flag, sign):
    a,b,x = word
    on,i,j = flag
    zero = 13-i-j
    di,dj = (zero-i,i-j) if sign==1 else (j-i,zero-j)
    return (a+di,b+dj,(x+on*sign)%3), (on,i+di,j+dj)


def survivors_after_translation(tables):
    def ok(word,flag):
        for s in (1,-1):
            other,shape=translate(word,flag,s)
            if other[0]+other[1]<=40 and shape not in tables.get(other, ()):
                return False
        return True
    return {w:{f for f in flags if ok(w,f)} for w,flags in tables.items()}


def pencil_filter(word, flags):
    a,b,x=word
    def shift(i,j,y):
        return (i-int(y==1))*64+(j-int(y==2))
    @lru_cache(None)
    def reach(y, on_count, off_count):
        state=1
        for tag,count in ((1,on_count),(0,off_count)):
            moves = {shift(i,j,y) for on,i,j in flags if on==tag and (13-i-j,i,j)[y]>(tag if y==x else 0)}
            # A pencil centered at a point other than O uses at most one tagged line.
            for _ in range(count):
                nxt=0
                for delta in moves:
                    nxt |= state << delta
                state=nxt & MASK
        return state
    # The auxiliary bits have radix 64. Discard any partial sum outside both bounds before another addition.
    MASK=sum(((1<<(b+1))-1) << (64*r) for r in range(a+1))
    shifts={shift(i,j,x) for on,i,j in flags if on}
    at_center=1
    for _ in range(12):
        nxt=0
        for delta in shifts:
            nxt |= at_center << delta
        at_center=nxt & MASK
    keep=set()
    for on,i,j in flags:
        target=64*(a-i)+b-j
        if on and not (at_center>>target)&1:
            continue
        colors=(13-i-j,i,j)
        if all(colors[y] <= int(on and x==y) or (reach(y,1-on,11+on)>>target)&1 for y in range(3)):
            keep.add((on,i,j))
    return keep


def feature(f):
    on,i,j=f
    return (1,i,j,i*(i-1),i*j,j*(j-1),on,on*i,on*j)


def totals(w):
    a,b,x=w
    return (157,13*a,13*b,a*(a-1),a*b,b*(b-1),13,a+12*int(x==1),b+12*int(x==2))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def separator(word, flags, forced=None):
    import numpy as np
    from scipy.optimize import linprog
    t=totals(word)
    if forced is not None:
        t=tuple(a-b for a,b in zip(t,feature(forced)))
    rows=[feature(f) for f in flags]
    eq=np.array([tuple(-a for a in v) for v in rows]+[t],dtype=float)
    sol=linprog(np.zeros(9),A_ub=eq,b_ub=[0]*len(rows)+[-1],bounds=(None,None),method='highs')
    if not sol.success:
        return None
    fractions=[Fraction(float(v)).limit_denominator(10**6) for v in sol.x]
    d=lcm(*(v.denominator for v in fractions))
    cert=[int(v*d) for v in fractions]
    assert dot(cert,t)<0 and all(dot(cert,row)>=0 for row in rows)
    return cert


def run(ban, forced=False):
    tables=initial(ban)
    history=[]
    while True:
        previous={k:set(v) for k,v in tables.items()}
        tables=survivors_after_translation(tables)
        for w in list(tables):
            flags=pencil_filter(w,tables[w])
            if not flags:
                tables.pop(w)
                continue
            if separator(w,flags):
                tables.pop(w)
                continue
            if forced:
                flags={f for f in flags if not separator(w,flags,f)}
            if flags:
                tables[w]=flags
            else:
                tables.pop(w)
        record=(len(tables),sum(map(len,tables.values())))
        history.append(record)
        print(record,flush=True)
        if tables==previous:
            return tables,history


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--flags',action='store_true')
    args=ap.parse_args()
    result,census=run(lambda a,b,x: (a-b)%3 and x!=0, args.flags)
    print('surviving marked kernel classes',sorted(w for w in result if w[2]==1))

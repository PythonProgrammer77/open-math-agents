"""Identify equivalent point-signature assignments under ternary label changes."""
from collections import Counter
from itertools import product
from math import factorial,prod
from ExteriorMoments import position_data
from AffineZero import stabilizer
from pathlib import Path
import json,sys
def run(o):
    ps=position_data(o,o['y']);labs=sorted(ps);patterns=list(map(tuple,o['patterns']));idx={b:i for i,b in enumerate(patterns)}
    gs=list(stabilizer(o));actions=[]
    for p in gs:
        bp=[idx[tuple(sorted(p[x] for x in b))] for b in patterns]
        assert all(o['y'][j]==o['y'][k] for j,k in enumerate(bp))
        actions.append((p,bp))
    states=[];fiber=[]
    for a in product(*(ps[x][1] for x in labs)):
        state=tuple(tuple(sorted(tuple(sorted(ps[x][0][i])) for i in ch)) for x,ch in zip(labs,a))
        states.append(state)
        fiber.append(prod(factorial(k) for ch in a for k in Counter(ch).values()))
    ids={v:i for i,v in enumerate(states)}
    seen=set();reps=[]
    for j,state in enumerate(states):
        if j in seen:continue
        orb=set()
        for p,bp in actions:
            im={p[x]:tuple(sorted(tuple(sorted(bp[i] for i in v)) for v in item)) for x,item in zip(labs,state)}
            orb.add(ids[tuple(im[x] for x in labs)])
        assert not seen&orb;seen.update(orb);reps.append([j,len(orb),fiber[j]])
    print('linear group',len(gs),'signature orbits',len(reps),'residual fiber group sizes',dict(Counter(z[2] for z in reps)),flush=True)
    return reps
if __name__=='__main__':
    p=Path(sys.argv[1]);r=run(json.loads(p.read_text())[int(sys.argv[2])]);Path(sys.argv[3]).write_text(json.dumps(r)+'\n')

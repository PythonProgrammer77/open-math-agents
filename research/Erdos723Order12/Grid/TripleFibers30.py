"""Enumerate the four three-point fibers of signed input 2 up to independent relabeling."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json
from ExteriorMoments import position_data,pattern_system
from TypePencils30 import HERE
from Exterior30 import geometry


def labeled_options(o):
    ns=o['multiplicities'];blocks=o['patterns']
    rank,y=pattern_system(o)
    assert rank==len(y) and Counter(y)=={1:109,9:2}
    grouped=[x for x,n in enumerate(ns) if n==3]
    special={j for j,v in enumerate(y) if v>1}
    assert all(len(blocks[j])==2 and all(x in grouped for x in blocks[j]) for j in special)
    p=position_data(o,y)
    # Assign canonical point indices 0..n_x-1 inside each fiber by sorting its pencils.
    states={}
    for x in grouped:
        opts,lists=p[x]
        states[x]=[]
        for ids in lists:
            t=[Counter(opts[k]) for k in ids]
            states[x].append({j:tuple(i for i in range(3) if t[i][j]) for j in range(len(y)) if j not in special})
    return ns,blocks,grouped,special,states


def tables(o,emit=False):
    ns,blocks,g,special,states=labeled_options(o)
    good={};counts={}
    for a,b in combinations(g,2):
        good[a,b]=set()
        excluded=any(set(blocks[k])=={a,b} for k in special)
        for i,u in enumerate(states[a]):
            for j,v in enumerate(states[b]):
                pairs=[(x,y) for k in u for x,y in product(u[k],v[k])]
                if (not pairs and excluded) or (len(pairs)==len(set(pairs))==9 and not excluded):
                    good[a,b].add((i,j))
        counts[a,b]=len(good[a,b])
    print('compatible choices on each fiber pair',counts,flush=True)
    start={x:sum(ns[:x]) for x,n in enumerate(ns) if n}
    def rec(t):
        if len(t)==len(g):
            if not emit:yield t;return
            bb=[]
            for k,blk in enumerate(blocks):
                if k in special:
                    x,y=blk
                    bb.extend([[start[x]+a,start[y]+b] for a,b in product(range(3),repeat=2)])
                else:
                    pts=[]
                    for x in sorted(set(blk)):
                        u=states[x][t[g.index(x)]][k] if x in g else [0]
                        assert len(u)==blk.count(x)
                        pts.extend(start[x]+a for a in u)
                    bb.append(pts)
            yield t,bb
            return
        b=g[len(t)]
        for j in range(len(states[b])):
            if all((i,j) in good[a,b] for a,i in zip(g,t)):yield from rec(t+(j,))
    return rec(())


def orbit_representatives(o):
    ns,blocks,groups,special,states=labeled_options(o)
    data=json.loads((HERE/'Inputs/support30.json').read_text())
    labels=list(map(tuple,data['labels']))
    label_id={x:j for j,x in enumerate(labels)}
    block_id={tuple(b):j for j,b in enumerate(blocks)}
    position=position_data(o,pattern_system(o)[1])
    def canonical(pencils):
        return tuple(sorted(tuple(sorted(s)) for s in pencils))
    signatures={}
    for x in groups:
        opts,choices=position[x]
        signatures[x]=[canonical([opts[k] for k in ids]) for ids in choices]
    actions=[]
    for a,b,c in product(labels,repeat=3):
        image=[tuple((i*u+j*v+k*w)%3 for u,v,w in zip(a,b,c)) for i,j,k in labels]
        if (0,0,0) in image:continue
        p=[label_id[z] for z in image]
        if any(ns[i]!=ns[j] for i,j in enumerate(p)):continue
        bp=[block_id[tuple(sorted(p[x] for x in row))] for row in blocks]
        act=[]
        for x in groups:
            table=[]
            for t in signatures[x]:
                u=canonical([[bp[j] for j in s] for s in t])
                table.append(signatures[p[x]].index(u))
            act.append((groups.index(p[x]),table))
        actions.append(act)
    all_states=set(tables(o));todo=set(all_states)
    reps=[]
    while todo:
        t=min(todo);orbit=set()
        for act in actions:
            target=[None]*len(groups)
            for k,(n,p) in enumerate(act):target[n]=p[t[k]]
            orbit.add(tuple(target))
        assert orbit<=todo
        todo-=orbit;reps.append((t,len(orbit)))
    print('stabilizing matrices',len(actions),'orbits',len(reps),'sizes',dict(Counter(v for t,v in reps)),flush=True)
    return reps


if __name__=='__main__':
    import sys
    o=json.loads((HERE/'Inputs/support30.json').read_text())['instances'][2]
    if len(sys.argv)>2 and sys.argv[1]=='--representatives':
        reps=dict(orbit_representatives(o))
        with Path(sys.argv[2]).open('w') as f:
            for t,blocks in tables(o,True):
                if t in reps:
                    geometry(blocks)
                    masks=[sum(1<<x for x in b) for b in blocks]
                    print(*t,reps[t],*masks,file=f)
    elif len(sys.argv)==1:
        print('total',sum(1 for a in tables(o)))
    else:
        dst=Path(sys.argv[1]);out=dst.open('w')
        count=0
        for t,blocks in tables(o,True):
            if not count:geometry(blocks)
            out.write(json.dumps([t,blocks],separators=(',',':'))+'\n')
            count+=1
        out.close()
        print('total',count)

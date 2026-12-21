"""Fix the swaps of equally signed and equally incident points before expanding families."""
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
from functools import reduce
from operator import or_
from ExteriorMoments import position_data
import json,sys
def read_packet(line):
    f=iter(map(int,line.split()));i=next(f);n=next(f);cols=[]
    for _ in range(n):
        m,b=next(f),next(f);cols.append([tuple(sorted(next(f) for _ in range(b))) for h in range(m)])
    return i,cols
def flags(o):
    ps=position_data(o,o['y']);ids=list(ps);groups={}
    start=0
    for x,n in enumerate(o['multiplicities']):groups[x]=list(range(start,start+n));start+=n
    for selection in product(*(ps[x][1] for x in ids)):
        swaps=[]
        for x,ch in zip(ids,selection):
            part=defaultdict(list)
            for pt,k in zip(groups[x],ch):part[k].append(pt)
            for pair in part.values():
                assert len(pair)<=2
                if len(pair)==2:swaps.append(tuple(pair))
        yield swaps

def expand(o,folder,first,last):
    wanted={h for h,_,_ in json.loads((folder/'sig31-orbits.json').read_text()) if first<=h<last}
    pairs=[(1<<i)|(1<<j) for j in range(31) for i in range(j)]
    def pairmask(opt):
        out=0
        for block in opt:
            for i,q in enumerate(pairs):
                if block&q==q:out|=1<<i
        return out
    emitted=0;mass=0;hist=Counter()
    with (folder/f'gauge31-{first}.txt').open('w') as out:
      for row,swaps in zip((folder/'packets31.txt').open(),flags(o),strict=True):
        idx,cols=read_packet(row)
        if idx not in wanted:continue
        masks=[[pairmask(alt) for alt in c] for c in cols]
        actions=[]
        for i,col in enumerate(cols):
            permutations=[tuple(range(len(col)))]
            for a,b in swaps:
                def perm(mask):
                    return mask^((1<<a)|(1<<b)) if (mask>>a^mask>>b)&1 else mask
                p=[col.index(tuple(sorted(perm(z) for z in v))) for v in col]
                permutations += [tuple(p[h] for h in pp) for pp in permutations]
            actions.append(permutations)
        G=range(1<<len(swaps))
        def fix(active,grp):
            nonlocal emitted,mass
            best=None;options=None;highest=1
            for j,c in enumerate(active):
                if len(c)==1:continue
                seen=set();choices=[]
                for a in c:
                    if a in seen:continue
                    orb={actions[j][p][a] for p in grp}
                    assert orb<=set(c)
                    seen|=orb;choices.append(a)
                score=len(c)/len(choices)
                if score>highest:best=j;highest=score;options=choices
            if best is None:
                emitted+=1;mult=len(G)//len(grp);mass+=mult;hist[len(grp)]+=1
                packet=[[cols[j][h] for h in cc] for j,cc in enumerate(active)]
                print(idx,emitted-1,mult,len(packet),*(v for col in packet for v in
                      [len(col),len(col[0]),*(b for alt in col for b in alt)]),file=out)
                return
            j=best
            for a in options:
                mask=masks[j][a]
                new=[tuple(h for h in c if not masks[t][h]&mask) if t!=j else (a,) for t,c in enumerate(active)]
                if any(not c for c in new):continue
                fix(new,[p for p in grp if actions[j][p][a]==a])
        fix([tuple(range(len(c))) for c in cols],G)
    print(first,last,'gauge packets',emitted,'mass before remaining options',mass,'stabilizers',dict(hist),flush=True)
if __name__=='__main__':
    f=Path(sys.argv[1]);o=json.loads((f/'point31.json').read_text())[1];expand(o,f,int(sys.argv[2]),int(sys.argv[3]))

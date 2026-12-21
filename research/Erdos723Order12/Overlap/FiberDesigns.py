"""Generate the STS(27) admitting three dual coordinates (including one constant).

A fiber permutation is an affine map of F3. Sign changes act by switching a
bipartite incidence graph, and translations change the twelve right-hand sides
by a column-space vector. The remaining base action is AGL(2,3).
"""
import json
from itertools import product
from pathlib import Path

HERE=Path(__file__).resolve().parent
PTS=tuple(product(range(3),repeat=2))
DIR=((1,0),(0,1),(1,1),(1,2))
BLOCKS=sorted(tuple(i for i,p in enumerate(PTS) if sum(x*y for x,y in zip(p,d))%3==t)
              for d in DIR for t in range(3))
EDGES=[(i,12+v) for i,l in enumerate(BLOCKS) for v in l]
tree=[];queue=[0];seen={0}
for u in queue:
    for e,(a,b) in enumerate(EDGES):
        v=b if u==a else a if u==b else -1
        if v>=0 and v not in seen:
            queue.append(v);seen.add(v);tree.append((u,v,e))
EXTRA=sorted(set(range(36))-{e for _,_,e in tree})
assert len(EXTRA)==16


def gauge(mask):
    pot=[0]*21
    for u,v,e in tree:pot[v]=pot[u]^(mask>>e&1)
    return sum(((mask>>e&1)^pot[EDGES[e][0]]^pot[EDGES[e][1]])<<i
               for i,e in enumerate(EXTRA)),pot[:12]


def full(state):return sum((state>>i&1)<<e for i,e in enumerate(EXTRA))


def affine(a,b,c,d,s,t):
    point=[PTS.index(((a*x+b*y+s)%3,(c*x+d*y+t)%3)) for x,y in PTS]
    bl=[BLOCKS.index(tuple(sorted(point[v] for v in l))) for l in BLOCKS]
    return bl,[EDGES.index((bl[i],12+point[v-12])) for i,v in EDGES]


def signs_action(state,edge_map):
    mask=full(state)
    return gauge(sum(1<<edge_map[e] for e in EXTRA if mask>>e&1))


def action_table(edge_map):
    images=[gauge(1<<edge_map[e])[0] for e in EXTRA]
    table=[0]*(1<<16)
    for i in range(1,len(table)):
        bit=i&-i
        table[i]=table[i^bit]^images[bit.bit_length()-1]
    return table


def orbit_reps(n,actions):
    seen=bytearray(n)
    for i in range(n):
        if seen[i]:continue
        q=[i];seen[i]=1
        for v in q:
            for f in actions:
                w=f[v]
                if not seen[w]:seen[w]=1;q.append(w)
        yield i


def normal_rhs(mask):
    mat=[[0]*12 for _ in range(9)]
    for e,(i,v) in enumerate(EDGES):mat[v-12][i]=2 if mask>>e&1 else 1
    piv=[];r=0
    for j in range(12):
        v=next((v for v in range(r,9) if mat[v][j]),None)
        if v is None:continue
        mat[v],mat[r]=mat[r],mat[v]
        s=mat[r][j];mat[r]=[a*s%3 for a in mat[r]]
        for i in range(9):
            if i!=r and mat[i][j]:
                s=mat[i][j];mat[i]=[(a-s*b)%3 for a,b in zip(mat[i],mat[r])]
        piv.append(j);r+=1
    free=[i for i in range(12) if i not in piv]
    def reduce(v):
        w=v.copy()
        for i,j in enumerate(piv):
            if w[j]:
                s=w[j];w=[(a-s*b)%3 for a,b in zip(w,mat[i])]
        return sum(w[j]*3**k for k,j in enumerate(free))
    return free,reduce


def construct(state,rhs):
    mask=full(state)
    triples=[tuple(3*p+i for i in range(3)) for p in range(9)]
    for i,line in enumerate(BLOCKS):
        co=[2 if mask>>(3*i+j)&1 else 1 for j in range(3)]
        for x,y in product(range(3),repeat=2):
            z=(rhs[i]-co[0]*x-co[1]*y)*co[2]%3
            triples.append(tuple(3*p+t for p,t in zip(line,(x,y,z))))
    assert len(triples)==117
    return triples


def run():
    generators=[(1,0,0,1,1,0),(1,0,0,1,0,1),(0,1,1,0,0,0),(1,1,0,1,0,0),(2,0,0,1,0,0)]
    sign_actions=[action_table(affine(*g)[1]) for g in generators]
    group=[affine(a,b,c,d,s,t) for a,b,c,d,s,t in product(range(3),repeat=6) if (a*d-b*c)%3]
    assert len(group)==432
    designs=[];sr=list(orbit_reps(1<<16,sign_actions))
    for state in sr:
        free,red=normal_rhs(full(state))
        stab=[]
        for blocks,edges in group:
            z,pot=signs_action(state,edges)
            if z==state:stab.append((blocks,pot))
        count=3**len(free)
        # Rather than quadratic orbit construction, apply every stabilizer element
        # to each orbit representative. The full sign kernel also negates the RHS.
        seen=set()
        for k in range(count):
            if k in seen:continue
            rhs=[0]*12
            for j,c in enumerate(free):rhs[c]=(k//3**j)%3
            for perm,sg in stab:
                w=[0]*12
                for i,t in enumerate(rhs):
                    e=perm[i];w[e]=((-t) if sg[e] else t)%3
                seen.add(red(w));seen.add(red([(-a)%3 for a in w]))
            designs.append([state,rhs])
        assert len(seen)==count
    assert designs[0]==[0,[0]*12]
    print(len(sr),'sign orbits;',len(designs),'designs with the marked AG(2,3) quotient')
    assert len(designs)==2625
    (HERE/'fiber-designs.json').write_text(json.dumps(designs,separators=(',',':'))+'\n')
    with (HERE/'fiber-designs.txt').open('w') as out:
        for state,rhs in designs:
            print(state,*rhs,file=out)
if __name__=='__main__':run()

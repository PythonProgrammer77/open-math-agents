"""Necessary row multiplicity LP on a completely specified four-root core."""
from collections import defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations,product
from operator import and_
from pathlib import Path
import argparse,json
import numpy as np
from clique_blocks import get_blocks,labelled

PAIRS=list(combinations(range(4),2))
RAMSEY={(1,i):1 for i in range(1,6)}|{(2,i):i for i in range(2,6)}|{(3,3):6,(3,4):9,(3,5):14,(4,4):18,(4,5):25}


def setup(t,c,d,blocks):
    sizes=[0]*15
    for i in range(4):sizes[15^(1<<i)]=t[i]-1
    for h,(i,j) in enumerate(PAIRS):sizes[(1<<i)|(1<<j)]=c[h]-sum(t[k] for k in range(4) if k not in (i,j))
    for i in range(4):sizes[1<<i]=d-sum(v for p,v in zip(PAIRS,c) if i in p)+sum(t)-t[i]
    sizes[0]=43-4-sum(sizes)
    assert min(sizes)>=0
    group=[[] for _ in range(4)];adj=[15^(1<<i) for i in range(4)]
    def put(i,j):adj[i]|=1<<j;adj[j]|=1<<i
    for i,amount in enumerate(t):
        for _ in range(amount-1):
            v=len(adj);group[i].append(v);adj.append(0)
            for j in range(4):
                if j!=i:put(v,j)
            sizes[15^(1<<i)]-=1
    for p,m in zip(PAIRS,blocks):
        i,j=p
        for a,u in enumerate(group[i]):
            for b,v in enumerate(group[j]):
                if m>>(a*len(group[j])+b)&1:put(u,v)
    return adj,sizes


def cliques(adj,full):
    by=[[(0,full)]]
    for k in range(4):
        stage=[]
        for q,common in by[-1]:
            choices=common&(-1<<q.bit_length())
            while choices:
                bit=choices&-choices;choices-=bit
                stage.append((q|bit,common&adj[bit.bit_length()-1]))
        by.append(stage)
    return by


def system(adj,sizes,d):
    n=len(adj);full=(1<<n)-1
    blue=[full^a^(1<<i) for i,a in enumerate(adj)];redsets=cliques(adj,full);bluesets=cliques(blue,full)
    if any(w for _,w in redsets[4]) or any(w for _,w in bluesets[4]):return None
    allowed=[]
    for m,pop in enumerate(sizes):
        if not pop:continue
        for z in range(1<<(n-4)):
            r=m|(z<<4)
            if any(r&q==q for q,_ in redsets[4]) or any(not(r&q) for q,_ in bluesets[4]):continue
            allowed.append(r)
    words=np.array(allowed,dtype=np.uint32);bounds=np.array([sizes[w&15] for w in allowed],dtype=np.int32)
    entries={}
    def add(label,select,b):
        key=np.packbits(select).tobytes()
        if key not in entries or entries[key][0]>b:entries[key]=b,label,np.flatnonzero(select)
    def equal(label,select,desired,count):
        add(label,select,desired);add('opposite-'+label,~select,count-desired)
    count=sum(sizes)
    add('all',np.ones(len(allowed),dtype=bool),count)
    for m,pop in enumerate(sizes):
        if pop:equal(f'cell-{m}',(words&15)==m,pop,count)
    for i,a in enumerate(adj):equal(f'degree-{i}',(words&(1<<i))!=0,d-a.bit_count(),count)
    for ar in range(4):
        for ab in range(4):
            if ar+ab<2:continue
            cap=RAMSEY[tuple(sorted((5-ar,5-ab)))]-1
            for rm,rc in redsets[ar]:
                for bm,bc in bluesets[ab]:
                    if rm&bm:continue
                    right=cap-(rc&bc&~(rm|bm)).bit_count()
                    flags=((words&rm)==rm)&((words&bm)==0)
                    # Every exterior row will be selected at most its root cell size times.
                    if right<count:add(f'flag-{rm}-{bm}',flags,right)
    return allowed,bounds,list(entries.values()),count


def solve(data):
    import highspy
    if data is None:return 'FIVE',None
    allowed,bounds,rows,count=data;v=len(allowed)
    # x >= 0, sum x = count, each ordinary row is a <= inequality.
    inds=[np.arange(v,dtype=np.int32)]+[z for _,_,z in rows];starts=np.cumsum([0]+[len(z) for z in inds],dtype=np.int32)
    h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('solver','simplex');h.addVars(v,np.zeros(v),bounds.astype(float))
    lower=np.array([count]+[-highspy.kHighsInf]*len(rows));upper=np.array([count]+[b for b,_,_ in rows],dtype=float)
    h.addRows(len(inds),lower,upper,int(starts[-1]),starts,np.concatenate(inds).astype(np.int32),np.ones(starts[-1]));h.run();status=h.getModelStatus()
    if status==highspy.HighsModelStatus.kOptimal:return 'LP_OK',None
    if status!=highspy.HighsModelStatus.kInfeasible:return str(status),None
    _,exists,ray=h.getDualRay();assert exists
    for sign in (-1,1):
        # Bounds on x absorb any rounding residual in the dual dot products.
        weights=np.rint(np.asarray(ray)*sign*100000).astype(np.int64);weights[1:]=np.maximum(weights[1:],0)
        co=np.zeros(v,dtype=np.int64)+weights[0];rhs=int(weights[0])*count
        used=[]
        for w,(b,label,j) in zip(weights[1:],rows):
            if w:
                co[j]+=w;rhs+=int(w)*b;used.append((label,int(w)))
        lowerbound=int(np.minimum(co,0)@bounds)
        if lowerbound>rhs:return 'CUT',{'total':int(weights[0]),'terms':used,'value':rhs,'lower':lowerbound}
    raise AssertionError('dual did not certify infeasibility')


def case(args):
    table={};choices=defaultdict(set)
    for l in args.links.read_text().splitlines():
        n,a,b,m,lo,hi=map(int,l.split());table[n,a,b,m]=Fraction(2*n-19,lo if n>=10 else hi);choices[n,a,b].add(m)
    cases=args.regular.read_text().splitlines()[1:]
    for idx,line in enumerate(cases[:7],1):
        d,*v=map(int,line.split());t=v[:4];c=v[4:];assert t==[1,1,4,4]
        domains=[]
        for p,(i,j) in enumerate(PAIRS):
            n=c[5-p];opts=choices[n,t[i],t[j]]
            domains.append(sorted({min(labelled(t[i]-1,t[j]-1,m)) for m in opts}))
        counts=defaultdict(int);details=[]
        for blocks in product(*domains):
            score=sum(table[c[5-p],t[i],t[j],m] for p,((i,j),m) in enumerate(zip(PAIRS,blocks)))
            if score<Fraction(3,67):continue
            adj,x=setup(t,c,d,blocks);typ,proof=solve(system(adj,x,d));counts[typ]+=1
            details.append({'blocks':blocks,'status':typ,'proof':proof})
        (args.directory/f'case-{idx}.json').write_text(json.dumps(details,separators=(',',':'))+'\n')
        print(idx,d,t,c,dict(counts),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('regular',type=Path);p.add_argument('links',type=Path);p.add_argument('directory',type=Path);args=p.parse_args();args.directory.mkdir(exist_ok=True);case(args)

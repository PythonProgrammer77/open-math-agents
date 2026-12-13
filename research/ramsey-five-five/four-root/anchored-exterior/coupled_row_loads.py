"""Couple exterior rows, complete pointed pair-link traces and global regular degrees."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,product
from math import comb,prod
from pathlib import Path
import json,sys
import numpy as np
from exterior_row_loads import setup,system,PAIRS
from link_row_projection import projections
from clique_blocks import graph6

DEN=5354228880
LO=[0,0,0,0,0,1,2,3,4,6,8,10,12,17,22,27,32,41,50,57,68,77,88,101,116]
HI=[0,0,1,3,5,8,12,16,21,27,33,40,48,53,60,66,72,79,85,92,100,107,114,122,132]

def turan(n,r):
    if r<=1:return 0
    return comb(n,2)-sum(comb((n+j)//(r-1),2) for j in range(r-1))

@lru_cache(None)
def limits(directory,a,b,n):
    if a>b:
        l,h=limits(directory,b,a,n);return comb(n,2)-h,comb(n,2)-l
    if a<=2:return 0,0
    if a==4 and b==5:return LO[n],HI[n]
    if a==3 and n>=3 and n<=13:
        edges=[]
        for w in (Path(directory)/f'r35_{n}.g6').read_text().splitlines():
            g=graph6(w)
            if b<5 and any(all(j not in g[i] for i,j in combinations(q,2)) for q in combinations(range(n),b)):continue
            edges.append(sum(map(len,g))//2)
        if edges:return min(edges),max(edges)
    if (a,b)==(4,4) and n in (15,16,17):
        es=[sum(map(len,graph6(w)))//2 for w in (Path(directory)/f'r44_{n}.g6').read_text().splitlines()];return min(es),max(es)
    return comb(n,2)-turan(n,b),turan(n,a)


def spec(directory,d,t,c,blocks):
    adj,sz=setup(t,c,d,blocks);n=len(adj);full=(1<<n)-1
    args=system(adj,sz,d)
    if args is None:return None
    allowed,bounds,base,count=args
    names=[f'r{w}' for w in allowed];lower=[0]*len(names);upper=list(map(int,bounds));rows=[]
    def var(key,hi):
        v=len(names);names.append(key);lower.append(0);upper.append(int(hi));return v
    def row(key,inds,vals,lo=None,hi=None):
        assert len(inds)==len(vals)
        co=np.array(vals,dtype=np.int64);ix=np.array(inds,dtype=np.int32)
        if hi is not None:rows.append((key+'U',int(hi),ix,co))
        if lo is not None:rows.append((key+'L',-int(lo),ix,-co))
    def unit(key,inds,lo=None,hi=None):row(key,inds,[1]*len(inds),lo,hi)
    for b,l,ix in base:unit(l,ix,hi=b)
    unit('exterior',range(len(allowed)),count,count)
    groups=[];v=4
    for h in t:groups.append(tuple(range(v,v+h-1)));v+=h-1
    active=[m for m in range(15) if sz[m]]
    edge={}
    for i,j in combinations_with_replacement(active,2):edge[i,j]=var(f'e{i}.{j}',comb(sz[i],2) if i==j else sz[i]*sz[j])
    score_ix=[];score_v=[]
    for p,((i,j),m) in enumerate(zip(PAIRS,blocks)):
        a,b=PAIRS[5-p];mask=(1<<a)|(1<<b);cc=c[5-p];ua,ub=groups[i],groups[j]
        templates=sorted(projections(directory,cc,len(ua),len(ub)).get(m,()))
        if not templates:return None
        evars=[var(f'link{p}.{h}',1) for h in range(len(templates))];unit(f'one{p}',evars,1,1)
        for iv,(h,_,_) in zip(evars,templates):score_ix.append(iv);score_v.append((2*cc-19)*(DEN//h))
        if sz[mask]:row(f'private-edges-{p}',[edge[mask,mask]]+evars,[1]+[-w[1] for w in templates],0,0)
        traced={}
        for iv,w in enumerate(allowed):
            if w&15!=mask:continue
            s=sum(1<<j for j,x in enumerate(ua+ub) if w>>x&1);traced.setdefault(s,[]).append(iv)
        for s in sorted(set(traced)|{v for _,_,tr in templates for v in tr}):
            lhs=traced.get(s,[]);rhs=[(iv,q[2].count(s)) for iv,q in zip(evars,templates) if s in q[2]]
            if not rhs:
                for k in lhs:upper[k]=0
            else:row(f'trace-{p}.{s}',lhs+[j for j,_ in rhs],[1]*len(lhs)+[-z for _,z in rhs],0,0)
    row('score',score_ix,score_v,lo=(3*DEN+66)//67)
    for m in active:
        js=[];coeff=[]
        for p in active:
            js.append(edge[tuple(sorted((m,p)))]);coeff.append(1+(m==p))
        for i,w in enumerate(allowed):
            if w&15==m:js.append(i);coeff.append(w.bit_count())
        row(f'total-degree-{m}',js,coeff,d*sz[m],d*sz[m])
    for ar in range(15):
        for ab in range(16):
            if ar&ab or not(ar|ab):continue
            p=5-ar.bit_count();q=5-int(bool(ab));k=full
            for i in range(4):
                if ar>>i&1:k&=adj[i]
                if ab>>i&1:k&=full^adj[i]^(1<<i)
            group=[m for m in active if m&ar==ar and m&ab==0];size=k.bit_count()+sum(sz[m] for m in group)
            if p==5 and q==4 and size>24:continue
            lo,hi=limits(directory,p,q,size)
            if ar.bit_count()==1 and not ab:
                lo=max(lo,201-HI[42-d]);hi=min(hi,201-LO[42-d])
            if not ar and ab.bit_count()==1:
                lo=max(lo,comb(42-d,2)-(201-LO[d]));hi=min(hi,comb(42-d,2)-(201-HI[d]))
            existing=sum((adj[i]&k).bit_count() for i in range(n) if k>>i&1)//2
            ix=[edge[z] for z in combinations_with_replacement(group,2)];cf=[1]*len(ix)
            for j,w in enumerate(allowed):
                if w&15 not in group:continue
                wh=(w&k).bit_count()
                if wh:ix.append(j);cf.append(wh)
            row(f'extrema-{ar}.{ab}',ix,cf,lo-existing,hi-existing)
    return names,np.array(upper,dtype=np.int64),rows


def optimize(data):
    import highspy
    if data is None:return 'CORE',None
    names,bounds,rows=data;v=len(names)
    h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('solver','simplex');h.addVars(v,np.zeros(v),bounds.astype(float))
    inds=[j for l,b,j,z in rows];scale=np.array([DEN if l.startswith('score') else 1 for l,_,_,_ in rows],dtype=np.int64);coefs=[z/f for (_,_,j,z),f in zip(rows,scale)];starts=np.cumsum([0]+[len(z) for z in inds],dtype=np.int32)
    h.addRows(len(inds),np.full(len(rows),-highspy.kHighsInf),np.array([b for l,b,j,z in rows],dtype=float)/scale,int(starts[-1]),starts,np.concatenate(inds),np.concatenate(coefs));h.run();status=h.getModelStatus()
    if status==highspy.HighsModelStatus.kOptimal:return 'LP_OK',None
    assert status==highspy.HighsModelStatus.kInfeasible, str(status)
    _,exists,ray=h.getDualRay();assert exists
    for precision in (100000,10000000,1000000000):
        weights=np.maximum(-np.rint(np.asarray(ray)*precision).astype(np.int64),0);coeff=[0]*v;rhs=0;terms=[]
        for w,(l,b,j,z),s in zip(weights,rows,scale):
            if not w:continue
            w=int(w)*(DEN//int(s));rhs+=w*b;terms.append((l,w))
            for i,a in zip(j,z):coeff[i]+=w*int(a)
        low=sum(min(0,a)*int(ub) for a,ub in zip(coeff,bounds))
        if low>rhs:return 'CUT',{'terms':terms,'rhs':rhs,'lower':low}
    raise AssertionError('no integral certificate')


if __name__=='__main__':
    directory=sys.argv[1];test=Path(sys.argv[2]);out=Path(sys.argv[3]);items=[json.loads(l) for l in test.read_text().splitlines()];
    with out.open('w') as f:
        for entry in items:
            idx,limit,d,t,c,blocks=entry[:6];data=spec(directory,d,t,c,blocks);status,proof=optimize(data);print(idx,d,status,len(data[0]) if data else 0,flush=True);print(json.dumps([idx,limit,d,t,c,blocks,status,proof]),file=f,flush=True)

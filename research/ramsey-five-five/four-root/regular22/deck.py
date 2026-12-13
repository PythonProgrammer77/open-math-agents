"""Five-vertex regular extension equations with exact saturated-edge book profiles."""
from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement,permutations
from functools import cache
from math import comb,prod
from pathlib import Path
import argparse,json,sys
from independent13 import decode
Q5=range(5)
def pairs(n):
    return tuple(combinations(range(n),2))
@cache
def graph(n,k):
    p=pairs(n)
    return tuple(tuple(0 if i==j else (k>>p.index(tuple(sorted((i,j))))&1) for j in range(n)) for i in range(n))
def sub(g,S):
    return sum(g[S[i]][S[j]]<<p for p,(i,j) in enumerate(pairs(len(S))))
@cache
def canon(n,k,root=False):
    mat=graph(n,k)
    return min(sub(mat,p) for p in permutations(range(n)) if not root or p[0]==0)
def label_edges(g,W):
    return sum(g[i][j] for i,j in combinations(W,2))
def word(v):
    return min(tuple(sorted(v)),tuple(sorted((0,2,1,3)[i] for i in v)))
def inc(G,n,col):
    bins=Counter()
    for i,j in pairs(n):
        if G[i][j]!=col:continue
        U=[x for x in range(n) if x not in (i,j)]
        m=tuple(G[i][x]+2*G[j][x] for x in U)
        bins['edge',col,word(m)]+=1
        if all(x==(3 if col else 0) for x in m):
            k=label_edges(G,U);bins['link3',col,k if col else 3-k]+=1
    for t in combinations(range(n),3):
        if any(G[i][j]!=col for i,j in combinations(t,2)):continue
        bs=sum(all(G[i][j]==col for i in t) for j in range(n) if j not in t)
        bins['tri',col,bs]+=1
    return bins
def donor_counts(catalog,n):
    if n>=5:
        data=[decode(r) for r in (catalog/f'r35_{n}.g6').read_bytes().splitlines()]
    else:
        data=[]
        for k in range(1<<comb(n,2)):
            g=graph(n,k)
            if not any(label_edges(g,rr)==3 for rr in combinations(range(n),3)):
                data.append([{j for j in range(n) if g[i][j]} for i in range(n)])
    pairs3=tuple(combinations(range(n),3))
    sig=set()
    for a in data:
        hist=tuple(sum(len(r)==k for r in a) for k in range(5))
        assert sum(hist)==n
        tri=[0]*3
        for t in pairs3:
            k=sum(y in a[x] for x,y in combinations(t,2));assert k<=2
            tri[k]+=1
        sig.add((hist,tuple(tri)))
    return sorted(sig)
def make(catalog,mr=12,mb=13):
    fs=[k for k in range(1,1023) if canon(5,k)==k]
    hs=[k for k in range(64) if canon(4,k)==k]
    counts=defaultdict(Counter);rhs=defaultdict(int);var=[]
    def new(label):
        z=len(var);var.append(label);return z
    def add(i,k,v):
        if v:counts[k][i]+=v
    for f in fs:
        g=graph(5,f);i=new(('g5',f))
        add(i,'five',1)
        for c in (0,1):
            for key,v in inc(g,5,c).items():add(i,key,v)
        for w in Q5:
            S=tuple(x for x in Q5 if x!=w);q=canon(4,sub(g,S));add(i,('size4',q),1)
            for j in S:
                rr=(j,)+tuple(x for x in S if x!=j);r=canon(4,sub(g,rr),True)
                add(i,('root4',r),g[j][w])
    rhs['five']=comb(43,5)
    for hs4 in hs:
        g=graph(4,hs4);i=new(('g4',hs4))
        add(i,('size4',hs4),-39)
        for j in range(4):
            r=canon(4,sub(g,(j,)+tuple(w for w in range(4) if w!=j)),True)
            add(i,('root4',r),-(22-sum(g[j])))
    words=list(combinations_with_replacement(range(4),3))
    for col,low,high,count in ((1,4,mr,473),(0,2,mb,430)):
        key='total',col;rhs[key]=count
        for n in range(low,high+1):
            a=(n-1,21-n,21-n,n) if col else(n,19-n,19-n,n+3)
            for hist,tri in donor_counts(catalog,n):
                z=new(('book',col,n,hist,tri));add(z,key,1)
                if col==0 and n==13:add(z,'blue13',1)
                for w in words:
                    weight=prod(comb(a[i],w.count(i)) for i in range(4))
                    add(z,('edge',col,word(w)),-weight)
                for k in range(3):add(z,('link3',col,k),-tri[k])
                for k in range(5):add(z,('degree',col,k),hist[k])
        for t in range(5):
            z=new(('triangle',col,t));add(z,('degree',col,t),-3)
            for j in range(3):
                add(z,('tri',col,j),-comb(t,j)*comb(40-t,2-j))
    names=sorted(counts,key=str)
    rows=[(None,43,dict(counts[k])) if k=='blue13' else (rhs[k],rhs[k],dict(counts[k])) for k in names]
    # Empty objective slot, in the format of the checked exact rational solution helper.
    return var,[comb(43,5)]*len(var),rows+[(0,0,{})],names+['zero']
def main():
    p=argparse.ArgumentParser();p.add_argument('--catalog',required=True,type=Path);p.add_argument('--red',type=int,default=12);p.add_argument('--blue',type=int,default=13);p.add_argument('--verify',action='store_true');a=p.parse_args()
    vars,ub,rows,keys=make(a.catalog,a.red,a.blue)
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'heavy-histograms'));from joint_stars import Solver,replay
    dst=Path(f'deck-{a.red}-{a.blue}.json')
    if a.verify:doc=json.loads(dst.read_text())
    else:
        h=Solver(ub,rows);doc=h.get(ub,rows,0);dst.write_text(json.dumps(doc)+'\n')
    replay(ub,rows,doc);print(a.red,a.blue,len(ub),len(rows),doc[0],len(doc[1]))
if __name__=='__main__':main()

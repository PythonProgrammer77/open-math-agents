"""Exhaust integer degree-block systems using only integer interval and parity propagation.

Diagonal block sizes are fixed by the handshake equations once all crossings
are assigned. The reported counts replay without an LP or MIP solver.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json
from degree_pairs import model,D,check


def ceilings(n):
    degrees=[d for d,num in zip(D,n) for _ in range(num)];m=sum(degrees)//2
    edges,ub,rows,ok=model(n,m);assert ok
    sites=sorted(set(degrees));ids={edge:i for i,edge in enumerate(edges)};cross=list(combinations([d-19 for d in sites],2))
    orig={tuple(c):(l,h) for c,l,h in rows}
    # Tighten each neighbor-sum bound by its complement using sum A(u)=sum d(u)^2.
    maxes={};mins={};square=sum(d*d for d in degrees)
    for d in sites:
        i=d-19;key=tuple(D[q]*int(i==p)+D[p]*int(i==q) for p,q in edges);lo,hi=orig[key]
        maxes[d]=hi;mins[d]=lo
    for d in sites:
        i=d-19;key=[D[q]*int(i==p)+D[p]*int(i==q) for p,q in edges]
        rows.append((key,max(mins[d],square-sum(maxes.values())+maxes[d]),min(maxes[d],square-sum(mins.values())+mins[d])))
    for j,b in enumerate(ub):rows.append(([int(j==i) for i in range(len(ub))],0,b))
    cuts=[]
    for c,l,h in rows:
        fixed=sum(c[ids[d-19,d-19]]*(d*n[d-19]) for d in sites)
        coeff=[2*c[ids[p,q]]-c[ids[p,p]]-c[ids[q,q]] for p,q in cross]
        cuts.append(([(i,v) for i,v in enumerate(coeff) if v],2*l-fixed,2*h-fixed))
    parity=[([i for i,e in enumerate(cross) if d-19 in e],n[d-19]*d%2) for d in sites]
    return cuts,parity,[ub[ids[p]] for p in cross]


def solve(n,budget,tree=None):
    cuts,parity,bounds=ceilings(n);nodes=0
    def branch(L,H,proof):
        nonlocal nodes;nodes+=1
        if nodes>budget:raise TimeoutError
        while True:
            old=(tuple(L),tuple(H))
            for row,l,h in cuts:
                minv=sum(c*(L[i] if c>0 else H[i]) for i,c in row)
                maxv=sum(c*(H[i] if c>0 else L[i]) for i,c in row)
                if minv>h or maxv<l:return False
                # Use the bounds from the beginning of this constraint.
                limits=[(i,c,L[i],H[i]) for i,c in row]
                for i,c,lo,hi in limits:
                    if c<0:
                        lo1=-(h-minv+c*hi);hi1=-(l-maxv+c*lo);v=-c
                    else:
                        lo1=l-maxv+c*hi;hi1=h-minv+c*lo;v=c
                    L[i]=max(L[i],-((-lo1)//v));H[i]=min(H[i],hi1//v)
                    if L[i]>H[i]:return False
            for row,p in parity:
                unknown=[i for i in row if L[i]!=H[i]]
                q=(p-sum(L[i] for i in row if L[i]==H[i]))%2
                if not unknown and q:return False
                if len(unknown)==1:
                    i=unknown[0];L[i]+=(q-L[i])%2;H[i]-=(H[i]-q)%2
                    if L[i]>H[i]:return False
            if old==(tuple(L),tuple(H)):break
        free=[j for j in range(len(L)) if L[j]<H[j]]
        if not free:return True
        i=min(free,key=lambda j:H[j]-L[j]);mid=(L[i]+H[i])//2;lr=list(L);hl=list(H);hl[i]=mid;lr[i]=mid+1
        left=right=None
        if proof is not None:
            left={};right={};proof.update(split=[i,mid],left=left,right=right)
        return branch(L.copy(),hl,left) or branch(lr,H.copy(),right)
    try:return ('FEASIBLE' if branch([0]*len(bounds),bounds,tree) else 'EXCLUDED'),nodes
    except TimeoutError:return 'BUDGET',nodes


def main():
    cli=argparse.ArgumentParser();cli.add_argument('histograms',type=Path);cli.add_argument('output',type=Path);cli.add_argument('--budget',type=int,default=100000);cli.add_argument('--trees',type=Path);a=cli.parse_args();trees={}
    data=json.loads(a.histograms.read_text());total=Counter()
    with a.output.open('w') as f:
        print('n19 n20 n21 n22 n23 result nodes',file=f)
        for key,record in data.items():
            if record['type']!='pending':continue
            n=tuple(map(int,key.split(',')));tree={} if a.trees else None;status,nodes=solve(n,a.budget,tree);assert status!='FEASIBLE',(key,status)
            print(*n,status,nodes,file=f,flush=True);total[status]+=1
            if a.trees and status=='EXCLUDED':trees[key]=tree
    if a.trees:a.trees.write_text(json.dumps(trees,separators=(',',':'))+'\n')
    print(dict(total))
if __name__=='__main__':main()

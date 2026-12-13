"""Check a split certificate using exact finite domains and independently computed affine forms."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import argparse,json
from degree_pairs import model


def conditions(n):
    degrees=[d for d,c in enumerate(n,19) for _ in range(c)];m=sum(degrees)//2
    edges,cap,rows,ok=model(n,m);assert ok
    pairs=[e for e in edges if e[0]!=e[1]];active=[i for i,num in enumerate(n) if num]
    def double_blocks(v):
        # Return twice each block size under the row degree equations.
        cross=dict(zip(pairs,v));result=[]
        for i,j in edges:
            if i!=j:result.append(2*cross[i,j]);continue
            result.append((19+i)*n[i]-sum(t for e,t in cross.items() if i in e))
        return result
    rad=sum(v*v for v in degrees);neighbors=[]
    for i in active:
        coeff=[(19+j)*(k==i)+(19+k)*(j==i) for k,j in edges]
        neighbors.append(next((c,a,b) for c,a,b in rows if c==coeff))
    for c,l,h in neighbors:
        others=[(a,b) for co,a,b in neighbors if co!=c]
        rows.append((c,max(l,rad-sum(b for _,b in others)),min(h,rad-sum(a for a,_ in others))))
    for j,maximum in enumerate(cap):rows.append(([int(i==j) for i in range(len(cap))],0,maximum))
    zero=[0]*len(pairs);base=double_blocks(zero);directions=[]
    for k in range(len(pairs)):
        unit=list(zero);unit[k]=1;directions.append([b-a for a,b in zip(base,double_blocks(unit))])
    result=[]
    for c,l,h in rows:
        k=sum(x*y for x,y in zip(c,base));co=[sum(x*y for x,y in zip(c,dir)) for dir in directions]
        result.append(([(i,v) for i,v in enumerate(co) if v],2*l-k,2*h-k))
    odds=[([j for j,e in enumerate(pairs) if i in e],(19+i)*n[i]%2) for i in active]
    return [set(range(n[i]*n[j]+1)) for i,j in pairs],result,odds


def propagate(sets,rows,parity):
    while True:
        before=sum(map(len,sets))
        for terms,l,h in rows:
            ranges={i:(min(k*min(sets[i]),k*max(sets[i])),max(k*min(sets[i]),k*max(sets[i]))) for i,k in terms}
            low=sum(x for x,_ in ranges.values());high=sum(y for _,y in ranges.values())
            if low>h or high<l:return False
            for i,k in terms:
                a,b=ranges[i];sets[i]={v for v in sets[i] if l<=high-b+k*v and low-a+k*v<=h}
                if not sets[i]:return False
        for indices,residue in parity:
            for i in indices:
                other={0}
                for j in indices:
                    if j!=i:other={(s+t)%2 for s in other for t in {v%2 for v in sets[j]}}
                sets[i]={v for v in sets[i] if (residue-v)%2 in other}
                if not sets[i]:return False
            if not indices and residue:return False
        if sum(map(len,sets))==before:return True


def validate(n,tree):
    domains,rows,parity=conditions(n)
    def node(sets,t):
        if any(not s for s in sets) or not propagate(sets,rows,parity):return
        assert t,'A purported leaf has unrefuted assignments'
        j,k=t['split'];assert 0<=j<len(sets)
        for name,part in (('left',{v for v in sets[j] if v<=k}),('right',{v for v in sets[j] if v>k})):
            revised=sets.copy();revised[j]=part;node(revised,t[name])
    node(domains,tree)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('points',type=Path);ap.add_argument('trees',type=Path);z=ap.parse_args()
    points=json.loads(z.points.read_text());trees=json.loads(z.trees.read_text());assert set(trees)=={k for k,v in points.items() if v['type']=='pending'}
    for key,t in trees.items():validate(tuple(map(int,key.split(','))),t)
    print(len(trees),'integer-negative systems verified by independent finite-domain and parity replay')

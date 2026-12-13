"""Exhaust the interacting labeled triple blocks and secondary budgets for selected populations."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import argparse,os
from check_regular_exterior import catalog,donor_options,base,parameters,subgraph_size,mono_five,P,D,TARGET


def test(folder,d,t,c):
    groups=[];n=4
    for z in t:groups.append(tuple(range(n,n+z-1)));n+=z-1
    fives=[set(q) for q in combinations(range(4,n),5)];all_five=(1<<len(fives))-1;blocks=[]
    for p,(i,j) in enumerate(P):
        sz1,sz2=len(groups[i]),len(groups[j]);size=c[5-p];table=donor_options(folder,size,sz1,sz2);options=[]
        for mask,templates in table.items():
            e=[(u,v) for x,u in enumerate(groups[i]) for y,v in enumerate(groups[j]) if mask>>(x*sz2+y)&1]
            coverage=sum(1<<k for k,q in enumerate(fives) if any(u in q and v in q for u,v in e))
            costs={}
            for h,_,trace in templates:
                left=sum(max(0,sum(z==v for _,z in e)-1) for v in groups[j])+sum(w&7==7 for w in trace) if sz1==3 else 0
                right=sum(max(0,sum(z==u for z,_ in e)-1) for u in groups[i])+sum((w>>sz1)&7==7 for w in trace) if sz2==3 else 0
                key=(left,right);value=(2*size-19)*(D//h);costs[key]=max(costs.get(key,-10**12),value)
            for (x,y),v in costs.items():
                if any((a,b)!=(x,y) and a<=x and b<=y and z>=v for (a,b),z in costs.items()):continue
                options.append((v,x,y,coverage,mask))
        blocks.append((p,i,j,options))
    maxima=[max(v[0] for v in o) for _,_,_,o in blocks];slack=sum(maxima)-TARGET
    blocks=[(p,i,j,sorted([z for z in o if z[0]>=top-slack],reverse=True)) for (p,i,j,o),top in zip(blocks,maxima)]
    blocks.sort(key=lambda z:len(z[-1]));remaining=[0]*7;possible=[0]*7
    for k in range(5,-1,-1):
        ops=blocks[k][-1];remaining[k]=remaining[k+1]+max(z[0] for z in ops);possible[k]=possible[k+1]
        for z in ops:possible[k]|=z[3]
    masks=[0]*6;acc=[0]*4;visits=leaves=0
    def walk(k,score,covered):
        nonlocal visits,leaves
        visits+=1
        if score+remaining[k]<TARGET or (covered|possible[k])!=all_five:return False
        if k==6:
            leaves+=1;a,g=base(t,masks);full=(1<<len(a))-1;b=[full^nb^(1<<v) for v,nb in enumerate(a)]
            for use,opp,degree in ((a,b,42-d),(b,a,d)):
                for quad in combinations(range(len(a)),4):
                    mask=sum(1<<x for x in quad)
                    if subgraph_size(use,mask)!=6:continue
                    load=sum(max(0,(nb&mask).bit_count()-2) for v,nb in enumerate(opp) if v not in quad)
                    if load>4*degree-66:return False
            return True
        p,i,j,opts=blocks[k]
        for val,x,y,cov,m in opts:
            if score+val+remaining[k+1]<TARGET:break
            if acc[i]+x>4*d-72 or acc[j]+y>4*d-72:continue
            acc[i]+=x;acc[j]+=y;masks[p]=m
            if walk(k+1,score+val,covered|cov):return True
            acc[i]-=x;acc[j]-=y
        return False
    ok=walk(0,0,0);return ok,visits,leaves


def replay(folder,regular,ids):
    rows=Path(regular).read_text().splitlines()
    for i in ids:
        d,*raw=map(int,rows[i].split());ok,n,leaf=test(folder,d,raw[:4],raw[4:]);assert not ok
        print(f'joint secondary four-clique row {i} fully excluded after {n} check nodes and {leaf} complete candidate cores',flush=True)

if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('regular');q.add_argument('ids',nargs='+',type=int);q.add_argument('--catalog',default=os.environ.get('RAMSEY_CATALOG'));a=q.parse_args()
    if not a.catalog:q.error('provide --catalog or set RAMSEY_CATALOG')
    replay(a.catalog,a.regular,a.ids)

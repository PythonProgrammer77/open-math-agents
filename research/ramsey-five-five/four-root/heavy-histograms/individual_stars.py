"""Pair the two colors locally at every exact neighbor-degree composition."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import argparse,json
from star_budget import MAX
from joint_stars import Solver,replay
from profile_counts import profiles_for

def make(n):
    C=[i for i,v in enumerate(n) if v];P=[(i,j) for i in C for j in C if i<=j];L=(n[2]-11*(n[0]+n[4]))//2
    vars=[];rows=[];W={i:[] for i in C};stars={(b,i):[] for i in C for b in (0,1)}
    def variable(bound):idx=len(vars);vars.append(bound);return idx
    def add(terms,l,h):
        row={}
        for j,x in terms:
            if x:row[j]=row.get(j,0)+x
        row={i:x for i,x in row.items() if x}
        if row or l is not None and l>0 or h is not None and h<0:rows.append((l,h,row))
    reddef=variable(L);redcost=[(reddef,-1)];bluecost=[(reddef,1)];totaldef=[]
    for i,r,b,t,pr,pb in profiles_for(n):
        w=variable(n[i]);W[i].append((w,r));totaldef.append((w,MAX[i]+MAX[4-i]-t));assign=[]
        for color,options in ((0,pr),(1,pb)):
            cells=[]
            for p,val in options:
                x=variable(n[i]);stars[color,i].append((x,p));cells.append((x,val))
                (bluecost if color else redcost).append((x,MAX[4-i if color else i]-val))
            add([(x,1) for x,v in cells]+[(w,-1)],0,0);assign.append(cells)
        red,blue=assign
        for k in sorted({val for _,val in red}):
            smallblue=[(x,1) for x,val in blue if val<t-k]
            if smallblue:add([(x,1) for x,val in red if val<=k]+smallblue+[(w,-1)],None,0)
    add(totaldef,L,L)
    for i in C:add([(w,1) for w,r in W[i]],n[i],n[i])
    for i,j in P:
        if i!=j:
            add([(w,r[j]) for w,r in W[i]]+[(w,-r[i]) for w,r in W[j]],0,0)
            for b in (0,1):
                add([(x,p[j]) for x,p in stars[b,i]]+[(x,-p[i]) for x,p in stars[b,j]],0,0)
    for h in range(1,len(C)+1):
        for group in combinations(C,h):
            nv=sum(n[i] for i in group);M=comb(nv,2);miss=sum(comb((nv+k)//4,2) for k in range(4))
            add([(w,sum(r[j] for j in group)) for i in group for w,r in W[i]],2*miss,2*(M-miss))
    # Every same-color heavy two-edge path ends on an opposite-colored pair.
    # For each pair of endpoint classes its number of centers is at most four.
    for j,k in P:
        if j==k and n[j]<2:continue
        scale=2 if j==k else 1;N=n[j]*(n[k]-(j==k))
        for b in (0,1):
            for centers in ([i] for i in C if n[i]-(j==i)-(k==i)<4):
                i=centers[0];lim=max(0,n[i]-(j==i)-(k==i))
                loads=[(x,scale*(comb(p[j],2) if j==k else p[j]*p[k])) for x,p in stars[b,i]]
                add(loads+[(w,(-lim if b else lim)*r[k]) for w,r in W[j]],None,0 if b else lim*N)
            loads=[(x,scale*(comb(p[j],2) if j==k else p[j]*p[k])) for i in C for x,p in stars[b,i]]
            add(loads+[(w,(-4 if b else 4)*r[k]) for w,r in W[j]],None,0 if b else 4*N)
    add(redcost,None,0);add(bluecost,None,L);add([(reddef,1)],0,L)
    return vars,rows

def main():
    p=argparse.ArgumentParser();p.add_argument('star',type=Path);p.add_argument('joint',type=Path);p.add_argument('certificate',type=Path);p.add_argument('--verify',action='store_true');p.add_argument('--output',type=Path);p.add_argument('--range',nargs=2,type=int);a=p.parse_args()
    r0={tuple(map(int,z.split()[:5])):list(map(int,z.split()[-1].split(','))) for z in a.star.read_text().splitlines()[1:] if z.split()[-1]!='-'}
    data=[(tuple(map(int,z.split()[:5])),int(z.split()[-1])) for z in a.joint.read_text().splitlines()[1:] if z.split()[-2]=='OPEN']
    if a.range:data=data[a.range[0]:a.range[1]]
    db=json.loads(a.certificate.read_text()) if a.verify else {};counter=Counter();attempts=0;seen=set()
    out=a.output.open('w') if a.output else None
    if out:print('n19 n20 n21 n22 n23 status first_surviving_red_deficit',file=out)
    for n,first in data:
        choices=[first]+[v for v in r0[n] if v!=first];key=','.join(map(str,n));seen.add(key)
        u,rows=make(n);last=rows[-1][2];solver=None if a.verify else Solver(u,rows);docs=db[key] if a.verify else []
        survivor=None
        for i,v in enumerate(choices):
            rows[-1]=(v,v,last)
            if a.verify:d=docs[i];replay(u,rows,d)
            else:d=solver.get(u,rows,v);docs.append(d)
            attempts+=1
            if d[0]=='primal':survivor=v;counter[n[0]+n[4]]+=1;break
        assert len(docs)==i+1
        if not a.verify:db[key]=docs
        if out:print(*n,'OPEN' if survivor is not None else 'EXCLUDED',survivor if survivor is not None else '-',file=out,flush=True)
    if out:out.close()
    assert seen==set(db)
    if not a.verify:a.certificate.write_text(json.dumps(db,separators=(',',':'))+'\n')
    print(len(data),'histograms;',attempts,'site-deficit systems;',sum(counter.values()),'retained',dict(sorted(counter.items())))
if __name__=='__main__':main()

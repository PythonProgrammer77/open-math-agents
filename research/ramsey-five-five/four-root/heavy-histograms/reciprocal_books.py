"""Pair the two colors locally at every exact neighbor-degree composition."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import argparse,json
from star_budget import MAX,cap
from joint_stars import Solver,replay
from profile_counts import profiles_for

def make(n,typed=False,integer_diagonal=False):
    C=[i for i,v in enumerate(n) if v];P=[(i,j) for i in C for j in C if i<=j];L=(n[2]-11*(n[0]+n[4]))//2
    vars=[];rows=[];W={i:[] for i in C};stars={(b,i):[] for i in C for b in (0,1)}
    full_stars={(b,i):[] for i in C for b in (0,1)}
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
                if typed:full_stars[color,i].append((x,p,b if color else r))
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
    for j,k in P:
        if j==k and n[j]<2:continue
        factor=2 if j==k else 1
        total=n[j]*(n[k]-(j==k))
        corr=(19+j)+(19+k)-41
        edge=[(w,a[k]) for w,a in W[j]]
        path=[(w,factor*(comb(a[j],2) if j==k else a[j]*a[k])) for i in C for w,a in W[i]]
        heavy=[[(z,p[k]) for z,p in stars[b,j]] for b in (0,1)]
        # Each light own-color codegree is at least the larger endpoint degree
        # minus 18, because an exclusive red/blue neighbor cell induces (4,4).
        loR=max(19+j,19+k)-18;loB=max(23-j,23-k)-18
        add(path+[(v,corr*a) for v,a in edge]+[(v,-4*a) for group in heavy for v,a in group],None,(9+corr)*total)
        add(path+[(v,(corr-loR+loB)*a) for v,a in edge]+[(v,-(10-loR)*a) for v,a in heavy[0]]+[(v,-(10-loB)*a) for v,a in heavy[1]],(loB+corr)*total,None)
    # Couple the exact surplus of each heavy edge above codegree ten at both
    # endpoints; a light edge contributes its shortfall from codegree nine.
    bounds_data=json.loads((Path(__file__).resolve().parent/'own-codegrees.json').read_text())
    byrole={}
    for (b,i),cells in stars.items():
        for x,p in cells:byrole.setdefault((b,i,p),[]).append(x)
    surplus={};heavycount={};miss={};load={}
    for (b,i,p),xs in byrole.items():
        h=sum(p)
        if h>=3:
            ds=sorted((23-j if b else 19+j) for j in C for _ in range(p[j]))
            own=23-i if b else 19+i
            lim=bounds_data[','.join(map(str,[own,*ds]))]
        else:lim=13*h
        if lim<0:
            add([(x,1) for x in xs],0,0);continue
        extra=[]
        for j in C:
            if not p[j]:continue
            z=variable(3*p[j]*n[i]);surplus.setdefault((b,i,j),[]).append((z,1))
            heavycount.setdefault((b,i,j),[]).extend((x,p[j]) for x in xs)
            add([(z,1)]+[(x,-3*p[j]) for x in xs],None,0)
            extra.append((z,1))
        if lim<13*h:add(extra+[(x,-(lim-10*h)) for x in xs],None,0)
    for j,k in P:
        if j==k and n[j]<2:continue
        scale=1+(j==k);N=n[j]*(n[k]-(j==k));er=[(w,a[k]) for w,a in W[j]]
        corr=(19+j)+(19+k)-41
        path=[(w,scale*(comb(a[j],2) if j==k else a[j]*a[k])) for i in C for w,a in W[i]]
        pair_extra=[];weight=[]
        for b in (0,1):
            Z=surplus.get((b,j,k),[]);H=heavycount.get((b,j,k),[])
            if j!=k:add(Z+[(v,-z) for v,z in surplus.get((b,k,j),[])],0,0)
            low=max(23-j,23-k)-18 if b else max(19+j,19+k)-18
            deficit=variable((9-low)*N)
            add([(deficit,1)]+[(v,(9-low)*z) for v,z in H]+[(v,(1 if b else -1)*(9-low)*z) for v,z in er],None,(9-low)*N if b else 0)
            e=H+Z+[(deficit,-1)];pair_extra.extend(e)
            load[b,j,k]=[(v,(-9 if b else 9)*c) for v,c in er]+e
            # The omitted constant in the blue load is 9*N.
        add(path+[(w,corr*z) for w,z in er]+[(v,-z) for v,z in pair_extra],(9+corr)*N,(9+corr)*N)
    heavy_load={}
    for j,k in P:
        if j==k and n[j]<2:continue
        for color in (0,1):
            key=(color,j,k);heavy_load[key]=[(v,10*a) for v,a in heavycount.get(key,[])]+surplus.get(key,[])
    if integer_diagonal:
        for i in C:
            if n[i]<2:continue
            edges=[(w,r[i]) for w,r in W[i]]
            half=variable(comb(n[i],2));add(edges+[(half,-2)],0,0)
            for color in (0,1):
                for group,max_p in ((heavycount,4),(surplus,12)):
                    vals=group.get((color,i,i),[]);half=variable(n[i]*max_p//2)
                    add(vals+[(half,-2)],0,0)
    if typed:
        from triangle_flags import add_flags
        add_flags(n,full_stars,load,heavy_load,variable,add)
    total_red=[]
    for i in C:
        hdr=[(w,t) for w,r in W[i] for t in [comb(23-i,2)-sum(z*(19+j) for j,z in enumerate(n))//2+sum(a*(19+j) for j,a in enumerate(r))]]
        red=[];blue=[];nb=0
        for j in C:
            if i==j and n[i]<2:continue
            j0,k0=sorted((i,j))
            red.extend(load[0,j0,k0]);blue.extend(load[1,j0,k0]);nb+=n[j0]*(n[k0]-(j0==k0))
        capr=[(x,-2*cap(i,p)) for x,p in stars[0,i]]
        capb=[(x,-2*cap(4-i,p[::-1])) for x,p in stars[1,i]]
        add(red+capr,None,0);add(blue+capb,None,-9*nb)
        add(red+blue+[(w,-2*t) for w,t in hdr],-9*nb,-9*nb)
        total_red.extend(red)
    redmax=sum(v*q for v,q in zip(n,MAX))
    add(total_red+[(reddef,2)],2*redmax,2*redmax)
    add(redcost,None,0);add(bluecost,None,L);add([(reddef,1)],0,L)
    return vars,rows

def main():
    p=argparse.ArgumentParser();p.add_argument('star',type=Path);p.add_argument('joint',type=Path);p.add_argument('certificate',type=Path);p.add_argument('--verify',action='store_true');p.add_argument('--typed',action='store_true');p.add_argument('--output',type=Path);p.add_argument('--range',nargs=2,type=int);a=p.parse_args()
    r0={tuple(map(int,z.split()[:5])):list(map(int,z.split()[-1].split(','))) for z in a.star.read_text().splitlines()[1:] if z.split()[-1]!='-'}
    data=[(tuple(map(int,z.split()[:5])),int(z.split()[-1])) for z in a.joint.read_text().splitlines()[1:] if z.split()[-2]=='OPEN']
    if a.range:data=data[a.range[0]:a.range[1]]
    db=json.loads(a.certificate.read_text()) if a.verify else {};counter=Counter();attempts=0;seen=set()
    out=a.output.open('w') if a.output else None
    if out:print('n19 n20 n21 n22 n23 status first_surviving_red_deficit',file=out)
    for n,first in data:
        choices=[first]+[v for v in r0[n] if v!=first];key=','.join(map(str,n));seen.add(key)
        u,rows=make(n,a.typed);last=rows[-1][2];solver=None if a.verify else Solver(u,rows);docs=db[key] if a.verify else []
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

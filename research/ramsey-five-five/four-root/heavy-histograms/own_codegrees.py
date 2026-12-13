"""Certify three- and four-heavy codegree sums by opposite-clique populations."""
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from pathlib import Path
from math import floor
import argparse,json
from joint_stars import Solver,replay
RAMSEY={(3,3):6,(3,4):9,(3,5):14,(4,4):18,(4,5):25}
def ramsey(a,b):
    a,b=sorted((a,b))
    if a==1:return 1
    if a==2:return b
    return RAMSEY[a,b]
def make(deg,D,match):
    h=len(D);q=range(h);base=range(h+1);u=h
    labels=[(red,mask) for red in (0,1) for mask in range(1<<h)]
    U=[42-deg if not red else deg-h for red,mask in labels]+[13*h]
    rows=[]
    def add(a,lo,hi):
        row={i:v for i,v in enumerate(a) if v}
        if row or lo is not None and lo>0 or hi is not None and hi<0:rows.append((lo,hi,row))
    def edge(i,j):return i==u or j==u
    def hit(red,m,z):return red if z==u else ((m>>z)&1)
    for red,sz in ((0,42-deg),(1,deg-h)):add([int(r==red) for r,m in labels],sz,sz)
    for i in q:
        add([hit(r,m,i) for r,m in labels],D[i]-1,D[i]-1)
        add([r*hit(r,m,i) for r,m in labels],10,13)
    for A in range(1<<(h+1)):
        rr=[i for i in base if A>>i&1]
        if any(not edge(i,j) for i,j in combinations(rr,2)):continue
        for B in range(1<<(h+1)):
            if A&B or A==B==0:continue
            bb=[i for i in base if B>>i&1]
            if any(edge(i,j) for i,j in combinations(bb,2)):continue
            fixed=sum(all(edge(i,z) for i in rr) and all(not edge(i,z) for i in bb) for z in base if not((A|B)>>z&1))
            upper=ramsey(5-len(rr),5-len(bb))-1-fixed
            add([int(all(hit(r,m,i) for i in rr) and all(not hit(r,m,i) for i in bb)) for r,m in labels],None,upper)
    for i,j in combinations(q,2):
        masks=[int(not(m>>i&1 or m>>j&1)) for r,m in labels]
        add(masks,None,(13 if (i,j) in match else 9)-(h-2))
        for k in q:
            if k in (i,j):continue
            add([v-int(v and not(m>>k&1)) for v,(r,m) in zip(masks,labels)],None,8)
    A=[r*m.bit_count() for r,m in labels];add(A+[-1],0,0)
    return U,rows,A

def matchings(h):
    if h==3:return [((i,j),) for i,j in combinations(range(3),2)]
    return [((0,i),tuple(j for j in range(1,4) if j!=i)) for i in range(1,4)]
def main():
    cli=argparse.ArgumentParser();cli.add_argument('archive',type=Path);cli.add_argument('--verify',action='store_true');cli.add_argument('--output',type=Path);a=cli.parse_args()
    db=json.loads(a.archive.read_text()) if a.verify else {};result={};stats=Counter();seen=set()
    for h in (3,4):
        for d in range(19,24):
            for D in combinations_with_replacement(range(19,24),h):
                key=','.join(map(str,(d,*D)));seen.add(key);records=db[key] if a.verify else []
                for j,m in enumerate(matchings(h)):
                    U,rows,obj=make(d,D,m);last=rows[-1][2]
                    if a.verify:
                        b,cert=records[j]
                    else:
                        import numpy as np
                        solver=Solver(U,rows)
                        ix=np.arange(len(obj),dtype=np.int32);solver.h.changeColsCost(len(ix),ix,-np.array(obj,dtype=float));solver.h.run()
                        if solver.h.getModelStatus()==solver.hs.HighsModelStatus.kInfeasible:b=-1
                        else:
                            assert solver.h.getModelStatus()==solver.hs.HighsModelStatus.kOptimal
                            b=min(13*h,floor(-solver.h.getObjectiveValue()+1e-7))
                        if b==13*h:cert=None
                        else:
                            need=0 if b<0 else b+1
                            rows[-1]=(need,need,last);cert=solver.get(U,rows,need)
                            assert cert[0]=='dual'
                        records.append((b,cert))
                    if b<13*h:
                        need=0 if b<0 else b+1;rows[-1]=(need,need,last);replay(U,rows,cert)
                    else:assert b==13*h and cert is None
                assert len(records)==3
                if not a.verify:db[key]=records
                lim=max(z[0] for z in records);result[key]=lim
                simple=min(13*h,2*d+sum(D)-76 if h==4 else d+sum(D)-41)
                stats['inadmissible'if lim<0 else 'tighter' if lim<simple else 'other']+=1
    assert seen==set(db)
    if not a.verify:a.archive.write_text(json.dumps(db,separators=(',',':'))+'\n')
    if a.output:a.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(len(result),'colored degree/star types;',dict(stats))
if __name__=='__main__':main()

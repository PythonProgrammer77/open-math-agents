"""Seek integer ambient edges, reciprocal stars, class deficits, and within-class heavy parity."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import argparse,json
from star_budget import columns
from joint_stars import model,Solver,replay

def extended(n):
    ub,rows=model(n);cl=[i for i,z in enumerate(n) if z]
    num_edges=len(cl)*(len(cl)+1)//2;idx=num_edges+2*len(cl);par={(b,j):{} for b in (0,1) for j in cl}
    for b in (0,1):
        for i,r,c,a in columns(n[::-1] if b else n):
            phys=4-i if b else i
            if r[i]:par[b,phys][idx]=r[i]
            idx+=1
    assert idx==len(ub);tail=rows.pop()
    for (b,i),row in par.items():
        if row:
            row[len(ub)]=-2;ub.append(n[i]*2);rows.append((0,0,row))
    rows.append(tail);return ub,rows

def seek(ub,rows,cands,seconds):
    from highspy import HighsStatus,HighsVarType,HighsModelStatus
    import numpy as np
    setup=Solver(ub,rows);h=setup.h
    h.setOptionValue('presolve','on');h.setOptionValue('time_limit',seconds)
    h.changeColsIntegrality(len(ub),np.arange(len(ub),dtype=np.int32),np.full(len(ub),HighsVarType.kInteger,dtype=np.uint8))
    report=[]
    for r in cands:
        rows[-1]=(r,r,rows[-1][2]);h.changeRowBounds(len(rows)-1,r,r);h.run();st=h.getModelStatus();report.append(str(st))
        if st==HighsModelStatus.kOptimal:
            xs=h.getSolution().col_value;doc=['primal',[(j,int(round(x)),1) for j,x in enumerate(xs) if x>0.5]]
            replay(ub,rows,doc);return r,doc[1],report
    return None,None,report

def main():
    cli=argparse.ArgumentParser();cli.add_argument('first',type=Path);cli.add_argument('second',type=Path);cli.add_argument('output',type=Path);cli.add_argument('--seconds',type=float,default=2);a=cli.parse_args()
    cands={tuple(map(int,z.split()[:5])):[int(x) for x in z.split()[-1].split(',')] for z in a.first.read_text().splitlines()[1:] if z.split()[-1]!='-'}
    hist=Counter();records=0
    with a.output.open('w') as f:
        for line in a.second.read_text().splitlines()[1:]:
            z=line.split()
            if z[-2]!='OPEN':continue
            n=tuple(map(int,z[:5]));ub,rows=extended(n);choices=cands[n];first=int(z[-1]);choices=[first]+[v for v in choices if v!=first]
            r,x,st=seek(ub,rows,choices,a.seconds);hist['integer' if x else ('infeasible_solver' if all(s.endswith('kInfeasible') for s in st) else 'unknown')]+=1;records+=1
            print(json.dumps([n,r,x,st],separators=(',',':')),file=f,flush=True)
    print(records,dict(hist))
if __name__=='__main__':main()

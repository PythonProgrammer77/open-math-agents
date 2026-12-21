"""Generate Fourier cuts by separation and export a small exact LP for independent replay."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations_with_replacement
import json,sys
import numpy as np
from scipy.optimize import linprog
from PencilLP import model

def run(d,t):
    w,raw=model(d,t); print('model built',len(w),len(raw),flush=True)
    ids=[];rows=[]
    for j,row in raw:
        if min(row)>=0:continue
        s=max(abs(x) for x in row)
        ids.append(j);rows.append(np.array(row,dtype=float)/s)
    R=np.stack(rows);shapes=list(combinations_with_replacement(range(9),t))
    chosen={i for i,j in enumerate(ids) if sum(x>0 for x in shapes[j])<=2}
    for epoch in range(90):
        ix=sorted(chosen);a=R[ix];sol=linprog(-np.ones(len(w)-1),A_ub=-a[:,1:],b_ub=a[:,0],
                              bounds=(0,None),method='highs',options={'time_limit':50})
        if sol.status==3:
            chosen.update(i for i,j in enumerate(ids) if sum(x>0 for x in shapes[j])<=3+epoch);continue
        if not sol.success:print(sol.message,flush=True);break
        x=np.r_[1,sol.x];v=R@x;bad=[i for i in np.argsort(v)[:80] if i not in chosen and v[i]<-1e-8]
        print('separation',epoch,len(ix),'size bound numerical',x.sum(),'minimum',v.min(),'new',len(bad),flush=True)
        if bad:chosen.update(bad);continue
        active={ix[k] for k,s in enumerate(sol.ineqlin.marginals) if s<-1e-8}
        print('dual support',len(active),flush=True)
        eq={ids[k] for k in active}
        def terms(r):
            return ' '.join(f'{"+" if v>0 else "-"} {abs(v)} x{i}' for i,v in enumerate(r,1) if v)
        with (d/f'pencil-{t}-cut.lp').open('w') as f:
            print('Maximize\n obj: '+terms([1]*(len(w)-1))+'\nSubject To',file=f)
            for j,r in raw:
                if j in eq:print(f' r{j}: {terms(r[1:])} >= {-r[0]}',file=f)
            print('End',file=f)
        break
if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]))

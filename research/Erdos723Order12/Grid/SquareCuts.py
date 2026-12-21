"""Eliminate the loop-pair variables to get universal integer linear inequalities on subset counts."""
from collections import Counter
from itertools import product
from SquareFlags import populations
from pathlib import Path
import json


class Form(dict):
    def __add__(a,b):
        if not b:return a
        c=Form(a)
        for k,v in b.items():
            c[k]=c.get(k,0)+v
            if not c[k]:del c[k]
        return c
    def __sub__(a,b):return a+b*(-1)
    def __mul__(a,b):return Form((k,v*b) for k,v in a.items() if b)
    def at(a,rows):return sum(v*rows[j][t] for (j,t),v in a.items())


def ordinary(layers,side):
    rows=[]
    for row in layers:
        c=Counter()
        for e,t,v in row:c[t+side*e]+=v
        rows.append(c)
    return rows


def weight_floor(k,kind):
    if k<=0:return 0
    base={'row':[0,13,25,36,46,55],'kernel':[0,24,36,46,55]}[kind]
    return base[k] if k<len(base) else base[-1]+k+1-len(base)


def squares(rows,rank,use_field=True,plane_weights=False):
    n=len(rows)-1;h=n-rank
    zero=Form()
    def pop(j,t):return Form({(j,t):1}) if 0<=t<=h else zero
    def best(choices,maximize):
        return (max if maximize else min)(choices,key=lambda a:a.at(rows))
    flags=[]
    for j in range(n):
        by={-1:zero};v=zero
        for t in range(h+1):
            v=v+pop(j,t)*(n-j)-pop(j+1,t)*(j+1);by[t]=v
        flags.append(by)
    result=[]
    for j in range(n-1):
        # All valid inequalities involving twice the loop-pair count A_t.
        m=n-j;lo={-1:[zero]};hi={-1:[zero]};inc={}
        for t in range(h+1):
            p=pop(j,t);top=pop(j+2,t)
            f=flags[j][t];non=p*m-f
            z=flags[j+1][t]*(j+1);base=non*(m-1)-z
            l=top*(j+2)-flags[j+1][t-1]
            floor=lambda s,k: int(s.at(rows)//k.at(rows)) if k.at(rows)>0 else 0
            k=floor(f,p);b=floor(l,top)
            codim=rank-j+t
            lo[t]=[zero,f*(2*k)-p*(k*(k+1))]
            min_support=weight_floor(codim,'row' if rank==79 else 'kernel') if plane_weights else codim
            min_top=weight_floor(t,'kernel' if rank==79 else 'row') if plane_weights else t
            hi[t]=[f*max(0,m-min_support-1)]
            lo[t-1]+=[zero-base,l*(2*b)-top*(b*(b+1))-base]
            hi[t-1].append(l*max(0,j+1-min_top)-base)
            classes=(3**max(0,codim)-1)//2
            u=floor(non,p*classes) if use_field else 0
            inc[t]=f*(m-1)-z+non*(2*u)-p*(classes*u*(u+1))
        chosen=zero
        for t in range(-1,h+1):
            if t>=0:lo[t].append(chosen+inc[t])
            chosen=best(lo[t],True)
            margin=best(hi[t],False)-chosen
            if margin.at(rows)<0:result.append((j,t,margin))
    return result


if __name__=='__main__':
    layers=populations();out=[]
    for side in (0,1):
        rows=ordinary(layers,side)
        for field in (False,True):
            bad=squares(rows,79-side,field)
            print(side,'finite-field class bound',field,'cuts',len(bad),'layers',len({j for j,t,c in bad}))
            if field:
                for j,t,c in bad:
                    out.append(dict(side=side,j=j,t=t,value=c.at(rows),coefficients=[(*key,v) for key,v in sorted(c.items())]))
    if out:
        winner=min(out,key=lambda c:(len(c['coefficients']),abs(c['value'])))
        print('shortest',winner)
        (Path(__file__).resolve().parent/'square-witness-cut.json').write_text(json.dumps(winner,separators=(',',':'))+'\n')

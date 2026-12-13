"""Exact finite-incidence constraints for the two global directed mixed-face moments."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import sys
import os
HERE=Path(__file__).resolve().parent
PARENT=Path(os.environ.get("RAMSEY_FOUR_ROOT",HERE/"../../../../coord/ramsey-structure/four-root"))
sys.path.insert(0,str(PARENT.parent/'numerics'))
import numpy as np
import highspy as hs

def build(level):
    edges=sorted({tuple(map(int,line.split()))[:3] for line in (HERE/'moment-links.tsv').read_text().splitlines()})
    faces=[tuple(map(int,line.split())) for line in (HERE/'moment-faces.tsv').read_text().splitlines()]
    rows={};names=[];caps=[];col=[]
    def addrow(k,l,u):
        assert k not in rows;rows[k]=(l,u)
    for key,num in [('red',430),('blue',473),('tri3',8643)]:addrow(key,num,num)
    addrow('red-tri3',43*87,43*100)
    for n in range(6,18):addrow('face'+str(n),0,0)
    if level: addrow('edge-moment',0,0)
    if level==2:
        addrow('triangle-moment-red',0,0);addrow('triangle-moment-blue',0,0)
    for color in ('red','blue'):
        d=20 if color=='red' else 22
        for c,h,J in edges:
            n=19-c if color=='red' else 21-c
            if not 6<=n<=17:continue
            k=f'{color}-{c}-{h}-{J}';v={color:1,'tri3':c,'face'+str(n):2}
            if color=='red':v['red-tri3']=c
            if level and color=='red':v['edge-moment']=c*(c+3)
            if level==2:v['triangle-moment-'+color]=(6*c+2*(43-3*d))*h-J
            names.append(k);caps.append(430 if color=='red' else 473);col.append(v)
    for n,e,t,b in faces:
        v={'face'+str(n):-1}
        if level:v['edge-moment']=-e
        if level==2:v.update({'triangle-moment-red':-3*t,'triangle-moment-blue':-3*b})
        names.append(f'face-{n}-{e}-{t}-{b}');caps.append(1806);col.append(v)
    return names,caps,col,rows

def objectives(name):
    pieces=name.split('-');group=pieces[0];c,e,j=map(int,pieces[1:4])
    if group=='face':return [0]*8
    return [e,e if group=='red' else 0,e if group=='blue' else 0,
            int(c>=10),int(c>=11),int(c<=7),int(c==13),(c-(9 if group=='red' else 10))**2]
objects=('six-K4s','six-red-K4s','six-blue-K4s','edges-at-least10','edges-at-least11','edges-at-most7','edges13','nominal-variance')

def primal(names,caps,col,rows,xx):
    support=[i for i,x in enumerate(xx) if x>1e-7]
    items=[]
    for k,(lo,hi) in rows.items():
        r=[F(col[i].get(k,0)) for i in support];x=sum(float(a)*xx[i] for a,i in zip(r,support))
        if abs(x-lo)<1e-5:b=lo
        elif abs(x-hi)<1e-5:b=hi
        else:continue
        items.append(r+[F(b)])
    for c,i in enumerate(support):
        if abs(xx[i]-caps[i])<1e-6:
            r=[F(0)]*len(support);r[c]=F(1);items.append(r+[F(caps[i])])
    pos=0;piv=[]
    for s in range(len(support)):
        k=next((k for k in range(pos,len(items)) if items[k][s]),None)
        if k is None:continue
        items[pos],items[k]=items[k],items[pos]
        a=items[pos][s];items[pos]=[v/a for v in items[pos]]
        for j,r in enumerate(items):
            if j!=pos and r[s]:
                a=r[s];items[j]=[u-a*v for u,v in zip(r,items[pos])]
        piv.append(s);pos+=1
    x=[F(xx[i]).limit_denominator(1000000) for i in support]
    for row,j in reversed(list(zip(items,piv))):
        x[j]=row[-1]-sum(v*z for s,(v,z) in enumerate(zip(row,x)) if s!=j)
    assert all(0<=z<=caps[i] for i,z in zip(support,x))
    for key,(l,h) in rows.items():
        z=sum(col[i].get(key,0)*v for i,v in zip(support,x));assert l<=z<=h,(key,l,z,h)
    return {i:v for i,v in zip(support,x) if v}

def model(level):
    names,caps,cols,rows=build(level);m=hs.Highs();m.setOptionValue("output_flag",False);m.setOptionValue("threads",1)
    N=len(names);x=np.arange(N,dtype=np.int32);m.addVars(N,np.zeros(N),np.array(caps,dtype=float))
    for key,(lo,hi) in rows.items():
        data=[(i,v[key]) for i,v in enumerate(cols) if v.get(key)]
        m.addRow(lo,hi,len(data),np.array([i for i,v in data],dtype=np.int32),np.array([v for i,v in data],dtype=float))
    C=np.asarray([objectives(k) for k in names],dtype=np.int32)
    certdir=HERE/'moment-certs';certdir.mkdir(exist_ok=True)
    for k,obj in enumerate(objects):
        for direction in [1,-1]:
            coef=C[:,k]*direction;m.changeColsCost(N,x,coef.astype(float));m.run()
            if m.getModelStatus()!=hs.HighsModelStatus.kOptimal:
                print(level,obj,direction,m.modelStatusToString(m.getModelStatus()),flush=True);continue
            sol=m.getSolution()
            xx=primal(names,caps,cols,rows,sol.col_value)
            attained=sum(int(coef[i])*v for i,v in xx.items())
            y={key:F(v).limit_denominator(10**7) for key,v in zip(rows,sol.row_dual) if abs(v)>1e-12}
            lower=sum(yv*(rows[key][0] if yv>0 else rows[key][1]) for key,yv in y.items())
            correction=F(0)
            for i,col in enumerate(cols):
                delta=int(coef[i])-sum(v*y.get(key,0) for key,v in col.items())
                if delta<0:correction+=caps[i]*delta
            lower+=correction
            assert lower<=attained
            data=dict(level=level,objective=obj,direction=direction,lower=str(lower),value=str(attained),
                      dual={k:str(v) for k,v in y.items()},primal={names[i]:str(v) for i,v in xx.items()})
            (certdir/f'{level}-{k}-{direction}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
            print(level,obj,'min' if direction==1 else 'max',direction*attained,'exact' if lower==attained else f'gap {attained-lower}',flush=True)
if __name__=='__main__':
    for level in range(3):model(level)

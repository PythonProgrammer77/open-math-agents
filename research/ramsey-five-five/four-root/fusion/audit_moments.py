from fractions import Fraction as F
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
import shutil
import os
HERE=Path(__file__).resolve().parent
CATALOGS=Path(os.environ.get("RAMSEY_CATALOG",HERE/"../../../ramsey-degree-ledger"))
PARENT=Path(os.environ.get("RAMSEY_FOUR_ROOT",HERE/"../../../../coord/ramsey-structure/four-root"))
def direct_counts():
    outputs={key:[] for key in ['link','face']}
    for n in range(2,18):
        for kind in ('link','face'):
            if kind=='link' and n==2:outputs[kind]+= ['2 0 0 2','2 1 2 0'];continue
            if kind=='link' and n>13 or kind=='face' and n<6:continue
            mode=kind
            if kind=='link':file=CATALOGS/f'r35_{n}.g6'
            elif n<9:mode='small';file=PARENT/'small'/f'graph{n}.g6'
            else:
                name=f'r44_{n}.g6'+('.gz' if 10<=n<=12 else '');file=HERE/name if (HERE/name).exists() else CATALOGS/name
            with (gzip.open if file.suffix=='.gz' else open)(file,'rb') as src:
                with (HERE/'audit-catalog-part.tmp').open('wb') as out:
                    with subprocess.Popen([str(HERE/'audit_moment_catalog'),mode,str(n)],stdin=subprocess.PIPE,stdout=out,stderr=subprocess.DEVNULL) as p:
                        shutil.copyfileobj(src,p.stdin);p.stdin.close();assert p.wait()==0
            outputs[kind].extend((HERE/'audit-catalog-part.tmp').read_text().splitlines())
    (HERE/'audit-catalog-part.tmp').unlink()
    for key,file in [('link','moment-links.tsv'),('face','moment-faces.tsv')]:
        assert outputs[key]==(HERE/file).read_text().splitlines()
        print(file,len(outputs[key]),hashlib.sha256((HERE/file).read_bytes()).hexdigest(),flush=True)
def small_graph_controls():
    for n,steps in [(7,{1,6,2,5}),(9,{1,8,3,6}),(11,{1,10,2,9,4,7}),(13,{1,12,3,10,4,9})]:
        for complement in [0,1]:
            red=lambda u,v:u!=v and bool(((u-v)%n in steps)^complement)
            blue=lambda u,v:u!=v and not red(u,v);d=sum(red(0,v)for v in range(n))
            faces=[]
            for u,v in permutations(range(n),2):faces.append([w for w in range(n) if red(u,w) and blue(v,w)])
            l2=sum(red(a,b)for face in faces for a,b in combinations(face,2))
            l3=sum(red(a,b) and red(b,c) and red(a,c) for face in faces for a,b,c in combinations(face,3))
            r2=r3=0
            for a,b in combinations(range(n),2):
                if not red(a,b):continue
                L=[i for i in range(n)if red(i,a) and red(i,b)];nblue=sum(blue(i,a) and blue(i,b)for i in range(n))
                h=sum(red(i,j)for i,j in combinations(L,2));J=sum(sum(red(i,j)for j in L)**2 for i in L)
                r2+=len(L)*nblue;r3+=(6*len(L)+2*(n-3*d))*h-J
            assert l2==r2 and 3*l3==r3
    print('Both identities checked directly on eight regular graphs in orders 7,9,11,13.',flush=True)
def coeff(name,level):
    s,n,e,j,*_=name.split('-');n,e,j=map(int,(n,e,j))
    if s=='face':
        row={'face'+str(n):-1}
        if level:row['edge-moment']=-e
        if level==2:row.update({'triangle-moment-red':-3*j,'triangle-moment-blue':-3*int(_[0])})
        return row,1806
    row={s:1,'tri3':n}
    if s=='red':row['red-tri3']=n
    face_size=(19 if s=='red' else 21)-n
    row['face'+str(face_size)]=2
    if level and s=='red':row['edge-moment']=n*(n+3)
    if level==2:row['triangle-moment-'+s]=(6*n-(34 if s=='red' else 46))*e-j
    return row,430 if s=='red' else 473
def objective(name,obj):
    color,c,h,_=name.split('-');c,h=int(c),int(h)
    if color=='face':return 0
    return {'six-K4s':h,'six-red-K4s':h*(color=='red'),'six-blue-K4s':h*(color=='blue'),'edges-at-least10':c>=10,'edges-at-least11':c>=11,'edges-at-most7':c<=7,'edges13':c==13,'nominal-variance':(c-(9 if color=='red' else 10))**2}[obj]
def certificates():
    rhs={'red':(430,430),'blue':(473,473),'tri3':(8643,8643),'red-tri3':(3741,4300)}
    z={tuple(map(int,l.split()))[:3] for l in (HERE/'moment-links.tsv').read_text().splitlines()}
    names=[f'{c}-{n}-{e}-{J}' for c,high in [('red',19),('blue',21)] for n,e,J in sorted(z) if 6<=high-n<=17]
    names+=['face-'+l.replace(' ','-')for l in (HERE/'moment-faces.tsv').read_text().splitlines()]
    files=sorted((HERE/'moment-certs').glob('*.json'))
    assert len(files)==48
    for f in files:
        v=json.loads(f.read_text());ld=v['level'];dire=v['direction'];obj=v['objective']
        dual={k:F(x)for k,x in v['dual'].items()};primal={k:F(x)for k,x in v['primal'].items()}
        lhs={};lower=sum(y*(rhs.get(k,(0,0))[0] if y>=0 else rhs.get(k,(0,0))[1])for k,y in dual.items())
        value=F(0)
        for name in names:
            row,cap=coeff(name,ld);pr=primal.get(name,0);assert 0<=pr<=cap
            cost=dire*int(objective(name if not name.startswith('face-') else 'face-0-0-0',obj))
            value+=cost*pr
            for k,a in row.items():lhs[k]=lhs.get(k,0)+a*pr
            lower+=cap*min(0,cost-sum(dual.get(k,0)*a for k,a in row.items()))
        assert set(primal)<=set(names)
        for k in set(lhs)|set(rhs):
            l,h=rhs.get(k,(0,0));assert l<=lhs.get(k,0)<=h
        assert lower==F(v['lower']) and value==F(v['value']) and lower<=value
    print('48 primal witnesses and 48 rigorous lower bounds independently replayed.',flush=True)
if __name__=='__main__':direct_counts();small_graph_controls();certificates()

"""An exact integral realization of the point and ordinary two-point population relaxation."""
from collections import Counter
from itertools import combinations,product
from math import comb
from pathlib import Path
import argparse,json
from PencilGleason import data,mac_k
from SharedPencil import sparse
from MarkedPairSparse import census
from SharedPencilCertificate import tables
from SignedPairTables import forms,one_base
from SignedPairDesign import sparse_neighbors

HERE=Path(__file__).resolve().parent
K=109690952800


def inputs():
    d=json.loads((HERE.parent/'Overlap/pack-complete-witness.json').read_text());out=[]
    for (z,a,b),n in zip(d['classes'],d['values']):
        if z!=117 or not n:continue
        if a%3!=1:a,b=b,a
        assert a%3==1 and b%3==0 and a+b==40
        out.append((a,b,int(n)))
    return out


def totals(rows,z):
    return sum(z[::2]),sum(z[1::2]),sum((a-1)*p for (a,b,k),p in zip(rows,z[::2])),sum((b-1)*n for (a,b,k),n in zip(rows,z[1::2]))


def pick(rows):
    M=sum(k for a,b,k in rows);mass=[v for a,b,k in rows for v in (a*k,b*k)];P=sum(mass[::2]);base=[v//157 for v in mass]
    # Make 156 identical integral vertices and one complementary vertex.
    coeff=[v for a,b,k in rows for v in (159-4*a,4*(b-1))];rhs=624*K-P
    gap=4*K-sum(base)
    deficit=rhs-sum(c*x for c,x in zip(coeff,base));eligible=[i for i,(a,b,k) in enumerate(rows) if k>10000000]
    for i,j in combinations(eligible,2):
        vi=[2*i,2*i+1,2*j,2*j+1];a,b,c,d=[coeff[t] for t in vi];lo=range(-25,26)
        for x,y,z in product(lo,repeat=3):
            h=gap-x-y-z
            if a*x+b*y+c*z+d*h!=deficit:continue
            if abs(h)>50:continue
            q=base.copy()
            for l,v in zip(vi,(x,y,z,h)):q[l]+=v
            e=[v-156*n for v,n in zip(mass,q)]
            for vec in (q,e):
                pos,neg,dt,du=totals(rows,vec)
                if pos+neg!=4*K or pos%4!=0 or pos%3!=M%3 or neg%3:break
                if any(min(pp,nn)<0 or pp+nn>n for pp,nn,(_,_,n) in zip(vec[::2],vec[1::2],rows)):break
                assert 4*(du-dt)==624*K-155*pos-P
            else:return q,e
    raise ValueError('increase search for the common vertex')


def pair_table(rows,regular,exceptional):
    ds=totals(rows,regular)[2];de=totals(rows,exceptional)[2];base,r=divmod(de,156);cross=[base+(i<r) for i in range(156)]
    residual=[ds-x for x in cross];z=min(residual)//155;degrees=[d-155*z for d in residual]
    if max(degrees)>155:raise ValueError('choose another nearly regular distribution')
    left=degrees.copy();graph=set()
    while max(left):
        order=sorted(range(156),key=lambda i:(-left[i],i));i=order[0];n=left[i];left[i]=0
        for j in order[1:1+n]:
            assert left[j]>0;left[j]-=1;graph.add(tuple(sorted((i,j))))
    return z,cross,graph


def write(path):
    rows=inputs();r,e=pick(rows);z,cross,graph=pair_table(rows,r,e)
    path.write_text(json.dumps({'compositions':rows,'regular':r,'exceptional':e,'common_positive_pair':z,'exceptional_pairs':cross,'extra_pairs':sorted(graph)},separators=(',',':'))+'\n')


def verify(path):
    x=json.loads(path.read_text());rows=inputs();assert list(map(tuple,x['compositions']))==rows;r=x['regular'];e=x['exceptional'];vs=[r]*156+[e]
    for k,(a,b,n) in enumerate(rows):
        assert sum(z[k*2] for z in vs)==a*n and sum(z[k*2+1] for z in vs)==b*n
        assert all(min(z[k*2:k*2+2])>=0 and sum(z[k*2:k*2+2])<=n for z in vs)
    t=list(map(lambda v:totals(rows,v),vs))
    if 'positive_pairs' in x:
        pair_values=x['positive_pairs']
        assert len(pair_values)==comb(157,2) and all(isinstance(pp,int) for pp in pair_values)
    else:
        q=x['common_positive_pair'];cross=x['exceptional_pairs'];edge=set(map(tuple,x['extra_pairs']))
        assert len(cross)==156 and all(0<=i<j<156 for i,j in edge)
        pair_values=[cross[i] if j==156 else q+int((i,j) in edge) for i,j in combinations(range(157),2)]
    old=json.loads((HERE.parent/'Overlap/joint-family/signed-johnson-local-integer.json').read_text())['point_populations'];failed=sum((a[0]+b[0])%4!=0 for a,b in combinations(old,2));assert failed==11946
    form,fs,fu=tables();sp,base,v,_,_=data();us=sparse();marked=census();dc=[sum(y for (a,b,k),y in marked.items() if k==j) for j in range(157)]
    branches={};rowsums=[[0,0] for _ in vs];mixed={};M=sum(n for a,b,n in rows)
    assert all(p+n==4*K for p,n,du,dv in t)
    for (i,j),pp in zip(combinations(range(157),2),pair_values):
        p,qj=t[i][0],t[j][0];assert (p+qj)%4==0;scaled=(p+qj)//4
        mm=pp+K-scaled;key=(min(p,qj),max(p,qj),pp)
        if key not in branches:
            both=[x+scaled*y+pp*z for x,y,z in zip(form,fs,fu)];u,du=both[:157],both[157:];A=[x+2*p*y for x,y in zip(base,v)];B=[x+2*qj*y for x,y in zip(base,v)]
            assert u[39]==2*pp and du[38]==157080+2*mm and (sum(u),sum(du))==(3**77,3**79)
            for w in range(157):
                assert u[w]>=us[w] and min(A[w],B[w])-u[w]>=sp[w]-us[w] and du[w]>=dc[w]
                if w<38:assert du[w]==dc[w]
                assert du[w]*3**77==sum(mac_k(k,w)*u[k] for k in range(0,157,3))
                if w%3==0:assert du[w]==A[w]+B[w]-u[w]
                if w:assert (du[w]|u[w]|A[w]|B[w])%2==0
            assert 0<=pp<=min(p,qj) and 0<=mm<=min(t[i][1],t[j][1]);branches[key]=1
        else:branches[key]+=1
        for h in (i,j):rowsums[h][0]+=pp;rowsums[h][1]+=mm
        m=K-pp-mm;assert m>=0;mixed[i,j]=[m//2,m-m//2,pp,mm]
    assert all(row==[v[2],v[3]] for row,v in zip(rowsums,t))
    desired=[sum(b*v[k*2] for k,(a,b,n) in enumerate(rows)) for v in vs]
    outsum=[0]*157;insum=[0]*157;checked=set()
    for (i,j),(pn,np,pp,nn) in mixed.items():
        ri,si=t[i][:2];rj,sj=t[j][:2];assert ri%4==rj%4==0
        pn=ri//4-pp;np=rj//4-pp
        table=[[M-7*K,rj-pp-np,sj-nn-pn],[ri-pp-pn,pp,pn],[si-nn-np,np,nn]]
        assert min(v for row in table for v in row)>=0 and sum(map(sum,table))==M
        assert [sum(row) for row in table]==[M-ri-si,ri,si]
        assert [sum(col) for col in zip(*table)]==[M-rj-sj,rj,sj]
        assert pn+np+pp+nn==K and (si//4==np+nn and sj//4==pn+nn)
        for e,pr in ((1,ri),(-1,si)):
            for h,qr in ((1,rj),(-1,sj)):
                pair=table[e%3][h%3];opposite=table[-e%3][-h%3];key=e,h,pr,qr,pair
                if key in checked:continue
                checked.add(key);F,ds,dp=forms(e,h);both=[z+(pr+qr)//4*y+pair*x for z,y,x in zip(F,ds,dp)];U,D=both[:157],both[157:];a=one_base(e);b=one_base(h)
                sw,su,sd=sparse_neighbors(e,h);tw=sparse_neighbors(h,e)[0]
                assert D[38]==sd[38]+2*opposite and U[39]==2*pair
                assert sum(U)==3**77 and sum(D)==3**79
                for w in range(157):
                    A=a[w]+2*pr*v[w];B=b[w]+2*qr*v[w]
                    assert U[w]>=su[w] and D[w]>=sd[w] and A-U[w]>=sw[w]-su[w] and B-U[w]>=tw[w]-su[w]
                    if w<38:assert D[w]==sd[w]
                    if w%3==0:assert D[w]==A+B-U[w]
                    if w:assert (D[w]|U[w]|A|B)%2==0
                    assert 3**77*D[w]==sum(mac_k(k,w)*U[k] for k in range(0,157,3))
        outsum[i]+=pn;outsum[j]+=np;insum[i]+=np;insum[j]+=pn
    assert outsum==desired and insum==[sum(a*v[k*2+1] for k,(a,b,n) in enumerate(rows)) for v in vs]
    print('all four choices of centered signs: independently checked',len(checked),'distinct spectra')
    print('full nine-cell pair tables, equal replications, pair multiplicity, and mixed-sign totals verified')
    print('archived pair failures',failed,'of',comb(157,2));print('regular and exceptional positive/negative totals',t[0][:2],t[-1][:2]);print('verified all',sum(branches.values()),'integral pair spectra in',len(branches),'types and all signed star counts')


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--build',action='store_true');a=ap.parse_args();path=HERE/'pair-populations-repaired.json'
    if a.build:write(path)
    verify(path)

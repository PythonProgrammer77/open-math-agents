"""Join reciprocal heavy stars in both colors to the same ambient degree-class edges."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb,gcd,lcm
from pathlib import Path
import argparse,json
from star_budget import columns,MAX
HERE=Path(__file__).resolve().parent
NEG_INF=None;POS_INF=None

def model(n):
    classes=[i for i,v in enumerate(n) if v];pairs=[(i,j) for i in classes for j in classes if i<=j]
    N={(i,j):comb(n[i],2) if i==j else n[i]*n[j] for i,j in pairs}
    m=sum(v*(19+i) for i,v in enumerate(n))//2;L=(n[2]-11*(n[0]+n[4]))//2
    ub=[];rows=[]
    def variable(u):
        idx=len(ub);ub.append(u);return idx
    def add(terms,lo,hi):
        row={}
        for i,v in terms:
            if v:row[i]=row.get(i,0)+v
        row={i:x for i,x in row.items() if x}
        if row or (lo is not None and lo>0) or (hi is not None and hi<0):rows.append((lo,hi,row))
    E={p:variable(N[p]) for p in pairs}
    Y={(b,i):variable(L) for b in (0,1) for i in classes}
    S={}
    for b in (0,1):
        temp=columns(n[::-1] if b else n)
        for i,r,c,_ in temp:
            j=4-i if b else i;role=r[::-1] if b else r
            S.setdefault((b,j),[]).append((variable(n[j]),role,c))
    def e_terms(i,js,weights=None):
        return [(E[tuple(sorted((i,j)))],(1+(i==j))*(weights[j] if weights else 1)) for j in js]
    families=[v for k in range(1,len(classes)+1) for v in combinations(classes,k)]
    for i in classes:
        add(e_terms(i,classes),(19+i)*n[i],(19+i)*n[i])
        for b in (0,1):
            star=S[b,i];add([(z,1) for z,r,c in star],n[i],n[i])
            add([(Y[b,i],1)]+[(z,-c) for z,r,c in star],0,None)
            degree=23-i if b else 19+i
            for group in families:
                if len(group)==len(classes):continue
                outside=sum(n[j]-(i==j) for j in classes if j not in group)
                envelope=[(z,-max(sum(r[j] for j in group),degree-outside)) for z,r,c in star]
                known=n[i]*sum(n[j]-(i==j) for j in group) if b else 0
                add(envelope+[(v,-coef if b else coef) for v,coef in e_terms(i,group)],-known,None)
        rhs=n[i]*(MAX[i]+MAX[4-i]-comb(23-i,2)+m)
        add([(Y[0,i],1),(Y[1,i],1)]+e_terms(i,classes,range(19,24)),rhs,rhs)
    for b in (0,1):
        for i,j in pairs:
            if i!=j:
                add([(z,r[j]) for z,r,c in S[b,i]]+[(z,-r[i]) for z,r,c in S[b,j]],0,0)
        # A pair of same-color heavy neighbors is opposite-colored. Each
        # endpoint can belong to at most four heavy edges in the selected color.
        for j,k in pairs:
            if not N[j,k]:continue
            for centers in families:
                available=sum(n[i] for i in centers)-(j in centers)-(k in centers)
                bound=min(4,available)
                if bound==4 and len(centers)!=len(classes):continue
                loads=[(z,comb(r[j],2) if j==k else r[j]*r[k]) for i in centers for z,r,c in S[b,i]]
                if not any(value for z,value in loads):continue
                add(loads+[(E[j,k],-bound if b else bound)],None,0 if b else bound*N[j,k])
    # Each class union is Ramsey (5,5); Turan's four-partite upper bound
    # applies to its induced edges separately in red and blue.
    for group in families:
        total=sum(n[i] for i in group);allpairs=comb(total,2)
        miss=sum(comb((total+i)//4,2) for i in range(4))
        add([(E[i,j],1) for i,j in pairs if i in group and j in group],miss,allpairs-miss)
    add([(Y[b,i],1) for b in (0,1) for i in classes],L,L)
    add([(Y[0,i],1) for i in classes],0,L)
    return ub,rows

def minimum(row,y):
    lo,hi,_=row
    if y>0:assert lo is not None;return lo*y
    if y<0:assert hi is not None;return hi*y
    return 0

def replay(ub,rows,doc):
    if doc[0]=='dual':
        y=doc[1];tot=0;coeff=[0]*len(ub)
        for i,v in y:
            assert type(i) is int and 0<=i<len(rows) and type(v) is int
            row=rows[i];tot+=minimum(row,v)
            for c,a in row[2].items():coeff[c]+=a*v
        assert tot>sum(u*max(0,x) for u,x in zip(ub,coeff))
    else:
        assert doc[0]=='primal'
        assert all(type(i) is int and 0<=i<len(ub) and type(num) is int and type(den) is int and den>0 for i,num,den in doc[1])
        x={i:F(num,den) for i,num,den in doc[1]}
        assert all(0<=v<=ub[j] for j,v in x.items())
        for lo,hi,co in rows:
            rhs=sum(x[j]*a for j,a in co.items() if j in x)
            assert (lo is None or rhs>=lo) and (hi is None or rhs<=hi)

class Solver:
    def __init__(self,ub,rows):
        import highspy as hs
        import numpy as np
        self.hs=hs;self.h=h=hs.Highs()
        h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('presolve','off')
        h.addVars(len(ub),np.zeros(len(ub)),np.array(ub,dtype=float))
        start=[];cols=[];vals=[]
        for _,_,terms in rows:
            start.append(len(cols));cols.extend(terms.keys());vals.extend(terms.values())
        start.append(len(cols))
        lo=[-hs.kHighsInf if l is None else l for l,_,_ in rows];hi=[hs.kHighsInf if u is None else u for _,u,_ in rows]
        h.addRows(len(rows),np.array(lo,dtype=float),np.array(hi,dtype=float),len(cols),np.array(start,dtype=np.int32),np.array(cols,dtype=np.int32),np.array(vals,dtype=float))
    def get(self,ub,rows,r):
        h=self.h;h.changeRowBounds(len(rows)-1,r,r);h.run();state=h.getModelStatus()
        if state==self.hs.HighsModelStatus.kInfeasible:
            _,ex,raw=h.getDualRay();assert ex
            for limit in (10000,1000000,100000000):
                y=[(j,F(float(v)).limit_denominator(limit)) for j,v in enumerate(raw) if abs(v)>1e-8]
                den=lcm(*(v.denominator for _,v in y));q=[(j,int(den*v)) for j,v in y if v]
                for sig in (1,-1):
                    doc=['dual',[(j,sig*v) for j,v in q]]
                    try:replay(ub,rows,doc);return doc
                    except AssertionError:continue
            raise ValueError('cannot reconstruct dual')
        assert state==self.hs.HighsModelStatus.kOptimal,state
        vals=h.getSolution().col_value
        for limit in (10000,1000000,10000000,100000000):
            x=[(j,F(float(v)).limit_denominator(limit)) for j,v in enumerate(vals) if v>1e-8]
            doc=['primal',[(j,v.numerator,v.denominator) for j,v in x if v]]
            try:replay(ub,rows,doc);return doc
            except AssertionError:continue
        from repair_primal import reconstruct
        return reconstruct(ub,rows,h,replay)

def main():
    cli=argparse.ArgumentParser();cli.add_argument('colored',type=Path);cli.add_argument('cert',type=Path);cli.add_argument('--verify',action='store_true');cli.add_argument('--output',type=Path);a=cli.parse_args()
    store=json.loads(a.cert.read_text()) if a.verify else {};out=a.output.open('w') if a.output else None
    if out:print('n19 n20 n21 n22 n23 status first_surviving_red_deficit',file=out)
    by_far=Counter();solved=0;rows_tested=0;seen=set()
    for s in a.colored.read_text().splitlines()[1:]:
        z=s.split();n=tuple(map(int,z[:5]));cand=z[-1]
        if cand=='-':continue
        R=list(map(int,cand.split(',')));ub,rows=model(n);key=','.join(map(str,n));seen.add(key)
        solver=None if a.verify else Solver(ub,rows);docs=store[key] if a.verify else []
        last=rows[-1][2];survive=None
        for i,r in enumerate(R):
            rows[-1]=(r,r,last)
            if a.verify:doc=docs[i];replay(ub,rows,doc)
            else:doc=solver.get(ub,rows,r);docs.append(doc)
            rows_tested+=1
            if doc[0]=='primal':survive=r;break
        assert len(docs)==i+1
        if survive is not None:by_far[n[0]+n[4]]+=1
        solved+=1
        if out:print(*n,'OPEN' if survive is not None else 'EXCLUDED',survive if survive is not None else '-',file=out,flush=True)
        if not a.verify:store[key]=docs
    if out:out.close()
    if not a.verify:a.cert.write_text(json.dumps(store,separators=(',',':'))+'\n')
    assert set(store)==seen
    print(solved,'input histograms;',rows_tested,'colored deficit subproblems;',sum(by_far.values()),'retained by far-degree count',dict(sorted(by_far.items())))
if __name__=='__main__':main()

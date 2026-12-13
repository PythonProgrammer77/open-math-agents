"""Join the five degree classes on the same integer edge counts. Exact witness or rational dual per row."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb,lcm
from pathlib import Path
import argparse,json

D=tuple(range(19,24)); LOW=(57,68,77,88,101); MAX=(90,96,100,105,110)

def turan4(n):return comb(n,2)-sum(comb((n+j)//4,2) for j in range(4))

def local_cap(d,other,neighbor):
    W=min(sum(other[-4:]),neighbor-sum(other[:d-4]))
    small=min((9*d+12)//2,95 if d==20 else 120)
    four=min((9*d+16)//2,(11*d+W-112)//2)
    if d==20 and max(other)<22:four=min(four,95)
    return min(MAX[d-19],max(small,four))

def model(n,m):
    degrees=[d for d,num in zip(D,n) for _ in range(num)];sites=[i for i in range(5) if n[i]]
    edges=list(combinations_with_replacement(sites,2));ub=[comb(n[i],2) if i==j else n[i]*n[j] for i,j in edges]
    rows=[]
    def row(co,lo,hi):rows.append((co,lo,hi))
    for i in sites:
        d=D[i];b=42-d;other=list(degrees);other.remove(d);blue=sorted(42-v for v in other)
        vals=[]
        for A in range(sum(other[:d]),sum(other[-d:])+1):
            B=42*b-(2*m-d-A);t=comb(b,2)-m+A
            if LOW[i]+LOW[4-i]<=t<=local_cap(d,other,A)+local_cap(b,blue,B):vals.append(A)
        if not vals:return edges,ub,[],False
        row([int(i==p)+int(i==q) for p,q in edges],d*n[i],d*n[i])
        row([D[q]*int(i==p)+D[p]*int(i==q) for p,q in edges],min(vals)*n[i],max(vals)*n[i])
    # A degree-20 own-color site attaining 96 must send a heavy edge to an
    # ambient vertex of degree >=22 in that color. Bound these incidences by
    # the shared edge counts and by the maximum four heavy edges per receiver.
    for i,high,red in ((1,(3,4),True),(3,(0,1),False)):
        if not n[i]:continue
        d=D[i];b=42-d;K=201;other_count=sum(n[j] for j in high)
        base=n[i]*(K-comb(b,2)+m)
        A=[D[q]*int(i==p)+D[p]*int(i==q) for p,q in edges]
        contacts=[int((p==i and q in high) or (q==i and p in high)) for p,q in edges]
        # deficit=base-sum(A*x); deficit+available>=n[i].
        demand=n[i]-base
        if red:row([w-a for w,a in zip(contacts,A)],demand,10**6)
        else:row([-w-a for w,a in zip(contacts,A)],demand-n[i]*other_count,10**6)
        row([-a for a in A],demand-4*other_count,10**6)
    for mask in range(1,32):
        group=[i for i in range(5) if mask>>i&1]
        if not all(n[i] for i in group):continue
        num=sum(n[i] for i in group);upper=turan4(num)
        row([int(i in group and j in group) for i,j in edges],comb(num,2)-upper,upper)
    return edges,ub,rows,True

def check(ub,rows,data):
    if data['type']=='integer':
        x=data['x'];assert len(x)==len(ub) and all(isinstance(v,int) and 0<=v<=a for a,v in zip(ub,x))
        assert all(lo<=sum(v*w for v,w in zip(c,x))<=hi for c,lo,hi in rows)
    else:
        y=data['y'];assert len(y)==len(rows)
        demand=sum(v*(lo if v>=0 else hi) for v,(_,lo,hi) in zip(y,rows))
        coeff=[sum(v*c[j] for v,(c,_,_) in zip(y,rows)) for j in range(len(ub))]
        assert demand>sum(b*max(v,0) for b,v in zip(ub,coeff))

def solve(ub,rows):
    import highspy as hs
    h=hs.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('presolve','off')
    xs=[h.addVariable(lb=0,ub=v) for v in ub]
    for co,lo,hi in rows:
        exp=h.expr()
        for v,x in zip(co,xs):
            if v:exp+=v*x
        h.addConstr(exp>=lo);h.addConstr(exp<=hi)
    h.run();status=h.getModelStatus()
    if status==hs.HighsModelStatus.kInfeasible:
        _,exists,ray=h.getDualRay();assert exists
        y=[F(float(ray[2*j]+ray[2*j+1])).limit_denominator(1000000) for j in range(len(rows))]
        den=lcm(*(v.denominator for v in y));v=[int(q*den) for q in y]
        for sign in (1,-1):
            proof={'type':'dual','y':[sign*q for q in v]}
            try:check(ub,rows,proof);return proof
            except AssertionError:pass
        raise ValueError('dual failed')
    assert status==hs.HighsModelStatus.kOptimal
    for v in xs:h.setInteger(v)
    h.setOptionValue('presolve','on');h.run();status=h.getModelStatus()
    if status!=hs.HighsModelStatus.kOptimal:return {'type':'pending','solver':str(status)}
    result={'type':'integer','x':[int(round(v)) for v in h.getSolution().col_value]};check(ub,rows,result);return result

def main():
    ap=argparse.ArgumentParser();ap.add_argument('histograms',type=Path);ap.add_argument('certificates',type=Path);ap.add_argument('--verify',action='store_true');args=ap.parse_args()
    entries=json.loads(args.certificates.read_text()) if args.verify else {};used=set();counts=Counter()
    for s in args.histograms.read_text().splitlines()[1:]:
        *n,m,S,k=map(int,s.split())
        if k!=4:continue
        key=','.join(map(str,n));used.add(key);edges,ub,rows,possible=model(n,m)
        if not possible:
            if args.verify:assert entries[key]=={'type':'local'}
            else:entries[key]={'type':'local'}
        elif not args.verify:entries[key]=solve(ub,rows)
        elif entries[key]['type']!='pending':check(ub,rows,entries[key])
        counts[entries[key]['type']]+=1
    assert len(used)==718 and set(entries)==used
    if not args.verify:args.certificates.write_text(json.dumps(entries,separators=(',',':'))+'\n')
    print('all 718 previously surviving histograms',dict(sorted(counts.items())))
if __name__=='__main__':main()

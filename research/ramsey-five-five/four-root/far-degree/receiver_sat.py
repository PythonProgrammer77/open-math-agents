"""Realize the signed exceptional core and both colors' receiver selections."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb
import argparse,gzip,hashlib,json,subprocess,sys
from verify import CEIL,five,witness_options
HERE=Path(__file__).resolve().parent
from core_cnf import CNF

def possible_budgets(n):
    L=(n[2]-11*(n[0]+n[4]))//2;A=sum(x*d for x,d in zip(n,CEIL));B=sum(x*d for x,d in zip(n,CEIL[::-1]))
    return [r for r in range(L+1) if not (A-r)%3 and not (B-L+r)%3]

def formulas(n,sign_classes=None,cliques=True):
    d=[a for a,count in zip(range(19,24),n) if a!=21 for _ in range(count)]
    k=len(d);V=range(k);m=sum(z*(19+i) for i,z in enumerate(n))//2;L=(n[2]-11*(n[0]+n[4]))//2
    f=CNF();edges={p:f.var() for p in combinations(V,2)}
    def e(i,j):return edges[tuple(sorted((i,j)))]
    for tr in (combinations(V,5) if cliques else []):
        block=[edges[x] for x in combinations(tr,2)];f.add(*block);f.add(*[-v for v in block])
    for i in range(k-1):
        if d[i]==d[i+1]:
            ord0=[j for j in V if j not in (i,i+1)]
            f.lex([e(i,j) for j in ord0],[e(i+1,j) for j in ord0])
    deficits={};global_wires=[[],[]]
    for i in V:
        for b in (0,1):
            vals=[f.var() for _ in range(L)];deficits[b,i]=vals;global_wires[b].extend(vals)
            for a,h in zip(vals,vals[1:]):f.add(-h,a)
        weighted=[];shift=0
        for j in V:
            if i==j:continue
            delta=d[j]-21
            weighted.extend([e(i,j) if delta>0 else -e(i,j)]*abs(delta))
            if delta<0:shift-=delta
        rhs=CEIL[d[i]-19]+CEIL[23-d[i]]-comb(42-d[i],2)+m-21*d[i]+shift
        if sign_classes is None or d[i] in sign_classes:f.bounds(weighted+deficits[0,i]+deficits[1,i],rhs,rhs)
        neighbor=[e(i,j) for j in V if i!=j]
        f.bounds(neighbor,max(0,d[i]-n[2]),min(k-1,d[i]))
    all_thresholds=[f.thresholds(vals,L+1) for vals in global_wires]
    eligible=possible_budgets(n);selectors={r:f.var() for r in eligible};f.add(*selectors.values())
    for r,z in selectors.items():
        f.add(-z,-all_thresholds[0][r+1]);f.add(-z,-all_thresholds[1][L-r+1])
    marked={}
    for b in (0,1):
        deg=d if b==0 else [42-v for v in d];src=[i for i in V if deg[i]<21];dest=[i for i in V if deg[i]>21]
        for i in src:
            mark=[f.var() for j in dest];weights=[]
            for j,q in zip(dest,mark):
                marked[b,i,j]=q;f.add(-q,e(i,j) if not b else -e(i,j))
                weights.extend([q]*(deg[j]-21))
                if L:f.add(-q,-deficits[b,i][0])
            z=f.thresholds(weights,2)[2]
            f.add(z,deficits[b,i][0] if L else -1)
            for h,j in combinations(dest,2):
                f.add(-marked[b,i,h],-marked[b,i,j],-e(h,j) if not b else e(h,j))
        for j in dest:
            f.bounds([marked[b,i,j] for i in src],0,4)
            for i,h in combinations(src,2):
                f.add(-marked[b,i,j],-marked[b,h,j],-e(i,h) if not b else e(i,h))
    return f,d,edges,deficits,selectors,marked

def witness(n,d,edges,deficit,selectors,marked,model):
    e=[list(p) for p,x in edges.items() if x in model]
    r=next(r for r,x in selectors.items() if x in model)
    dd=[[sum(x in model for x in deficit[b,i]) for i in range(len(d))] for b in (0,1)]
    marks=[[i,j] for (b,i,j),x in marked.items() if x in model]
    return {'edges':e,'budget':r,'deficits':dd,'marked':marks}

def check_witness(n,w):
    d=[a for a,count in zip(range(19,24),n) if a!=21 for _ in range(count)];k=len(d);m=sum(x*(19+i) for i,x in enumerate(n))//2
    full=(1<<k)-1;g=[0]*k
    for i,j in w['edges']:
        assert 0<=i<j<k and not g[i]>>j&1;g[i]|=1<<j;g[j]|=1<<i
    blue=[full^(1<<i)^v for i,v in enumerate(g)];assert not five(g) and not five(blue)
    reddef,bludef=w['deficits'];R=w['budget'];L=(n[2]-11*(n[0]+n[4]))//2
    assert len(reddef)==len(bludef)==k and all(type(x)==int and x>=0 for x in reddef+bludef)
    assert R in possible_budgets(n) and sum(reddef)<=R and sum(bludef)<=L-R
    for i in range(k):
        t=sum(d[j]-21 for j in range(k) if g[i]>>j&1)
        assert t==CEIL[d[i]-19]+CEIL[23-d[i]]-comb(42-d[i],2)+m-21*d[i]-reddef[i]-bludef[i]
        assert 0<=d[i]-g[i].bit_count()<=n[2]
    used=set();recipients={}
    for i,j in w['marked']:
        assert 0<=i<k and 0<=j<k and (i,j) not in used;used.add((i,j))
        b=int(d[i]>21);ds=d if not b else [42-a for a in d];colour=blue if b else g
        assert ds[i]<21<ds[j] and colour[i]>>j&1 and not (bludef if b else reddef)[i]
        recipients.setdefault((b,j),[]).append(i)
    for i in range(k):
        b=int(d[i]>21);deg=d if not b else [42-a for a in d];colour=blue if b else g
        assigned=[j for a,j in used if a==i]
        if not (bludef if b else reddef)[i]:assert sum(deg[j]-21 for j in assigned)>=2
        assert all(not colour[j]>>h&1 for j,h in combinations(assigned,2))
    for (b,j),vv in recipients.items():
        colour=blue if b else g
        assert len(vv)<=4 and all(not colour[i]>>h&1 for i,h in combinations(vv,2))

def main():
    cli=argparse.ArgumentParser();cli.add_argument('histogram',type=int,nargs=5);cli.add_argument('output',type=Path);cli.add_argument('--solver',type=Path);cli.add_argument('--checker',type=Path);cli.add_argument('--seconds',type=int,default=20);cli.add_argument('--verify',action='store_true');a=cli.parse_args();n=tuple(a.histogram)
    f,d,e,deficit,sel,marked=formulas(n);out=a.output
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'in.cnf';pr=Path(tmp)/'out.drat';f.save(cnf);digest=hashlib.sha256(cnf.read_bytes()).hexdigest()
        if a.verify:
            record=json.loads(out.read_text());assert tuple(record['histogram'])==n and record['cnf_sha256']==digest
            if record['status']=='SAT':check_witness(n,record['witness'])
            else:
                assert record['status']=='UNSAT' and a.checker
                pr.write_bytes(gzip.decompress(out.with_suffix('.drat.gz').read_bytes()))
                run=subprocess.run([a.checker,cnf,pr],capture_output=True,text=True);assert 's VERIFIED' in run.stdout
            print(record['status'],n,flush=True);return
        assert a.solver
        run=subprocess.run([a.solver,'-q','-t',str(a.seconds),cnf,pr],capture_output=True,text=True)
        status={0:'UNKNOWN',10:'SAT',20:'UNSAT'}[run.returncode]
        rec={'histogram':n,'cnf_sha256':digest,'status':status}
        if status=='SAT':
            mdl={int(z) for l in run.stdout.splitlines() if l.startswith('v ') for z in l.split()[1:] if int(z)>0}
            rec['witness']=witness(n,d,e,deficit,sel,marked,mdl);check_witness(n,rec['witness'])
        elif status=='UNSAT':out.with_suffix('.drat.gz').write_bytes(gzip.compress(pr.read_bytes(),mtime=0))
        out.write_text(json.dumps(rec,separators=(',',':'))+'\n');print(n,status,flush=True)
if __name__=='__main__':main()

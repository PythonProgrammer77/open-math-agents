"""Test independent sets of saturated vertices in an order-22 or order-20 red neighborhood."""
from itertools import combinations
from pathlib import Path
import argparse,subprocess,sys,gzip,json
from cnf_tools import CNF,decode,automorphisms
def build(n,h,g,order_marked=True):
    f=CNF();Q=range(h);C=range(h,h+13);O=range(h+13,n)
    e={}
    for u,v in combinations(range(n),2):
        if v in Q:w=-1
        elif u==0:w=1 if v in C else -1
        elif u in C and v in C:w=1 if v-h in g[u-h] else -1
        else:w=f.var()
        e[u,v]=e[v,u]=w
    for sz,s in ((4,-1),(5,1)):
        for S in combinations(range(n),sz):f.add(*(s*e[x,y] for x,y in combinations(S,2)))
    for q in range(1,h):
        tar=[e[q,x] for x in range(h,n)]
        f.bounds(tar,13,13)
        for x in range(h,n):
            val=[f.both(e[q,y],e[x,y]) for y in range(h,n) if x!=y]
            offset=val.count(1);free=[b for b in val if abs(b)!=1];k=4-offset
            if not 0<=k<=len(free):f.add(-e[q,x]);continue
            rank=f.thresholds(free,min(k+1,len(free)))
            if k:f.add(-e[q,x],rank[k])
            if k<len(free):f.add(-e[q,x],-rank[k+1])
    for group in ((range(1,h),O) if order_marked else (O,)):
        for i,j in zip(group,list(group)[1:]):
            f.lex([e[i,k] for k in C],[e[j,k] for k in C])
    v=[e[1,h+j] for j in range(13)]
    for p in automorphisms(g):
        moved=[v[j] for j in p]
        if moved!=v:f.lex(v,moved)
    return f,e

def main():
    p=argparse.ArgumentParser();p.add_argument('--catalog',type=Path,required=True);p.add_argument('--solver',type=Path,required=True);p.add_argument('--seconds',type=int,default=30);p.add_argument('--n',type=int,default=22);p.add_argument('--h',type=int,default=4);args=p.parse_args()
    g=decode((args.catalog/'r35_13.g6').read_bytes().splitlines()[0])
    f,e=build(args.n,args.h,g);tag=f'ind-{args.n}-{args.h}';cnf=Path(tag+'.cnf');proof=Path(tag+'.drat')
    f.save(cnf);res=subprocess.run([str(args.solver.resolve()),'-q','-t',str(args.seconds),str(cnf),str(proof)],capture_output=True)
    print(tag,'status',{10:'SAT',20:'UNSAT',0:'TIME'}[res.returncode],f.nvars,len(f.clauses),flush=True)
    if res.returncode==10:
        pos={int(t) for s in res.stdout.splitlines() if s.startswith(b'v ') for t in s.split()[1:] if int(t)>0}
        edge=[(x,y) for x,y in combinations(range(args.n),2) if ((abs(e[x,y]) in pos)==(e[x,y]>0))]
        for k,col in ((4,True),(5,False)):assert not any(all((z in edge)==col for z in combinations(S,2)) for S in combinations(range(args.n),k))
        assert [sum(i in z for z in edge) for i in range(args.h)]==[13]*args.h
        print('edges',len(edge),'all degrees',[sum(i in z for z in edge) for i in range(args.n)])
        Path(tag+'.json').write_text(json.dumps(edge)+'\n')
    if res.returncode==20:Path(tag+'.drat.gz').write_bytes(gzip.compress(proof.read_bytes(),mtime=0))
    proof.unlink(missing_ok=True)
if __name__=='__main__':main()

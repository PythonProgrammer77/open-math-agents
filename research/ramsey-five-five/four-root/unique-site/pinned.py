import itertools,sys,subprocess,argparse,gzip,hashlib,json
from pathlib import Path
from itertools import combinations
from all_masks import candidates,typ,eq,mapped,Q
from cnf_tools import CNF,decode,automorphisms

def grouped(P):
    src=json.loads(Path('P%d.json'%P).read_text())
    return sorted(set(tuple(r[0]) for r in src))

def build(A,core):
    n=len(core)
    contacts=[x for x in A if x.bit_count()<3]
    Y=range(len(contacts))
    L=range(len(Y),16)
    assert n==len(L)
    f=CNF()
    e={}
    maskrow={}
    for x in Y:
        maskrow[x]=[1 if contacts[x]>>i&1 else -1 for i in Q]
    for x in L:
        low=[f.var() for i in Q]
        for a,b in combinations(low,2):
            f.add(-a,-b)
        maskrow[x]=[-t for t in low]
    for x,y in combinations(range(16),2):
        if x in L:
            t=1 if (y-len(Y)) in core[x-len(Y)] else -1
        elif x in Y and y in Y and n==13 and sum(m.bit_count() for m in A)==48:
            t=-1
        else:
            t=f.var()
        e[x,y]=e[y,x]=t
    for i in Q:
        nmiss=A.count(15^(1<<i))
        f.bounds([-maskrow[x][i] for x in L],nmiss,nmiss)
    for size,sign in ((4,-1),(5,1)):
        for verts in combinations(range(16),size):
            f.add(*(sign*e[x,y] for x,y in combinations(verts,2)))
    for i in Q:
        for S in combinations(range(16),3):
            f.add(*(-maskrow[x][i] for x in S),*(-e[x,y] for x,y in combinations(S,2)))
        for S in combinations(range(16),4):
            f.add(*(maskrow[x][i] for x in S),*(e[x,y] for x,y in combinations(S,2)))
    # With two Q vertices a blue five-set completes in Y, since every L vertex has 3 or 4 contacts.
    for S in combinations(Y,3):
        v=0
        for x in S:v|=contacts[x]
        if v.bit_count()<=2:f.add(*(e[x,y] for x,y in combinations(S,2)))
    for S in combinations(Y,2):
        if (contacts[S[0]]|contacts[S[1]]).bit_count()<=1:f.add(e[S])
    def active_bound(wires,lo,hi,on):
        fixed=wires.count(1)
        wires=[w for w in wires if abs(w)!=1]
        if fixed>hi or fixed+len(wires)<lo:
            f.add(-on);return
        lo-=fixed;hi-=fixed
        lev=f.thresholds(wires,min(hi+1,len(wires)))
        if lo>0:f.add(-on,lev[lo])
        if hi<len(wires):f.add(-on,-lev[hi+1])
    for i in Q:
        c=sum(w>>i&1 for w in A)
        for x in range(16):
            if maskrow[x][i]==-1:continue
            shared=[f.both(maskrow[y][i],e[x,y]) for y in range(16) if y!=x]
            active_bound(shared,c-9,4,maskrow[x][i])
    deficit=sum(w.bit_count() for w in A)-46
    below=[]
    for x in range(16):
        wires=[e[x,y] for y in range(16) if y!=x]+maskrow[x]
        fixed=wires.count(1)
        wires=[w for w in wires if abs(w)!=1]
        d=9-fixed
        levels=f.thresholds(wires,min(len(wires),d+1))
        if d+1<=len(wires):f.add(-levels[d+1])
        f.add(levels[d-deficit] if d-deficit<len(levels) else -1)
        below.extend(-levels[h] if h<len(levels) else 1 for h in range(d-deficit+1,d+1))
    f.bounds(below,deficit,deficit)
    for x in Y:
        if x+1 in Y and contacts[x]==contacts[x+1]:
            rest=[r for r in range(16) if r not in (x,x+1)]
            f.lex([e[x,r] for r in rest],[e[x+1,r] for r in rest])
    perms=list(itertools.permutations(Q))
    stabilizer=[p for k,p in enumerate(perms) if mapped(tuple(sorted(A)),k)==tuple(sorted(A))]
    aut=list(automorphisms(core))
    first=[-maskrow[x][0] for x in L]
    for i in sorted(set(p[0] for p in stabilizer)):
        for p in aut:
            moved=[-maskrow[len(Y)+j][i] for j in p]
            if first!=moved:f.lex(first,moved)
    return f

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--solver',type=Path,required=True)
    p.add_argument('--catalog',type=Path,required=True)
    p.add_argument('--seconds',type=int,default=30)
    p.add_argument('--P',type=int,default=48)
    p.add_argument('--c12',action='store_true')
    p.add_argument('--cases',nargs='*',type=int)
    p.add_argument('--donors',nargs='*',type=int)
    p.add_argument('--prefix',default='pin')
    args=p.parse_args()
    rows=grouped(args.P)
    for idx,A in enumerate(rows):
        if args.cases and idx not in args.cases:continue
        if args.c12 and max(sum(m>>i&1 for m in A) for i in Q)!=12:continue
        n=sum(m.bit_count()>=3 for m in A)
        rows2=(args.catalog/f'r35_{n}.g6').read_bytes().splitlines()
        for donor,row in enumerate(rows2,1):
            if args.donors and donor not in args.donors:continue
            f=build(A,decode(row))
            tag=f'{args.prefix}-{args.P}-{idx}-{donor}'
            cnf=Path(tag+'.cnf');proof=Path(tag+'.drat')
            f.save(cnf)
            try: r=subprocess.run([str(args.solver.resolve()),'-q',str(cnf),str(proof)],timeout=args.seconds,capture_output=True)
            except subprocess.TimeoutExpired:
                print(tag,'TIME',flush=True)
                proof.unlink(missing_ok=True)
                continue
            print(tag,{10:'SAT',20:'UNSAT'}[r.returncode],f.nvars,len(f.clauses),flush=True)
            if r.returncode==20:Path(tag+'.drat.gz').write_bytes(gzip.compress(proof.read_bytes(),mtime=0))
            else:Path(tag+'.sol').write_bytes(r.stdout)
            proof.unlink(missing_ok=True)
if __name__=='__main__':main()

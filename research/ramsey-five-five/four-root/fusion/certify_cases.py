"""Check the joint exclusions by independent interval branching and certified Boolean feasibility."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import sys
from audit_fusion import CATALOGS, HERE, PARENT, PAIRS, Model, catalog, orbit

SOLVER=os.environ.get("CADICAL") or which("cadical") or str(Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical")
CHECKER=os.environ.get("DRAT_TRIM") or which("drat-trim") or str(HERE/"../../../ramsey-irregular-local/drat-trim")

class GraphCNF:
    def __init__(self,t):
        self.t=t
        self.groups=[]
        self.bits=[]
        self.clauses=[]
        vertex=0;edge=0;edge_id={}
        for n in t:
            self.groups.append(list(range(vertex,vertex+n-1)));vertex+=n-1
        for i,j in PAIRS:
            block=[]
            for a,b in product(self.groups[i],self.groups[j]):
                edge+=1;edge_id[a,b]=edge;block.append(edge)
            self.bits.append(block)
        self.vcount=edge
        for S in combinations(range(vertex),5):
            self.clauses.append([edge_id[p] for p in combinations(S,2) if p in edge_id])
    def independent(self,matrices):
        red=set()
        for word,block in zip(matrices,self.bits):
            red.update(e for i,e in enumerate(block) if word>>i&1)
        return all(red.intersection(clause) for clause in self.clauses)
    def decide(self,allowed,base,stats):
        # All full SAT models correspond to independent choices of one literal matrix per link.
        clauses=self.clauses.copy();n=self.vcount
        for domain,bits in zip(allowed,self.bits):
            choose=[]
            for mask in domain:
                n+=1;choose.append(n)
                for ix,edge in enumerate(bits):clauses.append([-n,edge if mask>>ix&1 else -edge])
            clauses.append(choose)
        text=f"p cnf {n} {len(clauses)}\n"+"".join(" ".join(map(str,row))+" 0\n" for row in clauses)
        cnf=base.with_suffix('.cnf');proof=base.with_suffix('.drat')
        cnf.write_text(text)
        result=subprocess.run([SOLVER,'-q',str(cnf),str(proof)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode==20:
            verify=subprocess.run([CHECKER,str(cnf),str(proof)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            assert verify.returncode==0 and b"s VERIFIED" in verify.stdout,verify.stdout[-1000:]
            stats['verified unsat']+=1;return False
        assert result.returncode==10,result.stdout
        if proof.exists():proof.unlink()
        cnf.unlink()
        stats['sat before branching']+=1
        return True

def check_negative(index,model,T,C,library,out):
    graph=GraphCNF(T)
    base=[]
    for p,(a,b) in enumerate(PAIRS):
        z=5-p;A,B=T[a]-1,T[b]-1
        block={}
        for matrix in range(1<<(A*B)):
            domain=library.get((C[z],A+1,B+1,orbit(A,B,matrix)))
            if domain:block[matrix]=domain
        base.append(block)
    stats=Counter();records=[]
    def visit(groups,depth):
        stats['nodes']+=1
        step=stats['nodes'];rec={'node':step,'depth':depth};records.append(rec)
        by_link=list(reversed([set.union(*list(m.values())) for m in groups]))
        reject=model.check(by_link)
        if reject!='survivor':
            rec['excluded']=reject;stats['interval']+=1
            return
        # Transfer all proven per-link deletions to matrices; domains retain their correlations.
        groups=[{m:domain & remain for m,domain in g.items() if domain & remain}
                for g,remain in zip(groups,reversed(model.final_groups))]
        path=out/f"case{index}-node{step}"
        if not graph.decide([sorted(g) for g in groups],path,stats):
            rec['certified blue five']=path.name
            return
        # Choose a small domain partition where individual children differ. If none differ,
        # the true exact interval/matrix projection has a surviving graph, contradicting the claim.
        types=[]
        for p,group in enumerate(groups):
            part=defaultdict(dict)
            for m,domain in group.items():part[frozenset(domain)][m]=domain
            if len(part)>1:types.append((len(part),-len(group),p,list(part.values())))
        assert types,("unexpected surviving matrix",index,step)
        _,_,p,branches=min(types,key=lambda r:r[:3]);rec['link']=PAIRS[p]
        rec['branches']=[sorted(b) for b in branches]
        rec['children']=[]
        for branch in branches:
            child=groups.copy();child[p]=branch
            rec['children'].append(stats['nodes']+1)
            visit(child,depth+1)
    visit(base,0)
    (out/f"case{index}.json").write_text(json.dumps(records,separators=(',',':'))+"\n")
    return dict(stats)

def main():
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    only={int(x) for x in sys.argv[2:]}
    library=catalog()
    rows=(PARENT/'regular.tsv').read_text().splitlines()
    targets=[w for line in (HERE/'alternatives.tsv').read_text().splitlines() if (w:=line.split())]
    counts=Counter()
    for w in targets:
        i=int(w[0])
        if only and i not in only:continue
        d,*rest=map(int,rows[i].split());T,C=rest[:4],rest[4:]
        model=Model(d,T,C,library)
        if w[2]=='FUSED_EXCLUDED':
            stats=check_negative(i,model,T,C,library,out)
            print(i,"certified exclusion",stats,flush=True)
        else:
            assert w[2]=='FUSED_SURVIVOR'
            matrices=list(map(int,w[-6:]))
            assert GraphCNF(T).independent(matrices) and model.check(model.domains(matrices))=='survivor',(i,matrices)
            print(i,"independent matrix survivor",flush=True)
        counts[w[2]]+=1
    print(dict(counts),flush=True)
if __name__=='__main__':main()

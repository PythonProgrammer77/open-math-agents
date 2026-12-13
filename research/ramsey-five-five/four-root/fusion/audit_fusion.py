"""Independently reconstruct marked-link profiles and replay the scalar bound using Fraction."""
import os
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PARENT = Path(os.environ.get("RAMSEY_FOUR_ROOT", HERE / "../../../../coord/ramsey-structure/four-root"))
CATALOGS = Path(os.environ.get("RAMSEY_CATALOG", HERE / "../../../ramsey-degree-ledger"))
sys.path.insert(0, str(PARENT))
from aggregate import spec
PAIRS = tuple(combinations(range(4), 2))
GOAL = Fraction(3, 67)

@lru_cache(None)
def orbit(rows, columns, mask):
    cells = [(i,j) for i in range(rows) for j in range(columns)]
    return min(sum(((mask >> (R[i]*columns+C[j])) & 1) << k for k,(i,j) in enumerate(cells))
               for R in permutations(range(rows)) for C in permutations(range(columns)))

def catalog():
    result = defaultdict(set)
    for n in range(6, 14):
        for word in (CATALOGS/f"r35_{n}.g6").read_bytes().splitlines():
            assert word[0] - 63 == n
            bits = "".join(f"{c-63:06b}" for c in word[1:])
            edges = {tuple((i,j)) for j in range(n) for i in range(j) if bits[j*(j-1)//2+i]=="1"}
            def adj(i, j): return (min(i,j),max(i,j)) in edges
            for u,v in edges:
                for a,b in ((u,v),(v,u)):
                    left  = [x for x in range(n) if x!=a and adj(x,b)]
                    right = [x for x in range(n) if x!=b and adj(x,a)]
                    middle = set(range(n)) - {*left,*right,a,b}
                    assert len(left)+len(right)+len(middle)+2==n
                    m = sum(adj(x,y) << (i*len(right)+j) for i,x in enumerate(left) for j,y in enumerate(right))
                    pp = sum(adj(x,y) for x,y in combinations(middle,2))
                    px = sum(adj(x,y) for x in middle for y in right)
                    py = sum(adj(x,y) for x in middle for y in left)
                    h = len(edges)
                    assert h == pp+px+py+m.bit_count()+len(left)+len(right)+1
                    key = n,len(left)+1,len(right)+1,orbit(len(left),len(right),m)
                    result[key].add((h,pp,px,py,m.bit_count()))
    return result

def audit_table(catalog):
    encoded=defaultdict(set)
    for line in (HERE/"matrix-profiles.tsv").read_text().splitlines():
        n,a,b,m,h,pp,pa,pb,xy=map(int,line.split())
        encoded[n,a,b,m].add((h,pp,pb,pa,xy))
    nn=sum(len(v) for v in encoded.values())
    assert all(v == catalog[n,a,b,orbit(a-1,b-1,m)] for (n,a,b,m),v in encoded.items())
    masks=defaultdict(set)
    for n,a,b,m in encoded:masks[n,a,b].add(m)
    for n,a,b in masks:
        expected={m for m in range(1<<((a-1)*(b-1))) if (n,a,b,orbit(a-1,b-1,m)) in catalog}
        assert masks[n,a,b]==expected
    assert {(n,a,b) for n,a,b,m in catalog}==set(masks)
    print("Independent catalog projection checked",nn,"labelled entries",len(catalog),"orbit keys",flush=True)

class Model:
    def __init__(self,d,T,C,catalog):
        self.t,self.c,self.pool=T,C,catalog
        size,limits,rows=spec([d]*4,T,C,d)
        self.names=sorted(name for name in limits if name.startswith("e_"))
        self.uppers=[limits[name] for name in self.names]
        index={name:i for i,name in enumerate(self.names)}
        self.axes=[];self.weights=[]
        for row,pair in enumerate(PAIRS):
            other=[i for i in range(4) if i not in pair]
            # Parent's PX is the tip whose missing root has larger label.
            P=sum(1<<i for i in pair);X=15^(1<<other[1]);Y=15^(1<<other[0])
            axes=[]
            for u,v in ((P,P),(P,X),(P,Y),(X,Y)):
                name=f"e_{min(u,v)}_{max(u,v)}"
                if name not in index:
                    index[name]=len(self.names);self.names.append(name);self.uppers.append(0)
                axes.append(index[name])
            self.axes.append(axes)
            self.weights.append({h:Fraction(2*C[row]-19,h) for h in range(1,80)})
        self.constraints=[]
        for label,terms,lo,hi in reversed(rows):
            if label.startswith(("link-choice-","block-","unavoidable-score")):continue
            assert lo.denominator==hi.denominator==1
            assert all(a.denominator==1 and a>0 for a in terms.values())
            self.constraints.append((label,[(index[k],int(a)) for k,a in terms.items()],int(lo),int(hi)))
    def domains(self,matrices):
        out=[]
        for p,(a,b) in enumerate(PAIRS):
            key=self.c[5-p],self.t[a],self.t[b],orbit(self.t[a]-1,self.t[b]-1,matrices[p])
            out.append(self.pool.get(key,set()))
        return list(reversed(out))
    def check(self,domains):
        if any(not g for g in domains):return 'unavailable'
        groups=[list(g) for g in domains]
        ub=sum(max(self.weights[z][p[0]] for p in g) for z,g in enumerate(groups))
        if ub<GOAL:return 'score '+str(ub)
        lower=[0]*len(self.names);upper=self.uppers.copy()
        for rnd in range(250):
            changed=False
            for label,co,lo,hi in self.constraints:
                vmin=sum(a*lower[i] for i,a in co)
                vmax=sum(a*upper[i] for i,a in co)
                if vmin>hi or vmax<lo:return f"iteration {rnd} {label} [{vmin},{vmax}] excludes [{lo},{hi}]"
                for i,a in co:
                    nl=max(lower[i],upper[i]-((vmax-lo)//a))
                    nu=min(upper[i],lower[i]+((hi-vmin)//a))
                    if nl>nu:return f"iteration {rnd} {label} empty {self.names[i]} [{nl},{nu}]"
                    changed |= (nl,nu)!=(lower[i],upper[i])
                    lower[i],upper[i]=nl,nu
            maxima=[]
            for z,axis in enumerate(self.axes):
                keep=[p for p in groups[z] if all(lower[i]<=v<=upper[i] for i,v in zip(axis,p[1:]))]
                if not keep:return f"iteration {rnd} empty intersection link {PAIRS[z]}"
                changed |= len(keep)!=len(groups[z]);groups[z]=keep
                maxima.append(max(self.weights[z][p[0]] for p in keep))
            cap=sum(maxima)
            if cap<GOAL:return f"iteration {rnd} score <= {cap} < {GOAL}"
            for z,g in enumerate(groups):
                floor=GOAL-cap+maxima[z]
                keep=[p for p in g if self.weights[z][p[0]]>=floor]
                changed |= len(keep)!=len(g);groups[z]=keep
                values=list(zip(*(p[1:] for p in keep)))
                for i,vals in zip(self.axes[z],values):
                    nl=max(lower[i],min(vals));nu=min(upper[i],max(vals))
                    assert nl<=nu
                    changed |= (nl,nu)!=(lower[i],upper[i])
                    lower[i],upper[i]=nl,nu
            if not changed:
                self.final_groups=[set(g) for g in groups]
                return 'survivor'
        raise RuntimeError("did not stabilize")

def stratum(catalog):
    source=(PARENT/"regular.tsv").read_text().splitlines()
    shapes={int(w[0]):tuple(map(int,w[2:])) for line in (HERE/"shape1234.tsv").read_text().splitlines() if (w:=line.split())}
    memo={}
    targets=[(14,w) for w in (508,892,956,1020)]
    for index,word in targets:
        if index not in memo:
            d,*rest=map(int,source[index].split());T,C=rest[:4],rest[4:];memo[index]=Model(d,T,C,catalog)
        model=memo[index];groups=model.domains(shapes[word])
        assert all(groups)
        before=sum(max(model.weights[z][p[0]] for p in v) for z,v in enumerate(groups))
        reason=model.check(groups)
        assert before>=GOAL and reason not in ('unavailable','survivor') and not reason.startswith('score ')
        print(index,word,"initial upper",before,reason,flush=True)

if __name__=="__main__":
    library=catalog()
    audit_table(library)
    stratum(library)

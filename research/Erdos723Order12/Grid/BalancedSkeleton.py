"""Test labeled internal patterns for a weight-25 pencil collision."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys

def mask(block):return sum(1<<p for p in block)
def cyclic():
    return tuple(sorted({tuple(sorted((x+t)%13 for x in b)) for b in [(0,1,4),(0,2,7)] for t in range(13)}))
def switches(design):
    groups={tuple(sorted(p)):b for b in design for p in combinations(b,2)}
    res={design}
    for four in combinations(design,4):
        h=Counter(p for b in four for p in b)
        if len(h)!=6 or set(h.values())!={2}:continue
        allpairs={p for b in four for p in combinations(b,2)}
        alt=[b for b in combinations(sorted(h),3) if set(combinations(b,2))<=allpairs and b not in four]
        if len(alt)==4:res.add(tuple(sorted((set(design)-set(four))|set(alt))))
    return sorted(res)
def resolve(triples):
    allpairs=set(combinations(range(12),2));used=set()
    for t in triples:
        for p in combinations(t,2):
            if p in used:return None
            used.add(p)
    edges=sorted(allpairs-used)
    assert len(triples)==18 and len(edges)==12
    b=list(triples)+edges;bm=list(map(mask,b))
    by_mask={x:i for i,x in enumerate(bm)}
    opts=[[] for _ in range(12)]
    for j,k,l in combinations(range(18),3):
        used=bm[j]|bm[k]|bm[l]
        if used.bit_count()!=9:continue
        left=4095^used
        for m in range(12):
            if not left>>m&1:continue
            e=by_mask.get(left^(1<<m))
            if e is not None and e>=18:opts[m].append((1<<j)|(1<<k)|(1<<l)|(1<<e))
    if min(map(len,opts))==0:return None
    def visit(left,once,twice,chosen):
        if not left:
            assert once==(1<<30)-1 and twice==(1<<18)-1
            return chosen
        avail={i:[c for c in opts[i] if not c&(twice|(once&~((1<<18)-1))) and
                  all((c&v).bit_count()<=1 for v in chosen.values())] for i in left}
        i=min(left,key=lambda j:len(avail[j]))
        for c in avail[i]:
            ans=visit(left-{i},once|c,twice|(once&c),{**chosen,i:c})
            if ans is not None:return ans
    result=visit(set(range(12)),0,0,{})
    if result is None:return None
    classes=[[j for j in range(30) if result[i]>>j&1] for i in range(12)]
    return dict(blocks=b,classes=classes)
def confirm(o):
    b=list(map(tuple,o['blocks']));c=o['classes'];B=list(map(mask,b))
    assert Counter(p for t in b for p in combinations(t,2))==Counter(combinations(range(12),2))
    for i,r in enumerate(c):
        assert len(r)==4 and sum(B[j] for j in r)==4095-(1<<i)
        assert sum(B[j].bit_count() for j in r)==11
    assert Counter(j for r in c for j in r)==Counter({i:len(t)-1 for i,t in enumerate(b)})
    assert all(len(set(x)&set(y))<=1 for x,y in combinations(c,2))
def main(out):
    designs=switches(cyclic());tried=0
    for d in designs:
        assert Counter(p for t in d for p in combinations(t,2))==Counter(combinations(range(13),2))
        for hole in range(13):
            clean=[tuple(x-int(x>hole) for x in t) for t in d if hole not in t]
            for a,b in combinations(range(20),2):
                tried+=1;res=resolve([t for k,t in enumerate(clean) if k not in (a,b)])
                if res:
                    confirm(res);out.write_text(json.dumps(res,separators=(',',':'))+'\n')
                    print('verified partial-design witness after',tried,'trials');return
    print('no witness in the tested',tried,'two-triple deletions of',len(designs),'labeled designs')
if __name__=='__main__':main(Path(sys.argv[1]))

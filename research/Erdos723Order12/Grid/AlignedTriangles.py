"""Enumerate signed secant traces after fixing the triangles on negative labels."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import argparse, json
from BalancedExterior import complete_trace

LABELS = set(range(12))


def graph6(s):
    assert ord(s[0])-63 == 12
    bits = ''.join(f'{ord(c)-63:06b}' for c in s[1:].strip())
    pairs = [(i,j) for j in range(12) for i in range(j)]
    edges = {frozenset(e) for b,e in zip(bits,pairs) if b=='1'}
    assert Counter(p for e in edges for p in e) == {p:3 for p in LABELS}
    return edges


def triangle_choices(edges):
    triangles = [frozenset(t) for t in combinations(sorted(LABELS),3) if all(frozenset(e) in edges for e in combinations(t,2))]
    for c in range(1,5):
        for ts in combinations(triangles,c):
            if len(set().union(*ts)) != 3*c:continue
            chosen = [e for e in edges if not any(e<=t for t in ts)]
            adj = [frozenset(y for e in chosen if e&t for y in e-t) for t in ts]
            if any(len(a)!=3 for a in adj):continue
            for extra in product(*(sorted(LABELS-t-a) for t,a in zip(ts,adj))):
                pos = [a|{x} for a,x in zip(adj,extra)]
                if all(len(p&q)==1 for p,q in combinations(pos,2)):
                    yield list(zip(ts,pos,extra)),chosen


def model(triangles, double_edges):
    rows=[]; masks=[];columns={}
    def register(features):
        bits=0
        for a in features:
            j=columns.setdefault(a,len(columns));bits |= 1<<j
        return bits
    def features(ns,b):
        return [('pair',p,q) for p,q in combinations(sorted(b),2)]+[('pencil',n,p) for n in ns for p in b]
    needed=register([('pair',p,q) for p,q in combinations(sorted(LABELS),2)]+[('pencil',n,p) for n in LABELS for p in LABELS-{n}]+[('double',tuple(sorted(e))) for e in double_edges]+[('disjoint',i) for i in range(len(triangles))])
    for t,b,_ in triangles:
        col=register(features(t,b));assert col&needed==col;needed ^= col
    for ns in sorted(double_edges,key=lambda s:tuple(sorted(s))) + [frozenset({p}) for p in sorted(LABELS)]:
        for pts in combinations(sorted(LABELS-ns),len(ns)+1):
            b=frozenset(pts);extras=[]
            for i,(t,h,c) in enumerate(triangles):
                nmeet=len(ns&t)+len(b&h)
                if nmeet>1:break
                if nmeet==0:
                    if ns!={c}:break
                    extras.append(('disjoint',i))
            else:
                if len(ns)==2: extras.append(('double',tuple(sorted(ns))))
                mask=register(features(ns,b)+extras)
                if mask & needed==mask:
                    rows.append((ns,b));masks.append(mask)
    incidence=[0]*len(columns)
    for j,mask in enumerate(masks):
        while mask:
            b=mask&-mask;mask ^= b
            incidence[b.bit_length()-1]|=1<<j
    conflicts=[]
    for mask in masks:
        rows_met=0
        while mask:
            b=mask&-mask;mask^=b;rows_met |= incidence[b.bit_length()-1]
        conflicts.append(rows_met)
    return rows,masks,needed,incidence,conflicts


def search(h,edges,budget):
    rows,masks,needed,incidence,conflicts=model(h,edges)
    nodes=0
    def dfs(todo,live):
        nonlocal nodes
        nodes+=1
        if 0<budget<nodes: raise TimeoutError
        if not todo:return []
        left=todo;choices=0;best=len(rows)+1
        while left:
            b=left&-left;left^=b
            choices_at=incidence[b.bit_length()-1]&live;n=choices_at.bit_count()
            if not n:return
            if n<best:best=n;choices=choices_at
        while choices:
            b=choices&-choices;choices^=b;j=b.bit_length()-1
            res=dfs(todo^masks[j],live&~conflicts[j])
            if res is not None:return [j]+res
    try: selection=dfs(needed,(1<<len(rows))-1)
    except TimeoutError:return 'budget',nodes,None
    if selection is None:return 'excluded',nodes,None
    allblocks=[(t,p) for t,p,c in h]+[rows[j] for j in selection]
    witness=dict(blocks=[sorted(b) for t,b in allblocks],classes=[[j for j,(t,b) in enumerate(allblocks) if i in t] for i in range(12)])
    complete_trace(witness)
    return 'verified',nodes,witness


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('graphs',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--min-triangles',type=int,default=1);p.add_argument('--max-triangles',type=int,default=4)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=1000000);p.add_argument('--budget',type=int,default=2000);p.add_argument('--first',action='store_true');p.add_argument('--count',action='store_true');p.add_argument('--export-thick',type=Path);a=p.parse_args()
    a.out.mkdir(exist_ok=True,parents=True);counts=Counter();idx=0
    if a.export_thick:
        mask=lambda b:sum(1<<p for p in b)
        with a.export_thick.open('w') as target:
            for code in a.graphs.read_text().splitlines():
                for h,e in triangle_choices(graph6(code)):
                    if len(h)<2:continue
                    print(idx,len(h),*(v for t,b,c in h for v in (mask(t),mask(b))),len(e),*sorted(mask(t) for t in e),file=target)
                    idx+=1
        print('exported',idx,'marked choices');raise SystemExit(0)
    for ig,line in enumerate(a.graphs.read_text().splitlines()):
        for h,e in triangle_choices(graph6(line)):
            t=len(h)
            if not a.min_triangles<=t<=a.max_triangles:continue
            branch=idx;idx+=1
            if a.count:counts[t]+=1;continue
            if branch<a.start:continue
            if branch>=a.stop:break
            status,n,w=search(h,e,a.budget);counts[t,status]+=1
            print(branch,ig,t,status,n,flush=True)
            if w:
                (a.out/f'witness-{branch}.json').write_text(json.dumps(w,separators=(',',':'))+'\n')
                if a.first:quit()
        if idx>=a.stop and not a.count:break
    print('summary',sorted(counts.items()),flush=True)

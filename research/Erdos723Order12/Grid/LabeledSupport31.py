"""Match the labeled points of support 31 to their prescribed incident block types."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import json,sys
from ExteriorMoments import position_data

def check(o,out,enumerate_all=False,families=False):
    groups={};start=0
    for x,m in enumerate(o['multiplicities']):
        if m:groups[x]=tuple(range(start,start+m));start+=m
    assert start==31
    pats=o['patterns'];y=o['y'];points=position_data(o,y);ids=list(points)
    pair={p:i for i,p in enumerate(combinations(range(31),2))}
    possible=[]
    for pat in pats:
        v=Counter(pat)
        possible.append([tuple(sorted(t for part in z for t in part))
                         for z in product(*(combinations(groups[x],k) for x,k in v.items()))])
    @lru_cache(None)
    def options(t,degree):
        c=Counter(dict(degree));masks=possible[t];ans=[]
        masks=[b for b in masks if all(c[x] for x in b)]
        bits={b:sum(1<<pair[p] for p in combinations(b,2)) for b in masks}
        def rec(rem,available,used,chosen):
            if not rem:
                ans.append((used,tuple(sorted(sum(1<<x for x in b) for b in chosen))));return
            buckets={v:[b for b in available if v in b] for v in rem}
            v=min(rem,key=lambda v:len(buckets[v])-rem[v])
            for selected in combinations(buckets[v],rem[v]):
                left=rem.copy();total=used
                for b in selected:
                    if total&bits[b]:break
                    total|=bits[b];left.subtract(b)
                else:
                    if min(left.values())<0:continue
                    left=+left
                    nxt=[b for b in available if not bits[b]&total and all(x in left for x in b)]
                    rec(left,nxt,total,chosen+list(selected))
        rec(c,masks,0,[])
        return ans
    counts=Counter();examples=[]
    assert not enumerate_all or out.suffix==".txt"
    stream = out.open("w") if enumerate_all else None
    packages = out.open("w") if families else None
    for h,selection in enumerate(product(*(points[x][1] for x in ids))):
        deg=[Counter() for _ in pats]
        for x,chosen in zip(ids,selection):
            for p,k in zip(groups[x],chosen):
                for j in points[x][0][k]:deg[j][p]+=1
        cols=[]
        for t,dd in enumerate(deg):
            candidates=options(t,tuple(sorted(dd.items())))
            if not candidates:break
            cols.append(candidates)
        counts['point assignments']+=1
        if len(cols)<len(pats):continue
        counts['individual families']+=1
        if packages is not None:
            # Reject options conflicting with every option of a second type.
            changed=True
            while changed:
                changed=False
                for i,col in enumerate(cols):
                    mask=0
                    for a,b in col:mask|=a
                    related=[c for j,c in enumerate(cols) if i!=j and any(k&mask for k,_ in c)]
                    rest=[opt for opt in col if all(any(not opt[0]&k for k,_ in c) for c in related)]
                    if not rest:break
                    if len(rest)!=len(col):cols[i]=rest;changed=True
                else:continue
                cols=[];break
            if cols:
                packet=[[list(blocks) for _,blocks in col] for col in cols]
                print(h,len(packet),*(v for col in packet for v in
                      [len(col),len(col[0]),*(b for alt in col for b in alt)]),file=packages)
            continue
        def dfs(tables,used,bs):
            counts['nodes']+=1
            if not tables:
                assert used.bit_count()==465 and len(bs)==128
                yield bs
                return
            good=[[c for c in col if not c[0]&used] for col in tables]
            i=min(range(len(good)),key=lambda j:len(good[j]))
            opts=good.pop(i)
            for k,b in opts:
                yield from dfs(good,used|k,bs+b)
        found=False
        for sol in dfs(cols,0,()):
            found=True
            if stream is not None:
                print(o["index"],h,*sorted(sol),file=stream)
                counts["emitted"]+=1
            else:
                if len(examples)<1:examples.append([h,sorted(sol)])
                break
        if found:
            counts['internal realizations found']+=1
    print('input',o['index'],dict(counts),flush=True)
    if packages is not None:packages.close();return
    if stream is not None:stream.close()
    else:out.write_text(json.dumps(dict(counts=counts,examples=examples),separators=(',',':'))+'\n')
if __name__=='__main__':
    p=Path(sys.argv[1]);idx=int(sys.argv[2])
    check(json.loads(p.read_text())[idx],Path(sys.argv[3]),'--all' in sys.argv,'--families' in sys.argv)

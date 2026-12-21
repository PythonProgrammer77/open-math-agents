"""Propagate degree-one disjoint pairs after verified deletions and inspect the residual design."""
from Exterior30 import *
def run(directory,first_input=False):
    source=('exception0.txt',0,'zero-prune.alive','forced0.json') if first_input else ('rep30-2.txt',147,'support2-cert/147.prune.alive','forced147.json')
    vals=list(map(int,(directory/source[0]).read_text().splitlines()[source[1]].split()))[5:]
    b,P=geometry([[x for x in range(30) if m>>x&1] for m in vals])
    arr=sorted(partitions(b));keep=(directory/source[2]).read_bytes()
    family={i:set(combinations(r,2)) for i,(r,ok) in enumerate(zip(arr,keep)) if ok}
    pc={p:set() for p in P}
    for i,row in family.items():
        for k in row:pc[k].add(i)
    active=set(family);remain=set(P);chosen=[]
    while remain:
        k=min(remain,key=lambda k:(len(pc[k]&active),k))
        cand=pc[k]&active
        if len(cand)!=1:
            if not cand:print('contradiction on pair',k);return
            break
        h=cand.pop();chosen.append(h);remain-=family[h]
        for q in family[h]:active-=pc[q]
    cnt=Counter(len(pc[k]&active) for k in remain)
    print('forced',len(chosen),'sizes',dict(Counter(len(arr[h]) for h in chosen)),'residual candidates',len(active),'uncovered',len(remain),'multiplicities',dict(sorted(cnt.items())),flush=True)
    missing=Counter({i:13-len(x) for i,x in enumerate(b)})
    for h in chosen:missing.subtract(arr[h])
    print('remaining exterior incidences per block',dict(sorted(Counter(missing.values()).items())))
    G={h:{t for t in chosen if h!=t and set(arr[h]).isdisjoint(arr[t])} for h in chosen}
    print('forced empty-line degrees',dict(sorted(Counter(len(a) for a in G.values()).items())))
    pure={h for h in chosen if len(arr[h])==12}
    for h in pure:
        # A size-twelve pencil lies on only one empty line. Its forced neighbors must all be disjoint.
        for u,v in combinations(G[h],2):
            if v not in G[u]:
                print('CONTRADICTION at point with one empty line',h,u,v);return
    (directory/source[3]).write_text(json.dumps(dict(chosen=chosen,active=sorted(active),uncovered=sorted(remain)),separators=(',',':'))+'\n')
if __name__=='__main__':run(Path(sys.argv[1]),'--first' in sys.argv)

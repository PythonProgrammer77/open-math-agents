"""Recover the forced 40-point configuration of support-30 case 2, representative 147."""
from ForcedExterior import *
from itertools import combinations
def build(directory,first_input=False):
    source=('exception0.txt',0,'forced0.json') if first_input else ('rep30-2.txt',147,'forced147.json')
    nums=list(map(int,(directory/source[0]).read_text().splitlines()[source[1]].split()))[5:]
    b,_=geometry([[x for x in range(30) if m>>x&1] for m in nums]);arr=sorted(partitions(b))
    data=json.loads((directory/source[2]).read_text());ids=data['chosen'];active=data['active']
    ext=[set(arr[h]) for h in ids];adj=[{j for j in range(10) if i!=j and e.isdisjoint(ext[j])} for i,e in enumerate(ext)]
    cliques={tuple(sorted({i}|a)) for i,a in enumerate(adj) if len(ext[i])==12}
    # Each generating size-12 pencil has exactly one line disjoint from S.
    assert all(len(q)==4 and all(v in adj[u] for u,v in combinations(q,2)) for q in cliques)
    assert Counter(t for q in cliques for t in combinations(q,2))==Counter((i,j) for i,a in enumerate(adj) for j in a if i<j)
    B=[frozenset(bj|{30+i for i,x in enumerate(ext) if j in x}) for j,bj in enumerate(b)]
    B +=[frozenset(30+i for i in q) for q in sorted(cliques)]
    assert len(B)==130 and all(len(x)==4 for x in B) and Counter(t for x in B for t in combinations(sorted(x),2))==Counter(combinations(range(40),2))
    print('forced four-point lines',len(B),'external lines through the new points',sorted(cliques),flush=True)
    return B
def subplanes(B):
    line={tuple(sorted(p)):b for b in B for p in combinations(b,2)}
    planes=set()
    for h in combinations(range(40),3):
        if h[2] in line[h[:2]]:continue
        S=set(h)
        while len(S)<=13:
            nxt=set.union(S,*(set(line[t]) for t in combinations(sorted(S),2)))
            if S==nxt:break
            S=nxt
        if len(S)==13:planes.add(tuple(sorted(S)))
    return planes
def ternary_rank(B):
    from FiberAffine import reduce_rows
    return len(reduce_rows([[int(i in b) for i in range(40)] for b in B],3))
def main(d,first_input=False):
    B=build(d,first_input);Ps=subplanes(B)
    by_line=[sum(b<=set(p) for p in Ps) for b in B]
    print('ternary rank',ternary_rank(B),'subplanes',len(Ps),'through lines',dict(Counter(by_line)),flush=True)
    print('subplane points multiplicities',dict(Counter(sum(x in p for p in Ps) for x in range(40))),flush=True)
    cert=dict(blocks=[sorted(b) for b in B],subplanes=sorted(Ps),line_multiplicities=by_line)
    (d/('forty-0.json' if first_input else 'forty-147.json')).write_text(json.dumps(cert,separators=(',',':'))+'\n')
if __name__=='__main__':main(Path(sys.argv[1]),'--first' in sys.argv)

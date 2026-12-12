"""Extract and check the marked common link in *every* positive donor pair."""
import csv
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

def decode(s):
    n=ord(s[0])-63
    stream=iter((ord(c)-63)>>i&1 for c in s[1:] for i in range(5,-1,-1))
    rows=[0]*n
    for j in range(n):
        for i in range(j):
            if next(stream):
                rows[i]|=1<<j;rows[j]|=1<<i
    return rows

def vertices(s):
    while s:
        bit=s&-s;s^=bit
        yield bit.bit_length()-1

def induce(g,s):
    vs=list(vertices(s))
    return [sum(1<<k for k,v in enumerate(vs) if g[u]>>v&1) for u in vs]

def edges(g):
    return sum(v.bit_count() for v in g)//2

def fingerprint(g):
    return sorted((r.bit_count(),sorted(g[i].bit_count() for i in vertices(r))) for r in g)

def iso(left,right):
    if fingerprint(left)!=fingerprint(right):return False
    order=sorted(range(len(left)),key=lambda v:-left[v].bit_count())
    def extend(used,matching):
        if len(matching)==len(order):return True
        u=order[len(matching)]
        for i,row in enumerate(right):
            if used>>i&1 or row.bit_count()!=left[u].bit_count():continue
            if all(((row>>j)&1)==((left[u]>>order[k])&1) for k,j in enumerate(matching)):
                if extend(used|(1<<i),matching+[i]):return True
        return False
    return extend(0,[])

def clique5(g):
    def go(S,k):
        if k==1:return bool(S)
        while S.bit_count()>=k:
            bit=S&-S;S^=bit
            if go(S&g[bit.bit_length()-1],k-1):return True
        return False
    return go((1<<len(g))-1,5)

def main(pairs,small):
    files=Path(small).read_bytes()
    assert sha256(files).hexdigest()=="322e7a54e67f4201bd37998ab420afb3eee41b1dcd6b277b7f055bda152da95e"
    catalog=[decode(row.decode()) for row in files.splitlines()]
    assert len(catalog)==12
    rooted=set();unknown=Counter();links=Counter();root_edges=Counter();both=Counter()
    multiplicities=Counter();cross=Counter();row_count=0;identities={}
    for row in csv.DictReader(open(pairs),delimiter="\t"):
        a=decode(row["union_graph6"]);n=len(a);full=(1<<n)-1
        assert n==35 and a[0]&2 and (a[0].bit_count(),a[1].bit_count())==(23,24)
        assert edges(induce(a,a[0]))==103
        blue=[full^v^(1<<i) for i,v in enumerate(a)]
        assert not clique5(a) and not clique5(blue)
        common=a[0]&a[1];assert common.bit_count()==12
        root=(int(row["h23_catalog_line"]),int(row["h23_point"]))
        small_graph=induce(a,common)
        if root not in identities:
            ids=[i for i,g in enumerate(catalog,1) if iso(g,small_graph)]
            assert len(ids)==1;identities[root]=ids[0]
        else:assert iso(catalog[identities[root]-1],small_graph)
        id=identities[root]
        e=edges(induce(a,a[1]));k=int(row["admissible_alignments"])
        links[id]+=1;root_edges[e]+=1;both[id,e]+=1
        multiplicities[root]+=1
        side1=a[0]&~(common|2);side2=a[1]&~(common|1)
        assert (side1.bit_count(),side2.bit_count())==(10,11)
        cross[edges(induce(a,side1)),edges(induce(a,side2))]+=1
        rooted.add(root);row_count+=1;unknown["alignments"]+=k
    print("checked positive donor pairs",row_count,"alignments",unknown["alignments"])
    print("rooted H23 types",len(rooted),"distinct graphs",len({v for v,k in rooted}))
    print("one-based common-link catalog IDs (positive donor pairs)",sorted(links.items()))
    print("triangles through the full-degree root (positive donor pairs)",sorted(root_edges.items()))
    print("exclusive shore edge-count pairs",sorted(cross))
    print("link and full-root triangle pairs",sorted(both))

if __name__=="__main__":main(*sys.argv[1:])

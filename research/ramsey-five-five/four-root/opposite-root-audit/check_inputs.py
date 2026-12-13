"""Rebuild both sets of maximum-site marks, and audit histogram residue intersections."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from math import comb
import argparse,json


def graph(text):
    n=ord(text[0])-63
    data=[ord(v)-63 for v in text[1:]];assert 6*len(data)>=comb(n,2)
    adj=[set() for _ in range(n)]
    for j in range(n):
        for i in range(j):
            bit=comb(j,2)+i
            if data[bit//6]>>(5-bit%6)&1:
                adj[i].add(j);adj[j].add(i)
    return adj


def mark_rows(catalog,signatures):
    selected=set();raw_triangles=0;rows=0
    for line in catalog.read_text().splitlines():
        _,raw=line.split();g=graph(raw);assert len(g)==19 and sum(map(len,g))==180
        H=[i for i,row in enumerate(g) if len(row)>=10]
        assert len(H)==4 and all(j not in g[i] for i,j in combinations(H,2))
        for u in range(19):
            for v in sorted(g[u]):
                if v<=u:continue
                for w in g[u]&g[v]:
                    if w<=v:continue
                    tri=(u,v,w);labels=[]
                    for i in tri:
                        j,k=[q for q in tri if q!=i];m=sum(1 for b in g[j] if b in g[k])
                        assert 1<=m<=4
                        labels.append(4*len(g[i])+m-5)
                    selected.add((19,*sorted(labels)));raw_triangles+=1
        rows+=1
    assert rows==201
    sequences=0
    for line in signatures.read_text().splitlines()[1:]:
        high,status,n8,n9,ref,raw=line.split('\t')
        if status!='realized':continue
        degrees=[8]*int(n8)+[9]*int(n9)+list(map(int,high.split('-')))
        assert sorted(degrees)==sorted(map(len,graph(raw))) and sum(degrees)==200
        for i,j,k in combinations(range(21),3):selected.add((21,*sorted(degrees[q] for q in (i,j,k))))
        sequences+=1
    assert sequences==9
    print('marked triangle inputs',rows,'19-vertex extremal graphs',raw_triangles,'triangles and',sequences,'21-vertex degree sequences')
    print('distinct marked requirements',sorted(Counter(r[0] for r in selected).items()))
    return selected


def read(path):
    out={}
    for line in path.read_text().splitlines()[1:]:
        fields=line.split();key=tuple(map(int,fields[:5]));assert key not in out
        out[key]=fields[5:]
    return out


def residues(text):return set() if text=='-' else set(map(int,text.split(',')))


def check_histograms(four,heavy):
    rec=read(four/'receiver-survivors.tsv');assert len(rec)==343
    proposed=read(four/'joint-histograms.tsv');full_slot=read(heavy/'residues.tsv')
    stars=read(heavy/'star-populations.tsv');certs=json.loads((heavy/'joint-certificates.json').read_text())
    actual={}
    for hist,(edge,loss,choices) in rec.items():
        m,L=int(edge),int(loss);assert len(hist)==5 and sum(hist)==43 and sum((i+19)*n for i,n in enumerate(hist))==2*m
        assert 2*L==hist[2]-11*(hist[0]+hist[4]) and m<=451
        base=set(residues(choices))&residues(full_slot[hist][-1])
        order=sorted(residues(stars[hist][-1]))
        key=','.join(map(str,hist))
        docs=certs.get(key,[]);assert len(docs)<=len(order) and (bool(order)==bool(docs))
        for i,item in enumerate(docs):
            assert item[0]=='dual' or i+1==len(docs) and item[0]=='primal'
            if item[0]=='dual':base.discard(order[i])
        base.intersection_update(order)
        if base:
            actual[hist]=(m,L,base)
            assert all(0<=x<=L and (sum(n*M for n,M in zip(hist,(90,96,100,105,110)))-x)%3==0 for x in base)
    assert actual=={k:(int(v[0]),int(v[1]),residues(v[2])) for k,v in proposed.items()}
    print('all surviving histograms and exact deficit lists match',len(actual),'of',len(rec))


def main():
    p=argparse.ArgumentParser();p.add_argument('four',type=Path);p.add_argument('local',type=Path)
    p.add_argument('signatures',type=Path);a=p.parse_args()
    rows=mark_rows(a.local/'noadj-endpoint19/catalog-201.tsv',a.signatures)
    reference={tuple(map(int,r.split())) for r in (a.four/'marked-local-maxima.tsv').read_text().splitlines()}
    assert reference==rows
    check_histograms(a.four,a.local/'heavy-histograms')


if __name__=='__main__':main()

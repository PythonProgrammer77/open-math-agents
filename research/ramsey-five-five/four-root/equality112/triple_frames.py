"""All ways to identify three marked critical links on their common four vertices."""
from collections import defaultdict
from itertools import permutations, product, combinations
from pathlib import Path
import argparse, json
from shore_degrees import graph6, isomorphisms, points

def compose(p,q):
    return tuple(p[x] for x in q)

def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))

def make(source,out):
    crit=[sum(1<<j for j in range(13) if (j-i)%13 in (1,5,8,12)) for i in range(13)]
    c=points(crit[0]); shore=points(8190^crit[0]); all4=list(permutations(range(4)))
    def embeddings(g,center,marked):
        around=points(g[center])
        induced=[sum(1<<j for j,w in enumerate(around) if g[v]>>w&1) for v in around]
        for f in isomorphisms(induced,crit,around.index(marked)):
            yield [around[k] for k in inverse(f)]
    critautos=list(isomorphisms(crit,crit,0))
    group=[tuple(c.index(p[j]) for j in c) for p in critautos]
    assert len(group)==len(set(group))==4
    def norm(p):
        return min(compose(p,k) for k in group)
    reps=sorted(set(map(norm,all4)))
    def canonical(fr):
        out=[]
        for t in permutations(fr):
            for h in group:
                left=compose(h,inverse(t[0]))
                out.append(tuple(norm(compose(left,q)) for q in t))
        return min(out)
    ids=list(range(len(reps))); alignments=defaultdict(int)
    for a,b in product(reps,repeat=2):alignments[canonical((reps[0],a,b))]+=1
    masks=defaultdict(dict)
    for i,raw in enumerate(source.read_text().splitlines()):
        g=graph6(raw)
        tips=[j for j,x in enumerate(g) if x.bit_count()==13]
        assert len(tips)==2 and g[tips[0]]>>tips[1]&1
        for a,b in (tips,tips[::-1]):
            for left,right in product(embeddings(g,a,b),embeddings(g,b,a)):
                l=[left[z] for z in c];signature=tuple(l.index(right[z]) for z in c)
                m=sum(1<<(8*j+k) for j,x in enumerate(shore) for k,y in enumerate(shore) if g[left[x]]>>right[y]&1)
                assert m.bit_count()==42
                assert m not in masks[signature] or masks[signature][m]==i
                masks[signature][m]=i
    layouts=[]
    out.mkdir(parents=True,exist_ok=True)
    for n,(fr,mult) in enumerate(sorted(alignments.items())):
        M=[]
        for i,j in combinations(range(3),2):
            key=compose(inverse(fr[i]),fr[j])
            M.append(sorted(masks[key].items()))
        adj=[0]*31
        def edge(v,w):
            adj[v]|=1<<w;adj[w]|=1<<v
        for i,j in combinations(range(3),2):edge(i,j)
        for i in range(3):
            for j in range(3,7):edge(i,j)
            for j in range(3):
                if i!=j:
                    for k in range(8):edge(i,7+8*j+k)
            embed={0:i,**{v:3+fr[i][j] for j,v in enumerate(c)},**{v:7+8*i+j for j,v in enumerate(shore)}}
            for v,w in combinations(range(1,13),2):
                if crit[v]>>w&1:edge(embed[v],embed[w])
        rec={'frame':fr,'multiplicity':mult,'masks':[len(x) for x in M],'cores':len(M[0])*len(M[1])*len(M[2])}
        layouts.append(rec)
        with (out/f'frame{n}.txt').open('w') as h:
            print(*adj,file=h)
            for domain in M:
                print(len(domain),file=h)
                for m,i in domain:print(m,i,file=h)
        print(n,mult,rec['masks'],rec['cores'],flush=True)
    (out/'frames.json').write_text(json.dumps(layouts,separators=(',',':'))+'\n')
    assert sum(alignments.values())==36
    print('normalized cases',len(layouts),'assignments',sum(r['cores'] for r in layouts),'36-label total',sum(r['cores']*r['multiplicity'] for r in layouts))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('folder',type=Path);a=p.parse_args();make(a.source,a.folder)

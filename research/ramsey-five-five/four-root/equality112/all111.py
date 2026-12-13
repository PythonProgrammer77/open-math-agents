"""At equality e_B(E)=20 every exterior row meets each eight-shore in 4 or 5 blues."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json,sys,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from link_roles import graph6


def points(m):return [v for v in range(22) if (m>>v)&1]

def setup(g):
    tips=[i for i,adj in enumerate(g) if adj.bit_count()==13];assert len(tips)==2;a,b=tips;assert g[a]>>b&1;T=(1<<a)|(1<<b);C=g[a]&g[b];left=g[a]&~(C|T);right=g[b]&~(C|T);assert C.bit_count()==4 and left.bit_count()==right.bit_count()==8
    full=(1<<22)-1
    @lru_cache(None)
    def clique(m,red,n):
        if n==1:return bool(m)
        while m.bit_count()>=n:
            k=(m&-m).bit_length()-1;m&=m-1
            if clique(m&(g[k] if red else ~g[k]),red,n-1):return True
        return False
    def contacts(U):
        opts=[]
        for k in (4,5):
            for q in combinations(points(U),k):
                m=sum(1<<i for i in q)
                if not clique(m,False,3):opts.append(m)
        assert len(opts)==32;return opts
    U,V=contacts(left),contacts(right)
    return T,C,U,V,clique


def run(src,out):
    allrows=[];full=(1<<22)-1;tally=Counter();total=Counter()
    for j,raw in enumerate(src.read_text().splitlines()):
        g=graph6(raw);T,C,U,V,clique=setup(g);rows=[]
        for a in U:
            for b in V:
                B=T|a|b
                if not clique(B,False,4):rows.append(B)
        # A distinct exterior vertex can repeat a contact row only if one edge color is possible.
        adj=[];vertices=[];flags=[]
        for i,r in enumerate(rows):
            same=int(not clique(full^r,True,3))+2*int(not clique(r,False,3));assert same!=3
            vertices.extend([i]*(3 if same else 1))
        for k,i in enumerate(vertices):
            mask=0
            for l,z in enumerate(vertices[:k]):
                m=rows[i];q=rows[z]
                if not clique(full&~(m|q),True,3) or not clique(m&q,False,3):mask|=1<<l
            adj.append(mask)
        def find(S,n):
            if not n:return []
            while S.bit_count()>=n:
                v=S.bit_length()-1;S^=1<<v
                res=find(S&adj[v],n-1)
                if res is not None:return res+[v]
            return None
        any4=find((1<<len(vertices))-1,4);positive=any4 is not None;tally[positive]+=1;total['rows']+=len(rows)
        allrows.append({'donor':j,'graph':raw,'uniform_rows':rows,'four_witness':None if not positive else [rows[vertices[v]] for v in any4]})
    out.write_text(json.dumps(allrows,separators=(',',':'))+'\n');print('independent 111-edge donors',len(allrows),'passing/failing four-uniform local pair compatibility',tally[True],tally[False],'uniform rows',total['rows'])
    print('single-row counts',dict(sorted(Counter(len(x['uniform_rows']) for x in allrows).items())))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('donors',type=Path);p.add_argument('out',type=Path);a=p.parse_args();run(a.donors,a.out)

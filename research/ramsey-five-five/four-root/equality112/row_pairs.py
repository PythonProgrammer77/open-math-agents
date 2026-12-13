"""Exact two-vertex extension test at the maximum private-class size of H112."""
import argparse,json,sys
from collections import Counter
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from link_roles import graph6


def classify(f,out):
    g=graph6(f.read_text().strip());full=(1<<22)-1
    @lru_cache(None)
    def blue_four(s):
        if s.bit_count()<4:return False
        i=(s&-s).bit_length()-1;r=s&(s-1)
        return blue_four(r) or has_triangle(r&~g[i],False)
    @lru_cache(None)
    def has_triangle(s,red):
        if s.bit_count()<3:return False
        i=(s&-s).bit_length()-1;r=s&(s-1);q=r&(g[i] if red else ~g[i]);top=q
        while q:
            j=(q&-q).bit_length()-1;q&=q-1
            if q&(g[j] if red else ~g[j]):return True
        return has_triangle(r,red)
    rows=[]
    def grow(last,mask,n):
        if n==13:rows.append(mask);return
        for i in range(last,22-(13-n)+1):
            m=mask|1<<i
            if not blue_four(m):grow(i+1,m,n+1)
    grow(0,0,0);assert len(rows)==588
    tips=sum(1<<i for i in range(22) if g[i].bit_count()==13);C=g[(tips&-tips).bit_length()-1]&g[tips.bit_length()-1]
    counts=Counter();by=Counter();inter=Counter();matrix=[[] for _ in rows]
    for i,x in enumerate(rows):
        for j in range(i,len(rows)):
            y=rows[j];allowed=int(not has_triangle(full&~(x|y),True))+2*int(not has_triangle(x&y,False));counts[allowed]+=1;inter[(x&y).bit_count(),allowed]+=1
            tx=(x&tips).bit_count();ty=(y&tips).bit_count();by[min(tx,ty),max(tx,ty),allowed]+=1
            matrix[i].append(allowed)
    file={'rows':rows,'allowed_upper_rows':[''.join(map(str,r)) for r in matrix],'counts':dict(counts),'intersection':[list(k)+[v] for k,v in sorted(inter.items())],'by_blue_tips':[list(k)+[v] for k,v in sorted(by.items())]}
    out.write_text(json.dumps(file,separators=(',',':'))+'\n')
    print('unordered row pairs with repetition',sum(counts.values()), 'neither, red only, blue only, both',*[counts[i] for i in range(4)])
    for q in combinations_with_replacement(range(3),2):print(q,*[by[*q,k] for k in range(4)])
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('graph',type=Path);p.add_argument('out',type=Path);x=p.parse_args();classify(x.graph,x.out)

"""Check whether four common-blue exterior vertices can realize two pentagon families on both shores at once."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
import argparse,json
from all111 import setup,graph6,points

def families(five):
    pairs=[(a,b) for a,b in combinations(five,2) if (a&b).bit_count()==4];assert len(pairs)==2;return pairs

def main(src,dest):
    outputs=[];summary=Counter()
    for raw in src.read_text().splitlines():
        g=graph6(raw);T,C,U,V,clique=setup(g);su=families([q for q in U if q.bit_count()==5]);sv=families([q for q in V if q.bit_count()==5]);dom={}
        for i,j in product(range(2),repeat=2):dom[i,j]=[T|a|b for a,b in product(su[i],sv[j]) if not clique(T|a|b,False,4)]
        witness=None
        for table in (((0,0),(0,0),(1,1),(1,1)),((0,0),(0,1),(1,0),(1,1)),((0,1),(0,1),(1,0),(1,0))):
            for rows in product(*(dom[q] for q in table)):
                for colors in range(1,63):
                    E=list(combinations(range(4),2));ok=True
                    for bits in range(1,16):
                        J=points(bits);k=len(J)
                        if k==1:continue
                        for red in (False,True):
                            if any(bool((colors>>E.index((i,j)))&1)!=red for i,j in combinations(J,2)):continue
                            common=(1<<22)-1
                            for v in J:common&=~rows[v] if red else rows[v]
                            if clique(common,red,5-k) or (k==4 and not red):ok=False;break
                        if not ok:break
                    if ok:witness=(table,rows,colors);break
                if witness:break
            if witness:break
        summary[bool(witness)]+=1;outputs.append({'graph':raw,'domains':[[k,len(v)] for k,v in sorted(dom.items())],'witness':witness})
    dest.write_text(json.dumps(outputs,separators=(',',':'))+'\n');print('four vertices simultaneously carry both full pentagon quotas with zero blue contacts to C:',summary[True], 'of',len(outputs));print('joint family-domain sizes',dict(Counter(tuple(x[1] for x in q['domains']) for q in outputs)))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('catalog',type=Path);p.add_argument('out',type=Path);a=p.parse_args();main(a.catalog,a.out)

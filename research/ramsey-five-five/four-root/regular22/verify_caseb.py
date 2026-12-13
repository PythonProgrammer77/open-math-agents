"""Check the cited local witnesses, eighty exceptional graphs and an exact H-empty five-deck."""
from fractions import Fraction
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse,json
from cnf_tools import decode
from deck import make
HERE=Path(__file__).resolve().parent
def check_local(n,h):
    E=set(map(tuple,json.loads((HERE/f'ind-{n}-{h}.json').read_text())))
    for k,val in ((4,True),(5,False)):
        assert not any(all((p in E)==val for p in combinations(v,2)) for v in combinations(range(n),k))
    assert not any(e in E for e in combinations(range(h),2))
    deg=[sum(i in e for e in E) for i in range(n)]
    assert deg[:h]==[13]*h and max(deg[h:])<=12
    print('explicit independent saturated neighbors',n,h,'edges',len(E),'maximum remaining degree',max(deg[h:]))
def main():
 p=argparse.ArgumentParser();p.add_argument('--catalog',required=True,type=Path);p.add_argument('--four-cycle-catalog',required=True,type=Path);a=p.parse_args()
 for n,h in ((22,3),(22,4),(20,4)):check_local(n,h)
 raw=a.four_cycle_catalog.read_bytes();assert sha256(raw).hexdigest()=='583b5e14390575db524bbbab43766a21792c647a266a3fc32e32abe52fc31951'
 hist=Counter()
 for row in raw.splitlines():
  g=decode(row);hi={i for i,S in enumerate(g) if len(S)==13}
  assert len(hi)==4 and all(len(g[i]&hi)==2 for i in hi)
  for i in set(range(22))-hi:hist[len(g[i]&hi)]+=1
 assert hist=={2:800,3:640}
 print('80 four-cycle catalogs; other-vertex red contacts to the quartet',sorted(hist.items()))
 for stem,mr,mb in [('deck-10-10.json',10,10)]:
  var,ub,rows,names=make(a.catalog,mr,mb);kind,primal=json.loads((HERE/stem).read_text());assert kind=='primal'
  assert all(type(i) is int and 0<=i<len(var) and type(n) is int and type(d) is int and d>0 for i,n,d in primal)
  x={i:Fraction(n,d) for i,n,d in primal};assert len(x)==len(primal) and all(0<=v<=ub[i] for i,v in x.items())
  for lo,hi,w in rows:
   val=sum(c*x.get(j,0) for j,c in w.items());assert (lo is None or lo<=val) and (hi is None or val<=hi)
  print('exact five-deck with both color codegrees at most 10:',len(var),'columns,',len(rows)-1,'mathematical constraints,',len(x),'positive entries')
if __name__=='__main__':main()

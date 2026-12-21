"""Round only the integer genus parameters; replay the local rank populations in a separate exact solve."""
from CoupleLayer import *
import GenusThree as triple
def collect(d):
    normalized=(d/'coupled-square.sol').read_text();assert normalized.startswith('status = OPTIMAL')
    vals={s:Q(v) for s,v in re.findall(r'^([pfaz][0-9_]+) = (\S+)$',normalized,re.M)}
    rows,_=coupled(d,0,73,73,7)
    for row,rel in rows:
        got=row.get(None,0)+sum(x*vals.get(k,0) for k,x in row.items() if k is not None)
        assert got==0 if rel=='=' else got>=0
    C,D,sizes,ineq=setup(d)
    x=[round(s*vals.get('z'+str(i),0)) for i,s in enumerate(sizes)]
    assert all(a[0]+sum(u*v for u,v in zip(a[1:],x))>=0 for a in ineq)
    A=[int(a[0])+sum(int(v)*j for v,j in zip(a[1:],x)) for a in C]
    triple.verify(A)
    file=Path(__file__).with_name('coupled-genus-three.json')
    file.write_text(json.dumps(list(map(str,A)),separators=(',',':'))+'\n')
    local=problem('Grid/coupled-genus-three.json',0,3,73,73,1)
    for j in range(73,76):
        for t in bounds(j,79,1):
            if t>7:local.append((var(f'p{j}_{t}'),'='))
    write(local,d/'rounded-local.lp')
    print('continuous coupled model and rounded genus spectrum both checked; local replay pending',flush=True)
if __name__=='__main__':collect(Path(sys.argv[1]))

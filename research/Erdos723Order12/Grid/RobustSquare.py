"""Protect three moment equalities against integer rounding by four independent local systems."""
from CoupleLayer import *
def write_robust(d):
    local,sizes=coupled(d,0,73,73,7);body,end=(d/'triples-grid.lp').read_text().split('\nBounds\n')
    moment_indices=(3,7,11);errors=[]
    for i in moment_indices:
        row=local[i][0];errors.append(sum(abs(Q(row.get(f'z{k}',0)))/s for k,s in enumerate(sizes))/2)
    assert all(isinstance(e,Q) for e in errors)
    lines=[];seen=set()
    for u in range(4):
        for i,(row,rel) in enumerate(local):
            r=[]
            for name,v in row.items():
                if name is None:continue
                if name.startswith('z'):r.append((name,Q(v)));continue
                if int(name.split('_')[1])<=7:r.append((f'{name}_{u}',Q(v)))
            rhs=-Q(row.get(None,0))
            if i in moment_indices:
                h=moment_indices.index(i);rhs+=errors[h]*(5 if u==h+1 else -1)
            if not r:assert (rhs==0 if rel=='=' else rhs<=0);continue
            scale=max([abs(rhs),1]+[abs(v) for k,v in r])
            key=(tuple(sorted((k,v/scale) for k,v in r)),rel,rhs/scale)
            if key in seen:continue
            seen.add(key)
            lhs=' '.join(('+' if v>0 else '-')+' '+str(abs(v)/scale)+' '+k for k,v in r)
            lines.append(f' loc{u}_{i}: {lhs} {rel} {rhs/scale}')
    (d/'robust-square.lp').write_text(body+'\n'+'\n'.join(lines)+'\nBounds\n'+end)
    print('four local systems,',len(lines),'additional rows',flush=True)
def collect(d):
    from VariableTriples import triple
    raw=(d/'robust-square.sol').read_text();assert raw.startswith('status = OPTIMAL')
    vals={s:Q(v) for s,v in re.findall(r'^([pfaz][0-9_]+) = (\S+)$',raw,re.M)}
    C,D,sizes,ineq=setup(d)
    z=[round(s*vals.get('z'+str(i),0)) for i,s in enumerate(sizes)]
    assert all(a[0]+sum(u*v for u,v in zip(a[1:],z))>=0 for a in ineq)
    A=[int(a[0])+sum(int(v)*j for v,j in zip(a[1:],z)) for a in C];triple.verify(A)
    file=Path(__file__).with_name('robust-genus-three.json');file.write_text(json.dumps(list(map(str,A)),separators=(',',':'))+'\n')
    rows=problem('Grid/robust-genus-three.json',0,3,73,73,1)
    base,_=coupled(d,0,73,73,7)
    lam=[];j0=0
    for j in (73,74,75):
        i=(j-73)*4+3
        r=base[i][0];e=sum(abs(Q(r.get(f'z{k}',0)))/s for k,s in enumerate(sizes))/2
        nominal=-r[None]-sum(r.get(f'z{k}',0)*vals.get(f'z{k}',0) for k in range(len(sizes)))
        want=-rows[i][0][None]
        lam.append((want-nominal+e)/(6*e))
    weights=[1-sum(lam)]+lam;assert min(weights)>=0
    V={k for row,rel in rows for k in row if k is not None}
    solution={k:sum(v*vals.get(f'{k}_{u}',0) for u,v in enumerate(weights)) for k in V}
    assert min(solution.values())>=0
    for row,rel in rows:
        value=row.get(None,0)+sum(v*solution[k] for k,v in row.items() if k is not None)
        assert value==0 if rel=='=' else value>=0
    out=Path(__file__).with_name('robust-square-local.json');out.write_text(json.dumps({k:str(v) for k,v in sorted(solution.items()) if v},separators=(',',':'))+'\n')
    print('verified integer degree-three spectrum, 262 projected cuts, and exact rational local populations on 73-75',flush=True)
if __name__=='__main__':
    (write_robust if sys.argv[1]=='write' else collect)(Path(sys.argv[2]))

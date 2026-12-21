"""Replay the replacement integer spectrum and the rational two-point interval, from saved data."""
from SquareLayerLP import problem
from MomentLayers import spectra,transform
from SquareFlags import populations
from math import comb
from fractions import Fraction as Q
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
def verify():
    file='Grid/robust-genus-three.json'
    s=spectra(file);D=[s[0]]+[transform(a,3**g,78) for g,a in enumerate(s) if g]
    x={k:Q(v) for k,v in json.loads((HERE/'robust-square-local.json').read_text()).items()};assert min(x.values())>=0
    cs=problem(file,0,3,73,73,1)
    for row,rel in cs:
        v=row.get(None,0)+sum(c*x.get(k,0) for k,c in row.items() if k is not None);assert v==0 if rel=='=' else v>=0
    path=HERE/'cubic-cuts.json.xz'
    import lzma
    cuts=json.loads(lzma.decompress(path.read_bytes()))
    def moments(A,j):
        return [sum(comb(157-i,j-i)*v for i,v in enumerate(a[:j+1])) for a in A]
    for c in cuts:
        A=(s,D)[c['side']];j=c['j'];form={(u,t):v for u,t,v in c['form']}
        v=Q(0)
        for u,poly in zip(range(j,j+3),c['polys']):
            p=list(map(Q,poly))
            assert all(sum(a*3**(t*i) for i,a in enumerate(p))>=form.get((u,t),0) for t in range(max(0,u-79+c['side']),min(78+c['side'],u)+1))
            v+=sum(a*m for a,m in zip(p,moments(A,u)))
        assert v>=0
    print(len(cs),'ordinary square constraints,',len(cuts),'cubic projections verified with exact rational and integer arithmetic')
if __name__=='__main__':verify()

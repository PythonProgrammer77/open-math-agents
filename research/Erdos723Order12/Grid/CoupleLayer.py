"""Fix the integer third spectrum and solve for actual rank variables on one two-point interval."""
from SquareLayerLP import *
from VariableTriples import setup
from flint import fmpz_mat
from fractions import Fraction as Q

def coupled(directory,side,first,last,cap):
    C,D,sizes,cons=setup(directory);S=C if side==0 else D
    n=157
    rows=problem('Grid/revised-genus-three.json',side,3,first,last,1)
    for j in range(first,last+3):
        row,rel=rows[4*(j-first)+3];assert rel=='='
        v=[sum(comb(n-i,j-i)*int(S[i][k]) for i in range(j+1)) for k in range(len(sizes)+1)]
        v=[Q(x,comb(n,j)) for x in v]
        row[None]=-v[0]
        for k,(z,u) in enumerate(zip(v[1:],sizes)):
            if z:row[f'z{k}']=-z*u
        if cap>=0:
            # A restricted witness search only. Impossible on this face gives no exclusion.
            for t in bounds(j,79-side,1):
                if t>cap:rows.append((var(f'p{j}_{t}'),'='))
    return rows,sizes

def run(d,side,first,last,cap):
    raw=(d/'triples-grid.lp').read_text()
    body,end=raw.split('\nBounds\n')
    rows,z=coupled(d,side,first,last,cap)
    output=[]
    for i,(row,rel) in enumerate(rows):
        v=Q(-row.get(None,0))
        x=[(k,Q(u)) for k,u in row.items() if k is not None and u]
        if not x:assert v<=0 if rel=='>=' else v==0;continue
        scale=max([abs(v),1]+[abs(s) for k,s in x])
        text=' '.join(('+' if a>0 else '-')+' '+str(abs(a)/scale)+' '+k for k,a in x)
        output.append(f' l{i}: {text} {rel} {v/scale}')
    (d/'coupled-square.lp').write_text(body+'\n'+'\n'.join(output)+'\nBounds\n'+end)
    print('joint system',len(z),'genus parameters and',len(output),'additional local rows',flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),*map(int,sys.argv[2:]))

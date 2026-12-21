"""Product Fourier inequalities for a shortening to six or seven concurrent directions."""
from functools import reduce
from itertools import combinations_with_replacement
from math import gcd
from collections import Counter,defaultdict
from pathlib import Path
import json,sys
from PencilFourier import TYPES,COST

def allowed(a):
    if all(j==0 for j in a):return True
    if sum(j!=0 for j in a)<=5:return False
    t=sum(COST[j] for j in a)
    if t%3 or t<39:return False
    if t==39 and (8 in a or sum(TYPES[j][1]==TYPES[j][2] for j in a)>1):return False
    return True

def fourier_table(t,table):
    all_shapes=list(combinations_with_replacement(range(9),t))
    sig=lambda a:sum(16**j for j in a)
    words=[a for a in all_shapes if allowed(a)]
    cols=[]
    for a in words:
        layer={0:1}
        for j in a:
            nxt=defaultdict(int)
            for b,n in layer.items():
                for i,row in enumerate(table):
                    if row[j]:nxt[b+16**i]+=n*row[j]
            layer=nxt
        cols.append([layer.get(sig(b),0) for b in all_shapes])
    return all_shapes,words,cols

def model(d,t):
    tab=json.loads((d/'pencil-fourier.json').read_text())['character_table']
    shapes,words,cols=fourier_table(t,tab)
    root=TYPES.index((1,1,10))
    lower={(0,)+(root,)*(t-1):1584*t,(root,)*t:1584*(13-t)}
    rows=[]
    for j,b in enumerate(shapes):
        if j==0:continue
        row=[col[j]-lower.get(b,0) for col in cols]
        den=reduce(gcd,row,0) or 1
        rows.append((j,[v//den for v in row]))
    return words,rows

def write(d,t):
    w,r=model(d,t)
    print(t,len(w),'primal shapes',len(r),'Fourier inequalities',flush=True)
    with (d/f'pencil-{t}.lp').open('w') as f:
        def terms(a):
            return ' '.join(f'{"+" if v>0 else "-"} {abs(v)} x{i}' for i,v in enumerate(a,1) if v)
        print('Maximize\n obj: '+terms([1]*(len(w)-1))+'\nSubject To',file=f)
        for j,v in r:
            if min(v)>=0:continue
            print(f' r{j}: {terms(v[1:])} >= {-v[0]}',file=f)
        print('End',file=f)
if __name__=='__main__':write(Path(sys.argv[1]),int(sys.argv[2]))

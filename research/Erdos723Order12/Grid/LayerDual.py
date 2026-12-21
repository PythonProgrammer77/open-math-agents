"""Produce and independently replay signed combinations of consecutive-layer equations."""
from SquareLayerLP import *
def normalized(rows):
    seen=set();out=[]
    for i,(row,rel) in enumerate(rows):
        row={k:Q(x) for k,x in row.items() if x}
        if not any(k is not None for k in row):continue
        scale=max(1,max(map(abs,row.values())));r={k:v/scale for k,v in row.items()}
        key=(tuple(sorted(((k or '',v) for k,v in r.items()))),rel)
        if key in seen:continue
        seen.add(key);out.append((i,r,rel))
    return out
def generate(rows,path):
    src=normalized(rows);cols={};eq=[]
    for i,row,rel in src:
        if rel=='=':eq.append(i)
        for k,v in row.items():cols.setdefault(k,[]).append((i,v))
    L=['Minimize',' obj: 0 y'+str(src[0][0]),'Subject To']
    for n,(k,xs) in enumerate(cols.items()):
        terms=' '.join(('+' if v>0 else '-')+' '+str(abs(v))+' y'+str(i) for i,v in xs)
        L.append(f' c{n}: {terms} '+('= -1' if k is None else '<= 0'))
    path.write_text('\n'.join(L+['Bounds']+[f' y{i} free' for i in eq]+['End','']))
def verify(rows,terms):
    out={}
    for i,v in terms:
        row,rel=rows[i];v=Q(v)
        assert rel=='=' or v>=0
        out=add(out,row,v)
    assert out.get(None,0)<0 and all(y<=0 for k,y in out.items() if k is not None)
    print('exact Farkas certificate',len(terms),'nonzero row multipliers, constant',out[None],flush=True)
def collect(rows,sol,cert):
    src=normalized(rows)
    raw=sol.read_text();assert raw.startswith('status = OPTIMAL')
    ys={int(i):Q(x) for i,x in re.findall(r'^y(\d+) = (\S+)$',raw,re.M)}
    out=[]
    for i,r,rel in src:
        y=ys.get(i,0)
        if y:
            scale=max(1,max(map(abs,rows[i][0].values())))
            out.append([i,str(y/scale)])
    verify(rows,out);cert.write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
    mode,folder,name,file,side,degree,first,last,H=sys.argv[1:]
    rows=problem(file,int(side),int(degree),int(first),int(last),int(H));d=Path(folder);f=Path(__file__).with_name(name+'.json')
    if mode=='write':generate(rows,d/(name+'.lp'))
    elif mode=='collect':collect(rows,d/(name+'.sol'),f)
    else:verify(rows,json.loads(f.read_text()))

"""Add the projected matching criterion to existing cell-edge constraints as auxiliary variables."""
from collections import defaultdict
from pathlib import Path
from itertools import combinations
from math import comb
import argparse,json
from aggregate import EDGES,spec,verify
from transversal_cover import requirements


def add(variables,rows,t,c,capacities,blocks):
    cap=defaultdict(dict)
    for l in capacities.read_text().splitlines()[1:]:
        n,a,b,h,_,top=map(int,l.split());cap[n,a,b][h]=top
    lookup=defaultdict(list)
    for l in blocks.read_text().splitlines()[1:]:
        n,a,b,h,*_=map(int,l.split());lookup[n,a,b].append(h)
    sizes=tuple(v-1 for v in t)
    opts=requirements(sizes)
    names=[f'transversal_{i}' for i in range(len(opts))]
    assert not set(names)&variables.keys()
    variables.update(dict.fromkeys(names,1))
    rows.append(('choose-label-intersections',dict.fromkeys(names,1),1,1))
    for k,(i,j) in enumerate(EDGES):
        a,b=EDGES[5-k];role=(c[5-k],min(sizes[i],sizes[j]),max(sizes[i],sizes[j]))
        # The data labels the tip sizes in opposite-root order in the original
        # block variables. Only h is used; the selected embeddings remain free.
        co={v:load[k] for v,(load,labels) in zip(names,opts) if load[k]}
        for idx,h in enumerate(lookup[c[5-k],t[j],t[i]]):
            var=f'link_{a}{b}_{idx}';assert var in variables
            co[var]=-cap[role][h]
        rows.append((f'link-matching-overlap-{i}-{j}',co,None,0))
    return opts

def main():
    ap=argparse.ArgumentParser();ap.add_argument('record',type=Path);ap.add_argument('capacities',type=Path)
    ap.add_argument('out',type=Path);ap.add_argument('--seconds',type=int,default=20);ap.add_argument('--verify',action='store_true')
    z=ap.parse_args();base=Path(__file__).resolve().parent
    r=json.loads(z.record.read_text());d,t,c=r['degrees'],r['t'],r['c']
    dis=r.get('disjoint',False) or 'hist' in r
    if 'hist' in r:
        from joined_model import model
        x,variables,rows=model(d,t,c,r['hist'],True,True)
    else:x,variables,rows=spec(d,t,c,r.get('regular',0),r.get('cell_rows',False),r.get('pair_cuts',()),dis)
    opts=add(variables,rows,t,c,z.capacities,base/('matching-link-blocks.tsv' if dis else 'link-blocks.tsv'))
    if z.verify:
        record=json.loads(z.out.read_text());w=record['witness'];verify(variables,rows,w)
        print(len(opts),'possible minimal overlap vectors;',len(variables),'integer variables;',len(rows),'verified rows');return
    import highspy as hs
    h=hs.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('time_limit',z.seconds)
    xs={k:h.addVariable(lb=0,ub=v,type=hs.HighsVarType.kInteger) for k,v in variables.items()}
    for name,co,lo,hi in rows:
        v=h.expr()
        for k,w in co.items():v+=float(w)*xs[k]
        if lo is not None and lo==hi:h.addConstr(v==float(lo))
        else:
            if lo is not None:h.addConstr(v>=float(lo))
            if hi is not None:h.addConstr(v<=float(hi))
    h.run();rec=dict(status=h.modelStatusToString(h.getModelStatus()),degrees=d,t=t,c=c,variables=len(variables),rows=len(rows))
    if h.getSolution().value_valid:
        w={k:round(h.val(v)) for k,v in xs.items()};verify(variables,rows,w)
        rec['witness']=w
        rec['labels']=next(labels for i,(load,labels) in enumerate(opts) if w[f'transversal_{i}'])
    z.out.write_text(json.dumps(rec,indent=2)+'\n')
    print(rec['status'],len(variables),'variables',len(rows),'rows','exact point' if 'witness' in rec else 'no point')
if __name__=='__main__':main()

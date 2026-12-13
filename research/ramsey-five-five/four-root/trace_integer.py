"""Independently checkable integer branching for the small degree correlation systems."""
from collections import Counter
from fractions import Fraction as F
from math import floor,lcm
from pathlib import Path
import argparse,json
from degree_pairs import model,check


def verify_node(ub,rows,low,high,node):
    if 'split' in node:
        j,k=node['split'];assert 0<=j<len(ub) and low[j]<=k<high[j]
        l=list(low);r=list(high);r[j]=k;l[j]=k+1
        verify_node(ub,rows,low,r,node['left']);verify_node(ub,rows,l,high,node['right'])
    else:
        ray=node['ray'];assert len(ray)==len(rows) and all(type(y)==int for y in ray)
        required=sum(y*(a if y>=0 else b) for y,(_,a,b) in zip(ray,rows))
        z=[sum(y*c[j] for y,(c,_,_) in zip(ray,rows)) for j in range(len(ub))]
        assert sum(v*(h if v>=0 else l) for l,h,v in zip(low,high,z))<required


def proof(ub,rows):
    import highspy as hs
    h=hs.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.setOptionValue('presolve','off')
    xs=[h.addVariable(lb=0,ub=b) for b in ub]
    for co,l,u in rows:
        e=h.expr()
        for c,x in zip(co,xs):
            if c:e+=c*x
        h.addConstr(e>=l);h.addConstr(e<=u)
    total=0
    def branch(low,high):
        nonlocal total;total+=1
        if total>5000:raise TimeoutError
        for j,(a,b) in enumerate(zip(low,high)):h.changeColBounds(j,a,b)
        h.run();status=h.getModelStatus()
        if status==hs.HighsModelStatus.kInfeasible:
            _,ok,ray=h.getDualRay();assert ok
            y=[F(float(ray[2*i]+ray[2*i+1])).limit_denominator(10**6) for i in range(len(rows))]
            d=lcm(*(c.denominator for c in y));v=[int(x*d) for x in y]
            node={'ray':v};verify_node(ub,rows,low,high,node);return node
        assert status==hs.HighsModelStatus.kOptimal
        sol=h.getSolution().col_value;frac=[i for i,v in enumerate(sol) if abs(v-round(v))>1e-6]
        assert frac,('unexpected integer solution',sol)
        i=min(frac,key=lambda j:(high[j]-low[j],abs(sol[j]%1-.5)));k=floor(sol[i]);assert low[i]<=k<high[i]
        left=list(high);left[i]=k;right=list(low);right[i]=k+1
        return {'split':[i,k],'left':branch(low,left),'right':branch(right,high)}
    out=branch([0]*len(ub),ub);return out,total


def main():
    cli=argparse.ArgumentParser();cli.add_argument('points',type=Path);cli.add_argument('trees',type=Path);cli.add_argument('--verify',action='store_true');a=cli.parse_args()
    points=json.loads(a.points.read_text());trees=json.loads(a.trees.read_text()) if a.verify else {};stats=Counter()
    for k,v in points.items():
        if v['type']!='pending':continue
        n=tuple(map(int,k.split(',')));m=sum(i*q for i,q in enumerate(n,19))//2;_,ub,rows,ok=model(n,m);assert ok
        if not a.verify:
            try:tree,z=proof(ub,rows);trees[k]=tree;stats['nodes']+=z
            except TimeoutError:stats['budget']+=1;continue
        if k in trees:verify_node(ub,rows,[0]*len(ub),ub,trees[k]);stats['certified']+=1
    if not a.verify:a.trees.write_text(json.dumps(trees,separators=(',',':'))+'\n')
    print(dict(stats))
if __name__=='__main__':main()

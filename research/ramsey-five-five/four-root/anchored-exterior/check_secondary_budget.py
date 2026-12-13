"""Independently replay all secondary four-clique degree-budget optima with integer arithmetic."""
from collections import defaultdict,Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import argparse,os
from check_regular_exterior import catalog,each,subgraph_size,D,TARGET,P


def signatures(folder):
    choices=defaultdict(dict)
    for c in range(6,14):
        for g in catalog(folder,'35',c):
            h=sum(map(int.bit_count,g))//2
            for u,v in combinations(range(c),2):
                if not g[u]>>v&1:continue
                first=set(each(g[u]))-{v};second=set(each(g[v]))-{u};assert first.isdisjoint(second)
                rest=set(range(c))-first-second-{u,v}
                def units(primary,secondary):
                    if len(primary)!=3:return 0
                    load=0
                    for w in secondary|rest:
                        red=len(primary.intersection(each(g[w])))+int(w in secondary)
                        load+=max(0,red-2)
                    return load
                a,b=units(first,second),units(second,first)
                score=(2*c-19)*(D//h);assert D%h==0
                for sz,cost in [((len(first)+1,len(second)+1),(a,b)),((len(second)+1,len(first)+1),(b,a))]:
                    best=choices[(c,)+sz];best[cost]=max(best.get(cost,-10**12),score)
    pareto={}
    for key,opts in choices.items():
        pareto[key]=[(a,b,s) for (a,b),s in opts.items() if not any((x,y)!=(a,b) and x<=a and y<=b and v>=s for (x,y),v in opts.items())]
    return pareto


def optimum(roles,d,t,c):
    cap=4*d-72
    blocks=[(i,j,roles[c[5-p],t[i],t[j]]) for p,(i,j) in enumerate(P)]
    tops=[max(z[2] for z in ops) for _,_,ops in blocks]
    current={(0,0,0,0)}
    for (i,j,options),best in zip(blocks,tops):
        nxt=set()
        for totals in current:
            for a,b,s in options:
                if s!=best or totals[i]+a>cap or totals[j]+b>cap:continue
                new=list(totals);new[i]+=a;new[j]+=b;nxt.add(tuple(new))
        current=nxt
        if not current:break
    if current:return sum(tops)
    states={(0,0,0,0):0}
    for i,j,options in blocks:
        nxt={}
        for state,prev in states.items():
            for x,y,s in options:
                if state[i]+x>cap or state[j]+y>cap:continue
                new=list(state);new[i]+=x;new[j]+=y;new=tuple(new)
                if prev+s>nxt.get(new,-10**14):nxt[new]=prev+s
        states=nxt
    return max(states.values(),default=None)


def replay(folder,regular,saved):
    rows=Path(regular).read_text().splitlines()[1:];results=Path(saved).read_text().splitlines()[1:];assert len(rows)==len(results)==13867
    roles=signatures(folder);hist=Counter();excluded=set()
    for i,(line,answer) in enumerate(zip(rows,results),1):
        d,*raw=map(int,line.split());t=tuple(raw[:4]);c=tuple(raw[4:]);n,v,score,den,flag=answer.split();assert (int(n),int(v),int(den))==(i,d,D)
        h=optimum(roles,d,t,c);assert h==(None if score=='NONE' else int(score)),(i,score,h)
        cut=h is None or h<TARGET;assert (flag=='EXCLUDED')==cut
        if cut:hist[d]+=1;excluded.add(i)
    print(f'{len(rows)} exact maxima checked; {hist[20]} degree-20 and {hist[22]} degree-22 exclusions',flush=True);return excluded

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('regular');parser.add_argument('saved');parser.add_argument('--catalog',default=os.environ.get('RAMSEY_CATALOG'));args=parser.parse_args()
    if not args.catalog:parser.error('provide --catalog or set RAMSEY_CATALOG')
    replay(args.catalog,args.regular,args.saved)

"""Exact common-link and monochromatic K4 checks on all published 42 controls."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,csv
from hot_pairs import decode,positions

EDGES=list(combinations(range(4),2))

def high_shape(index):
    deg=sorted(sum(bool(index>>k&1) and v in edge for k,edge in enumerate(EDGES)) for v in range(4))
    return ''.join(map(str,deg))

def one_color(g):
    n=len(g); c={}; portions={}
    for u,adj in enumerate(g):
        for v in positions(adj):
            if u<v:
                common=adj&g[v]
                c[u,v]=common.bit_count()
                h=sum((g[w]&common).bit_count() for w in positions(common))//2
                if h:
                    assert 26771144400%h==0
                    portions[u,v]=(2*c[u,v]-19)*(26771144400//h)
    triangles=sum(c.values())//3
    edges=len(c); qcount=0;summary=Counter()
    roles=Counter();scores=Counter();best=[0]*6
    for u in range(n):
        for v in positions(g[u]&~((1<<(u+1))-1)):
            common=g[u]&g[v]&~((1<<(v+1))-1)
            for s in positions(common):
                for t in positions(common&g[s]&~((1<<(s+1))-1)):
                    vertices=(u,v,s,t);qcount+=1
                    values=[c[vertices[i],vertices[j]] for i,j in EDGES]
                    mask=sum(1<<i for i,c0 in enumerate(values) if c0>=10)
                    high=mask.bit_count()
                    score=sum((c0>=10)+(c0>=11) for c0 in values)
                    scores[score]+=1
                    summary['high']+=high>=2
                    summary['weighted']+=score>=3
                    summary['allhigh']+=high==6
                    summary['fourhigh']+=high>=4
                    summary['threehigh']+=high>=3
                    maxstar=max(sum(v in e and bool(mask>>k&1) for k,e in enumerate(EDGES)) for v in range(4))
                    if sum(portions[vertices[i],vertices[j]] for i,j in EDGES)>0:
                        summary['positive']+=1
                        summary['positive_adjacent']+=maxstar>=2
                        summary['positive_opposite']+=maxstar<2
                        summary['positive_three']+=high>=3
                    summary['adjacent']+=maxstar>=2
                    summary['star']+=maxstar>=3
                    summary['triangle']+=any(all(mask>>EDGES.index(x)&1 for x in combinations(tr,2))
                                             for tr in combinations(range(4),3))
                    if score>=3:roles[(high_shape(mask),tuple(sorted((t for t in values if t>=10),reverse=True)))]+=1
                    for i,vv in enumerate(sorted(values,reverse=True)):best[i]=max(best[i],vv)
    return edges,triangles,qcount,Counter(c.values()),summary,roles,scores,best

def control(path):
    all_shapes=Counter();counts=[];role_freq=Counter()
    with open('heavy-controls.tsv','w') as file:
        tab=csv.writer(file,delimiter='\t',lineterminator='\n')
        cols=['high','weighted','allhigh','fourhigh','threehigh','adjacent','star','triangle',
              'positive','positive_adjacent','positive_opposite','positive_three']
        tab.writerow(['control','edges_red','triangles','K4s','max_own_codegree','high_edges','red_weighted','blue_weighted']+
                     cols+['max_weight_times_two','max_order_statistics'])
        for i,raw in enumerate(path.read_bytes().splitlines(),1):
            red=decode(raw);n=len(red)
            blue=tuple((1<<n)-1^row^(1<<v) for v,row in enumerate(red))
            e,t,q,c,s,r,scores,bst=one_color(red)
            _,t2,q2,c2,s2,r2,sc2,bst2=one_color(blue)
            tot=s+s2;hist=c+c2;patterns=r+r2
            vals=[tot[k] for k in cols]
            row=[i,e,t+t2,q+q2,max(hist),sum(v for k,v in hist.items() if k>=10),s['weighted'],s2['weighted'],
                 *vals,max(scores+sc2),','.join(map(str,map(max,zip(bst,bst2))))]
            tab.writerow(row);counts.append(row)
            all_shapes.update(patterns);role_freq.update(patterns.keys())
    with open('heavy-control-roles.tsv','w') as f:
        print('high_subgraph_valencies\thigh_codegrees\toccurrences\tcontrols',file=f)
        for key,num in sorted(all_shapes.items()):
            shape,values=key;print(shape,','.join(map(str,values)),num,role_freq[key],sep='\t',file=f)
    for j,label in enumerate(['control','edges_red','triangles','K4s','max_own_codegree','high_edges','red_weighted','blue_weighted']+
                             cols+['max_weight_times_two']):
        print(label,min(row[j] for row in counts),max(row[j] for row in counts))
    print('minmax_single_color',min(max(row[6:8]) for row in counts))
    print('order_statistic_minmax_across_controls',*[min(int(row[-1].split(',')[i]) for row in counts) for i in range(6)])
    print('complement-representatives',len(counts))
    print('distinct strong local roles',len(all_shapes))

def links():
    print('common_vertices number_of_types min_edges max_edges max_degree_counts')
    for k in range(3,14):
        rows=[decode(raw) for raw in Path(f'r35_{k}.g6').read_bytes().splitlines()]
        h=[sum(map(int.bit_count,g))//2 for g in rows]
        print(k,len(rows),min(h),max(h),sorted(Counter(max(map(int.bit_count,g)) for g in rows).items()))
def main():
    p=argparse.ArgumentParser();p.add_argument('controls',type=Path,nargs='?');args=p.parse_args()
    if args.controls:control(args.controls)
    else: links()
if __name__=='__main__':main()

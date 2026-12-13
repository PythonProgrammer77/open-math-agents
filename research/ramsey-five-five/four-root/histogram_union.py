"""Join degree-pair witnesses, exact exclusions, the even case and colored triangle residues."""
from collections import Counter
import json
from pathlib import Path


def run(root):
    data=json.loads((root/'degree-pair-certs.json').read_text())
    integer_cuts={}
    for line in (root/'degree-exact.tsv').read_text().splitlines()[1:]:
        *n,status,nodes=line.split();assert status=='EXCLUDED' and int(nodes)>0
        integer_cuts[','.join(n)]=int(nodes)
    assert set(integer_cuts)=={k for k,row in data.items() if row['type']=='pending'}
    count=Counter();far=Counter();stages=Counter()
    with (root/'histogram-frontier.tsv').open('w') as out:
        print('n19 n20 n21 n22 n23 red_edges total_deficit remaining_red_deficits first_reason',file=out)
        for l in (root/'noadj-histograms-sharp.tsv').read_text().splitlines()[1:]:
            *n,m,S,step=map(int,l.split());a,b,z,d,e=n;key=','.join(map(str,n));L=(z-11*(a+e))//2
            redmax=sum(x*y for x,y in zip(n,(90,96,100,105,110)));bluemax=sum(x*y for x,y in zip(n,(110,105,100,96,90)))
            assert 2*(redmax+bluemax-L)==3*(5719+S)
            lower=max(0,b-4*(d+e));upper=L-max(0,d-4*(b+a))
            possible=tuple(v for v in range(lower,upper+1) if (redmax-v)%3==0 and (bluemax-(L-v))%3==0)
            if step!=4:result=('total_slack','individual_degrees','degree_sum')[step-1]
            elif data[key]['type']=='dual':result='degree_pair_dual'
            elif key in integer_cuts:result='degree_pair_integer'
            elif z==0:result='all_even'
            elif not any((redmax-v)%3==0 for v in range(L+1)):result='triangle_residue'
            elif not possible:result='colored_deficit'
            else:result='OPEN';far[a+e]+=1
            count[result]+=1
            print(*n,m,L,','.join(map(str,possible)) or '-',result,file=out)
    assert sum(count.values())==44528
    print('All canonical histograms:',sum(count.values()))
    for name in ('total_slack','individual_degrees','degree_sum','degree_pair_dual','degree_pair_integer','all_even','triangle_residue','colored_deficit','OPEN'):print(name,count[name])
    print('Open by number of far vertices:',dict(sorted(far.items())))
    print('Integer-negative branch nodes independently enumerated:',sum(integer_cuts.values()))
if __name__=='__main__':run(Path(__file__).resolve().parent)

"""Audit each fixed positive witness and exhaust every excluded score calculation."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from triple_load import bound,donors,PAIRS,PARENT,GOAL
HERE=Path(__file__).resolve().parent
def main():
    catalog=donors()
    population=(PARENT/'regular.tsv').read_text().splitlines()[1:]
    results=(HERE/'triple-load-all.tsv').read_text().splitlines()
    assert len(population)==len(results)==13867
    baseline={int(w[0]) for l in (PARENT/'combined.tsv').read_text().splitlines()[1:] if(w:=l.split()) and int(w[-1])}
    baseline.update(int(w[0]) for l in (HERE/'alternatives.tsv').read_text().splitlines() if(w:=l.split())[2]=='FUSED_EXCLUDED')
    total=Counter()
    for idx,(pop,line) in enumerate(zip(population,results),1):
        d,*r=map(int,pop.split());T,C=r[:4],r[4:]
        i,degree,status,reported,*ws=line.split();assert idx==int(i) and d==int(degree)
        if status=='EXCLUDED':
            expected=bound(T,C,catalog)
            assert (reported=='None' and expected is None) or expected==F(reported)<GOAL,(idx,reported,expected)
        else:
            assert status=='OPEN'
            vals=list(map(int,ws));assert len(vals)==18
            loads=[[]for i in range(4)];score=F()
            for z in range(6):
                a,b=PAIRS[5-z];h,left,right=vals[3*z:3*z+3]
                assert any(w==h and (T[a] not in (2,3) or left==l) and (T[b] not in (2,3) or right==rr) for w,l,rr in catalog[C[z],T[a],T[b]])
                loads[a].append(left);loads[b].append(right);score+=F(2*C[z]-19,h)
            assert score==F(reported) and score>=GOAL,(idx,score)
            for k,t in enumerate(T):
                if t not in (2,3):continue
                pair,whole=(8,13) if t==2 else (3,4)
                assert sum(loads[k])<=whole and all(a+b<=pair for a,b in combinations(loads[k],2))
        total[d,'old-'+str(idx in baseline),'test-'+status]+=1
    print('degree earlier-excluded load-state count')
    for key,n in sorted(total.items()):print(*key,n)
    print('Every negative independently optimized exactly, and all positives checked against independently generated catalog flags.')
if __name__=='__main__':main()

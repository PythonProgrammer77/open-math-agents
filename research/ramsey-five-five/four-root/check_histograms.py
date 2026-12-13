"""Check every record with explicit sorted vertex degrees and complementary neighbors."""
from collections import Counter
from math import comb
from pathlib import Path
import argparse


def check(path,maximum21):
    maximum={19:90,20:96,21:maximum21,22:105,23:110};minimum={19:57,20:68,21:77,22:88,23:101}
    counts=Counter();seen=set()
    for line in path.read_text().splitlines()[1:]:
        *bins,m,S,stage=map(int,line.split());deg=tuple(v for v,n in enumerate(bins,19) for _ in range(n));
        assert len(deg)==43 and sum(deg)==2*m and m<=451 and S==sum((v-21)**2 for v in deg) and deg not in seen
        seen.add(deg)
        if maximum21==100:assert (sum((maximum[v]+maximum[42-v])*2 for v in deg)>=3*(5719+S))==(bins[2]>=11*(bins[0]+bins[4]))
        if sum((maximum[v]+maximum[42-v])*2 for v in deg)<3*(5719+S):result=1
        else:
            caps={};totalLo=totalHi=0
            for d in set(deg):
                other=list(deg);other.remove(d);blue=sorted(42-v for v in other);b=42-d
                candidates=[]
                for neighbor_sum in range(sum(other[:d]),1+sum(other[-d:])):
                    complement_sum=42*b - (sum(other)-neighbor_sum)
                    triangle=comb(b,2)-m+neighbor_sum
                    limits=[]
                    for local,degrees,adj_sum in ((d,other,neighbor_sum),(b,blue,complement_sum)):
                        four=sum(degrees[-4:]);remaining=sum(degrees[:local-4]);four=min(four,adj_sum-remaining)
                        # max with 0-3 high neighbors versus exactly four.
                        cap3=min((9*local+12)//2,95 if local==20 else 1000)
                        cap4=min((9*local+16)//2,(11*local+four-112)//2)
                        limits.append(min(maximum[local],max(cap3,cap4)))
                    if minimum[d]+minimum[b]<=triangle<=sum(limits):candidates.append(neighbor_sum)
                if not candidates:break
                totalLo+=min(candidates)*deg.count(d);totalHi+=max(candidates)*deg.count(d)
            else:
                result=4 if totalLo<=sum(d*d for d in deg)<=totalHi else 3
            if not candidates:result=2
        assert result==stage,(bins,m,S,stage,result)
        counts[result]+=1
    # All compositions of 43 into five parts occur once before parity/complement selection.
    expected=sum(1 for a in range(44) for b in range(44-a) for c in range(44-a-b) for d in range(44-a-b-c)
                 if (v:=19*a+20*b+21*c+22*d+23*(43-a-b-c-d))%2==0 and v<=902)
    assert len(seen)==expected==44528
    print('verified histograms',expected,'stages',sorted(counts.items()))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('ledger',type=Path);ap.add_argument('--maximum21',type=int,default=101)
    args=ap.parse_args();check(args.ledger,args.maximum21)

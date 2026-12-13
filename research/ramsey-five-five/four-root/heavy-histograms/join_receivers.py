"""Join certified typed-triangle exclusions to the exceptional-core results."""
from pathlib import Path
from collections import Counter
import argparse,json
P=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser();p.add_argument('far',type=Path);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    typed=json.loads((P/'typed-certificates.json').read_text());receivers=json.loads((a.far/'b2-models.json').read_text())
    tally=Counter();left=Counter();data=[]
    with (P/'intersection.tsv').open() as f:
        next(f)
        for s in f:
            z=s.split();n=tuple(map(int,z[:5]));key=','.join(map(str,n));far=n[0]+n[4]
            if z[-1]!='OPEN':status='EARLIER'
            elif far>=3:status='FAR_COUNT'
            elif key in typed:status='MARKED_TRIANGLES'
            elif key in receivers and receivers[key]['status']=='UNSAT':status='RECEIVER_CORE'
            else:status='OPEN';left[far]+=1
            tally[status]+=1;data.append(' '.join(map(str,(*n,status))))
    a.output.write_text('n19 n20 n21 n22 n23 status\n'+'\n'.join(data)+'\n')
    print('Joined status counts',dict(sorted(tally.items())))
    print('Remaining by degree-19/23 count',dict(sorted(left.items())))
if __name__=='__main__':main()

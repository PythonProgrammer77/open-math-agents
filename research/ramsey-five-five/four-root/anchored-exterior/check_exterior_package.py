"""Verify the entire census index, all graph6 input hashes and all published row duals."""
from hashlib import sha256
from pathlib import Path
from collections import Counter
import argparse,json,os
from check_regular_exterior import check
from check_secondary_budget import replay
from check_secondary_core import replay as replay_joint


def digest(path):return sha256(path.read_bytes()).hexdigest()

if __name__=='__main__':
    cli=argparse.ArgumentParser();cli.add_argument('regular',type=Path,help='the full 13,867-population regular.tsv');cli.add_argument('--catalog',type=Path,default=os.environ.get('RAMSEY_CATALOG'));args=cli.parse_args()
    if not args.catalog:cli.error('provide --catalog or set RAMSEY_CATALOG')
    base=Path(__file__).resolve().parent;manifest=json.loads((base/'manifest.json').read_text());assert digest(args.regular)==manifest['regular_sha256']
    for name,expected in manifest['catalog_sha256'].items():assert digest(args.catalog/name)==expected,name
    for name,expected in manifest['files_sha256'].items():assert digest(base/name)==expected,name
    regular=args.regular.read_text().splitlines();status=(base/'population-status.tsv').read_text().splitlines()
    assert len(regular)==len(status)==13868 and sum(int(s.split()[0])==20 for s in regular[1:])==2095
    secondary=replay(str(args.catalog),args.regular,base/'secondary-budget.tsv');assert sorted(secondary)==manifest['secondary_ids']
    joint={}
    for d in (20,22):
        for line in (base/f'joint-core-{d}.tsv').read_text().splitlines():
            i,degree,verdict,*rest=line.split();i=int(i)
            assert i not in joint and int(degree)==d==int(regular[i].split()[0])
            assert verdict in ('EXCLUDED','UNKNOWN','OPEN')
            joint[i]=verdict
    assert len(joint)==13867
    marked=[];previous={}
    for i,(source,ledger) in enumerate(zip(regular[1:],status[1:]),1):
        cells,prior,inner,here,degree,joint_label=ledger.split('\t')[:-5],*ledger.split('\t')[-5:]
        assert joint_label==joint[i].lower()
        previous[i]=(int(prior),inner)
        assert degree==('excluded' if i in secondary else 'open')
        assert list(map(int,cells))==[i]+list(map(int,source.split()))
        if here=='excluded':assert int(prior)>=0 and inner=='FEASIBLE';marked.append(i)
        else:assert here=='no-exterior-certificate'
    assert marked==manifest['dual_ids'];hist=Counter()
    for i in marked:
        path=base/'certificates'/f'{i}.json';record=json.loads(path.read_text());actual=list(map(int,regular[i].split()))
        assert (actual[0],actual[1:5],actual[5:])==(record['d'],record['t'],record['c']) and i==record['id']
        assert record['orbits'] and all(z['status']=='CUT' for z in record['orbits']);hist[actual[0]]+=1
        check(str(args.catalog),path)
    joint_fresh=[i for i in sorted(joint) if joint[i]=='EXCLUDED' and i not in secondary and previous[i][0]>=0 and previous[i][1]!='EXCLUDED']
    assert joint_fresh==manifest['joint_additional_ids']
    replay_joint(str(args.catalog),args.regular,joint_fresh)
    allcuts=set(marked)|secondary|set(joint_fresh)
    ready=[i for i in allcuts if previous[i][0]>=0 and previous[i][1]=='FEASIBLE'];unknown=[i for i in allcuts if previous[i][0]>=0 and previous[i][1]=='BUDGET'];old=len(allcuts)-len(ready)-len(unknown)
    print(f"Combined methods exclude {len(allcuts)} unique populations: {len(ready)} previously surviving with a concrete triple-cell witness, {len(unknown)} previously unresolved by the inner search, {old} already above its exclusion threshold.")
    print(f"13867 population rows checked (2095 of degree 20 and 11772 of degree 22); {sum(hist.values())} populations with complete dual-orbit certificates: {dict(sorted(hist.items()))}")

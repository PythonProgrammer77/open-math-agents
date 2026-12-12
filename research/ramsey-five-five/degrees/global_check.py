"""Verify a global integer-relaxation witness using only Python's standard library."""
from itertools import combinations
from pathlib import Path
import argparse
import json

LOW=(50,57,68,77,88,101,116)
HIGH=(85,92,100,107,114,122,132)


def check(record):
    vs=range(43);d=record["degrees"]
    assert len(d)==43 and all(18<=x<=24 for x in d)
    a=[[0]*43 for _ in vs]
    for i,j in record["edges"]:
        assert 0<=i<j<43 and not a[i][j]
        a[i][j]=a[j][i]=1
    assert list(map(sum,a))==d
    m=sum(d)//2
    assigned_t=record["triangle_incidence"];assigned_q=record["four_incidence"]
    donors={tuple(map(int,row.split()[:3])) for row in
            (Path(__file__).parent/"catalog-groups.tsv").read_text().splitlines()}
    marked={(c,i):tuple(t) for c,i,*t in record["selected"]}
    for i in vs:
        b=42-d[i]
        assert assigned_t[0][i]+assigned_t[1][i]==b*(b-1)//2-m+sum(d[j]*a[i][j] for j in vs)
    ts=[]
    for c in (0,1):
        ds=d if c==0 else [42-x for x in d]
        W=[i for i in vs if ds[i]==24]
        L=[i for i in vs if ds[i]==23 and assigned_t[c][i]<=103]
        assert len(W)<=4
        if W:assert len(L)<=[0,18,13,4,0][len(W)]
        for i,j in combinations(W,2):assert a[i][j]==c
        for i in L:
            for j in W:assert a[i][j]==c
        for i in vs:
            t,q=assigned_t[c][i],assigned_q[c][i]
            assert LOW[ds[i]-18]<=t<=HIGH[ds[i]-18]
            assert 0<=q<=176 and 3*q<=4*t
            if i in W:
                e,num,delta=marked[c,i]
                assert (e,num,delta) in donors and (e,num)==(t,q)
                assert sum(24-ds[j] for j in vs if j!=i and a[i][j]!=c)>=delta
        assert sum(assigned_t[c])%3==0 and sum(assigned_q[c])%4==0
        ts.append(sum(assigned_t[c])//3)
        assert sum(assigned_q[c])//4<=ts[-1]
    assert len(marked)==d.count(24)+d.count(18)
    assert 2*sum(ts)==24682-sum(x*(42-x) for x in d)
    for c,group in record["old_cuts"]:
        assert any(a[i][j]==c for i,j in combinations(group,2))
    # The following are independent tests of what this relaxation leaves out.
    actual_t=[[0]*43 for _ in (0,1)]
    actual_q=[[0]*43 for _ in (0,1)]
    bad=[[],[]]
    for c in (0,1):
        def visit(prefix,eligible):
            n=len(prefix)
            if n==3 or n==4:
                table=actual_t if n==3 else actual_q
                for i in prefix: table[c][i]+=1
            if n==5:
                bad[c].append(tuple(prefix));return
            for at,v in enumerate(eligible):
                visit(prefix+[v],[u for u in eligible[at+1:] if a[v][u]!=c])
        visit([],list(vs))
    mismatch=[sum(x!=y for x,y in zip(assigned_t[c],actual_t[c])) for c in (0,1)]
    qmis=[sum(x!=y for x,y in zip(assigned_q[c],actual_q[c])) for c in (0,1)]
    roots=record.get("roots",[])
    for i in roots:
        for c in (0,1):assert assigned_t[c][i]==actual_t[c][i]
    for group in combinations(roots,3):
        for mask in range(8):
            sides=[[i for k,i in enumerate(group) if ((mask>>k)&1)==s] for s in (1,0)]
            if not all(a[i][j]!=(c) for c,S in enumerate(sides) for i,j in combinations(S,2)):continue
            cell=[v for v in vs if v not in group and
                  all(a[v][i]!=c for c,S in enumerate(sides) for i in S)]
            assert len(cell)<=(4 if mask in (0,7) else 8)
    print(f"{record['histogram']} satisfies the integer system. Edges {m}. "
          f"Triangle mismatches {mismatch}, four-clique mismatches {qmis}, actual forbidden fives {[len(x) for x in bad]}.")
    return bad

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("witness",type=Path)
    p.add_argument("--add-cuts",type=Path);args=p.parse_args()
    record=json.loads(args.witness.read_text());bad=check(record)
    if args.add_cuts:
        cuts=list(record["old_cuts"])
        for c,rows in enumerate(bad):
            if rows:
                step=max(1,len(rows)//24)
                cuts.extend([c,list(r)] for r in rows[::step][:24])
        args.add_cuts.write_text(json.dumps(cuts)+"\n")

"""Check the required attachment ranges of all single-cell graph types against one integer point."""
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
profiles=[tuple(map(int,l.split())) for l in (here/"cell-profiles.tsv").read_text().splitlines()[1:]]
def check(name):
    record=json.loads((here/name).read_text());x=record["populations"];y=record["witness"]
    def edge(p,q):return y.get(f"e_{min(p,q)}_{max(p,q)}",0)
    for p,num in enumerate(x):
        if not 0<num<=9:continue
        usable=[h for h in profiles if h[0]==num and h[1]+p.bit_count()<=4 and h[3]==edge(p,p)]
        initial=len(usable);conflicts=[]
        for q,m in enumerate(x):
            if not m or q==p:continue
            idx=4+4*(p&q).bit_count()+2*int((p|q)!=15)
            allowed=[h for h in usable if m*h[idx]<=edge(p,q)<=m*h[idx+1]]
            if usable and not allowed: conflicts.append((q,m,edge(p,q),min(m*h[idx] for h in usable),max(m*h[idx+1] for h in usable)))
            usable=allowed
        print(name,p,num,edge(p,p),initial,len(usable),conflicts)
        if record.get("cell_rows"):assert usable
for name in sys.argv[1:]:check(name)

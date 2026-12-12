"""Audit exact signed common-neighborhood capacities on a fixed candidate."""
from itertools import combinations
from pathlib import Path
import json
import sys

ramsey={(2,2):2,(2,3):3,(2,4):4,(2,5):5,(3,3):6,(3,4):9,(3,5):14,
        (4,4):18,(4,5):25}


def inspect(graph6, output=None):
    n=ord(graph6[0])-63;full=(1<<n)-1
    assert n==43
    red=[0]*n
    for j in range(n):
        for i in range(j):
            k=j*(j-1)//2+i
            if ((ord(graph6[1+k//6])-63)>>(5-k%6))&1:
                red[i]|=1<<j;red[j]|=1<<i
    blue=[full^x^(1<<i) for i,x in enumerate(red)]
    groups=[];incidence=[]
    for adj in (red,blue):
        rows=[[(0,full)]]
        incid=[]
        for k in range(1,6):
            current=[]
            for mask,common in rows[-1]:
                eligible=common&(-1<<mask.bit_length())
                while eligible:
                    bit=eligible&-eligible;eligible-=bit
                    current.append((mask|bit,common&adj[bit.bit_length()-1]))
            rows.append(current)
            count=[0]*n
            for mask,_ in current:
                m=mask
                while m:
                    v=m&-m;m-=v;count[v.bit_length()-1]+=1
            incid.append(count)
        groups.append(rows);incidence.append(incid)
    print("forbidden fives",len(groups[0][5]),len(groups[1][5]))
    failed=[]
    for a in range(4):
        for b in range(4):
            if a+b<2:continue
            key=tuple(sorted((5-a,5-b)))
            cap=ramsey[key]-1
            largest=violations=0
            for r,nr in groups[0][a]:
                for s,bs in groups[1][b]:
                    if r&s:continue
                    cell=(nr&bs)&~(r|s)
                    actual=cell.bit_count()
                    largest=max(largest,actual)
                    if actual>cap:
                        violations+=1
                        if len(failed)<200:failed.append([r,s,cell,cap])
            print(a,b,"capacity",cap,"maximum",largest,"violations",violations)
    if output:
        degrees=incidence[0][1]
        record={"model":"actual incidences in a supplied Russell near-coloring",
                "prior":"rStation 31/33 endpoint compatibility assumed","histogram":
                ",".join(f"{d}:{degrees.count(d)}" for d in sorted(set(degrees))),
                "degrees":degrees,"edges":[[i,j] for i,j in combinations(range(n),2) if red[i]>>j&1],
                "triangle_incidence":[row[2] for row in incidence],"four_incidence":[row[3] for row in incidence],
                "selected":[],"roots":[],"old_cuts":[]}
        Path(output+".json").write_text(json.dumps(record)+"\n")
        Path(output+"-cells.json").write_text(json.dumps(failed)+"\n")


if __name__=="__main__":
    args=sys.argv[1:]
    inspect(Path(args[0]).read_text().splitlines()[int(args[1])-1],args[2] if len(args)>2 else None)

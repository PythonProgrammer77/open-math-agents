"""Enumerate every legal exterior adjacency row of marked closed neighborhoods."""
from itertools import combinations
from pathlib import Path
import sys


def read_graph(record):
    n=ord(record[0])-63
    assert len(record)==1+(n*(n-1)//2+5)//6
    rows=[0]*n
    for j in range(n):
        for i in range(j):
            p=j*(j-1)//2+i
            if ((ord(record[1+p//6])-63)>>(5-p%6))&1:
                rows[i]|=1<<j
                rows[j]|=1<<i
    return rows


def row_constraints(rows):
    forb_red=[];forb_blue=[]
    for vs in combinations(range(len(rows)),4):
        ones=sum((rows[u]>>v)&1 for u,v in combinations(vs,2))
        mask=sum(1<<v for v in vs)
        if ones==6:forb_red.append(mask)
        if ones==0:forb_blue.append(mask)
    return forb_red,forb_blue


def enumerate_rows(rows,roots):
    red_blocks,blue_blocks=row_constraints(rows)
    full=(1<<len(rows))-1
    stack=[(0,sum(1<<i for i in roots))]
    answers=[];nodes=0
    while stack:
        red,blue=stack.pop();nodes+=1
        while True:
            force_red=force_blue=0;candidate=0;bestsize=100
            for blocks,fixed,opposite,wants_red in [(red_blocks,red,blue,False),(blue_blocks,blue,red,True)]:
                for block in blocks:
                    if block&opposite:continue
                    residue=block&~fixed
                    if not residue:break
                    if not residue&(residue-1):
                        if wants_red:force_red|=residue
                        else:force_blue|=residue
                    elif residue.bit_count()<bestsize:
                        candidate=residue&-residue;bestsize=residue.bit_count()
                else:continue
                break
            else:
                if force_red&force_blue:break
                if force_red|force_blue:
                    red|=force_red;blue|=force_blue;continue
                unassigned=full^(red|blue)
                if not unassigned: answers.append(red);break
                bit=candidate or (unassigned&-unassigned)
                stack.extend([(red|bit,blue),(red,blue|bit)])
                break
            break
    assert len(answers)==len(set(answers))
    return sorted(answers),nodes


if __name__=="__main__":
    src,out=sys.argv[1:3]
    roots=list(map(int,sys.argv[3:]))
    g=read_graph(Path(src).read_text().strip())
    assert len(roots)==2 and sorted(g[i].bit_count() for i in roots)==[23,24]
    rows,nodes=enumerate_rows(g,roots)
    Path(out).write_text("".join(str(x)+"\n" for x in rows))
    print("legal exterior rows",len(rows),"branch nodes",nodes)

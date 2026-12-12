"""Prove all permitted attachment rows are listed by SAT, then try every compatible multiset."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from subprocess import run
from os import environ
from shutil import which
import sys

solver=environ.get('CADICAL') or which('cadical') or str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical')
graphfile,certfile=sys.argv[1:3]
goal=int(sys.argv[3])
matrix=[s for s in Path(graphfile).read_text().splitlines() if s and s[0]!='#']
n=len(matrix)
full=(1<<n)-1
A=[sum((s=='1')<<j for j,s in enumerate(row)) for row in matrix]
B=[full^a^(1<<i) for i,a in enumerate(A)]
def bits(mask):
    while mask:
        l=mask&-mask;yield l.bit_length()-1;mask-=l
def has_clique(adj,mask,size):
    if size==0:return True
    if size==1:return bool(mask)
    while mask.bit_count() >= size:
        l=mask&-mask;mask-=l
        if has_clique(adj,mask&adj[l.bit_length()-1],size-1):return True
    return False
clauses=[]
for s in combinations(range(n),4):
    edgecolors={matrix[i][j] for i,j in combinations(s,2)}
    if len(edgecolors)==1:
        sign='-' if edgecolors=={'1'} else ''
        clauses.append((sum(1<<i for i in s), ' '.join(sign+str(i+1) for i in s)+' 0\n'))
for line in Path(certfile).read_text().splitlines():
    h,*entries=line.split();removed=int(h,16); kept=full^removed; vertices=list(bits(kept))
    rows=[sum(1<<v for j,v in enumerate(vertices) if int(x,16)>>j&1) for x in entries]
    assert len(set(rows))==len(rows)
    for s in rows:assert not has_clique(A,s,4) and not has_clique(B,kept^s,4)
    form=[c for m,c in clauses if not m&removed]
    for s in rows:
        form.append(' '.join(('-' if (1<<v)&s else '')+str(v+1) for v in vertices)+' 0\n')
    cnf=(f'p cnf {n} {len(form)}\n'+''.join(form)).encode()
    proc=run([solver,'--quiet','--check','--checkproof=3'],input=cnf,capture_output=True)
    assert proc.returncode==20, (h,proc.returncode)
    pair={}
    for i,s in enumerate(rows):
        for j,t in enumerate(rows):
            if i>j:continue
            colors=[]
            if not has_clique(A,s&t,3):colors.append(True)
            if not has_clique(B,kept&~(s|t),3):colors.append(False)
            if colors:pair[i,j]=tuple(colors)
    goal_external=goal-len(vertices); levels=[0]*(goal_external+1)
    def visit(curR,curB,chosen,options):
        depth=len(chosen); levels[depth]+=1
        if depth==goal_external:return True
        if len(options)<goal_external-depth and all((i,i) not in pair for i in options):return False
        for ix,i in enumerate(options):
            attachments=[rows[i]]
            for j,old in enumerate(chosen):
                attachments=[v+(int(red)<<(n+j)) for v in attachments for red in pair[old,i]]
            present=kept|(((1<<depth)-1)<<n)
            survivors=[j for j in options[ix:] if (i,j) in pair]
            for s in attachments:
                t=present^s
                if has_clique(curR,s,4) or has_clique(curB,t,4):continue
                nx=1<<(n+depth)
                ra=curR.copy(); ba=curB.copy()
                for v in bits(s):ra[v]|=nx
                for v in bits(t):ba[v]|=nx
                ra.append(s);ba.append(t)
                if visit(ra,ba,chosen+[i],survivors):return True
        return False
    assert not visit(A,B,[],list(range(len(rows)))),h
    print(h,len(rows),len(pair),','.join(map(str,levels)),'UNSAT',flush=True)

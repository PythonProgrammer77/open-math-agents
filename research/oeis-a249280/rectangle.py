"""DIMACS for exact carry-compatible (outer digits) space-time strips."""
import sys, subprocess, tempfile, os
from pathlib import Path
p,r,mode=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
d=Path(__file__).resolve().parent
name=f'strip-{p}-{r}-{mode}';body=tempfile.TemporaryFile(mode='w+b')
count=0;vs=0
def new(k=1):
 global vs
 a=list(range(vs+1,vs+k+1));vs+=k;return a
def cl(*items):
 global count
 body.write((' '.join(map(str,items))+' 0\n').encode());count+=1
def dom(n):
 a=new(n);cl(*a)
 # Pairwise at-most-one keeps all represented digit signals consistent.
 for i,x in enumerate(a):
  for y in a[i+1:]:cl(-x,-y)
 return a
S=[ [dom(19) for j in range(r)] for t in range(p+(mode=='path'))]
M=[dom(10) for t in range(p)]
for t in range(p):
 L=new(r+1);H=new(r+1);G=H[0];cl(-L[0]);cl(-S[t][0][0]);cl(-G,-M[t][1])
 Z=[new(10) for j in range(r)];Y=[new(10) for j in range(r)]
 T=S[(t+1)%p] if mode=='cycle' else S[t+1]
 for j in range(r):
  for s,z in enumerate(S[t][j]):
   for q in range(2):
    for ins,outs,X in ((L[j],L[j+1],Z[j]),(H[j+1],H[j],Y[j])):
     cond=-ins if q else ins;v=q+s
     cl(-z,cond,outs if v>=10 else -outs);cl(-z,cond,X[v%10])
  for a in range(10):
   cl(-Z[j][a],-M[t][a]);cl(-Y[j][a],-M[t][a],G if j==r-1 else -Y[j][a])
   if j==0:cl(-Z[j][a],-G,T[j][a+1])
   for b in range(10):
    cl(-Z[j][a],-Y[j][b],G,T[j][a+b])
    if j:cl(-Z[j][a],-Y[j-1][b],-G,T[j][a+b])
# A clause above for j<r-1 simplifies to -Y[j][a] or -M[t][a].
with tempfile.NamedTemporaryFile(suffix='.cnf') as f:
 f.write(f'p cnf {vs} {count}\n'.encode());body.seek(0)
 import shutil
 shutil.copyfileobj(body,f);f.flush()
 solver=next(iter(sorted(Path('/home/arbi/.elan/toolchains').glob('*/bin/cadical'))))
 print(name,'variables',vs,'clauses',count,flush=True)
 process=subprocess.run([str(solver),'-t',sys.argv[4] if len(sys.argv)>4 else '45',f.name],capture_output=True,text=True)
 print('status',process.returncode,*(z for z in process.stdout.splitlines() if z.startswith('s ') or 'process-time:' in z),flush=True)
 if process.returncode==10:
  v={int(a) for z in process.stdout.splitlines() if z.startswith('v ') for a in z.split()[1:] if int(a)>0}
  for t in range(p):
   print('missing',next(i for i,x in enumerate(M[t]) if x in v),'sums',*(next(i for i,x in enumerate(a) if x in v) for a in S[t]))

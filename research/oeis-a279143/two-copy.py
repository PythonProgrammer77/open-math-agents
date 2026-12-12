import sys,z3 as z
from pathlib import Path
exec((Path(__file__).resolve().parent/'axis-sat.py').read_text().split('R=int(')[0])
def trial(par,guard_width):
 S=z.Solver();S.set(timeout=4500)
 H=6
 rhs={}
 for a in [0,1]:
  b={(t,x,y):z.Bool(f'c{a}_{t}_{x}_{y}') for t in range(-H,6) for x in range(-H,11) for y in range(-H,H+1)}
  def V(t,x,y):return b[t,abs(x) if a==0 else x,y]
  for t in range(-H,6):
   for x in range(0 if a==0 else 1-H,10):
    for y in range(1-H,H):
     mid=V(t,x,y)
     ea,we,no,so=[V(t,i,j) for i,j in [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]]
     if (x+y+par)%2:
      S.add(z.Implies(mid,z.And(ea,we,no,so)))
      value=z.Not(z.Or(ea,we,no,so))
     else:value=z.Xor(z.Xor(z.Not(mid),we),z.Xor(ea,z.Xor(no,so)))
     if t<5:S.add(V(t+1,x,y)==value)
  rhs[a]=b
 l,r=rhs.values()
 for t in range(-H,6):
  for x in range(guard_width,11):
   if x<t:continue
   for y in range(-H,H+1):S.add(l[t,x,y]==r[t,x,y])
 S.add(l[5,4,0]!=r[5,4,0])
 counts={};bad=[]
 for y in range(72+par,96,2):
  for u in range(y+32,y+38):
   h=[l[t,0,j] if c(u-1+t,0,y+j) else z.Not(l[t,0,j]) for t in range(-H,6) for j in range(-H,H+1)]
   res=str(S.check(*h));counts[res]=counts.get(res,0)+1
   if res!='unsat':bad.append((u%6,y%24))
 print('parity',par,'threshold',guard_width,'counts',counts,'examples',bad[:15],flush=True)
for par in [0,1]:trial(par,int(sys.argv[1]))

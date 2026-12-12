"""Learn affine relations from Rule 137 patches, then test which relations are preserved with arbitrary exterior bits."""
from pathlib import Path
from functools import reduce
from itertools import product
import sys,mmap,time
d=Path(__file__).resolve().parent;sys.path.insert(0,str(d.parent/'dec11-live/z3-site'));import z3
N=1024;RX=int(sys.argv[1]);HY=int(sys.argv[2]);q=2*RX+1;bits=q*(HY+1);mask=(1<<q)-1;bound=(1<<bits)-1
f=(d/f'diagram-{N}.bits').open('rb');raw=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
def patch(t,x):
 shift=(x-RX)%8;start=(t*N)*(N//8)+(x-RX)//8
 return sum(((int.from_bytes(raw[start+y*(N//8):start+y*(N//8)+(q+14)//8],'little')>>shift)&mask)<<(y*q) for y in range(HY+1))
def add(v,b):
 while v and (j:=v.bit_length())-1 in b:v^=b[j-1]
 if v:b[v.bit_length()-1]=v
def orth(aa):
 equations=[]
 for j in range(bits):
  if j in aa:continue
  v=1<<j
  for h in sorted(aa):
   if (aa[h]&v).bit_count()%2:v|=1<<h
  equations.append(v)
 return equations
forms=[];bases=[];ex=[]
for phase in range(6):
 ae={};base=patch(49+42+phase,49)
 for x in range(25,510,8):
  for t in range(x+42+phase,min(N,x+600),6):add(patch(t,x)^base,ae)
 equations=orth(ae)
 forms.append(equations);bases.append(base);ex.append(ae)
 singles=[i for i in range(bits) if all((v>>i)&1==0 for v in ae.values())]
 print('phase',phase,'sample affine dimension',len(ae),'relations',len(equations),'fixed bits',len(singles),'other independent relations',len(equations)-len(singles),flush=True)
def xor(xs):
 if not xs:return z3.BoolVal(False)
 while len(xs)>1:xs=[z3.Xor(xs[i],xs[i+1]) if i+1<len(xs) else xs[i] for i in range(0,len(xs),2)]
 return xs[0]
def at(x,y):return abs(y)*q+x+RX
def implied(e,v):return bool((e&v).bit_count()%2)
def summask(z,xs):return xor([x for i,x in enumerate(xs) if z>>i&1])
for phase in (0,1,2,3,4,5):
 # Necessary previous sample-hull relations may be used for a single-step
 # induction only after their own preservation has been verified.
 xs=[z3.Bool(f'b{i}') for i in range(bits)];s=z3.Solver();s.set('timeout',5000)
 for eq in forms[phase]:s.add(summask(eq,xs)==implied(eq,bases[phase]))
 # Starting d even means x odd, so t is odd. Target raw dark at odd target time requires previous even t, therefore use d odd for prev.
 for want in (5,6,7):
  x=0;y=want
  if y>HY-1:continue
  a,b,c,e,g=[xs[at(i,j)] for i,j in [(x,y),(x-1,y),(x+1,y),(x,y+1),(x,y-1)]]
  val=z3.Or(z3.And(a,xor([b,c,e,g])),z3.Not(z3.Or(a,b,c,e,g)))
  model=bool((bases[(phase+1)%6]>>at(x,y))&1)
  s.push();s.add(val!=model);res=s.check();s.pop();print('prediction from complete empirical parity hull phase',phase,'y',y,'disagreement',res,flush=True)

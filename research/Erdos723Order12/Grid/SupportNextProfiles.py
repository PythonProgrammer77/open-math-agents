from ProfileTotals import *
from itertools import product
from ExteriorMoments import position_data
from flint import fmpq_mat
d=Path(sys.argv[1]);allout=[]
for idx,source in enumerate((d/'signed31.jsonl').read_text().splitlines()):
 o=json.loads(source);M=linear(o);A=fmpq_mat(M);B,rank=A.rref();n=len(M[0])-1
 rows=[[Q(str(B[i,j])) for j in range(n+1)] for i in range(rank)]
 if any(not any(v[:n]) and v[n] for v in rows):print(idx,'contradictory linear equations',flush=True);continue
 piv=[next(k for k,v in enumerate(row) if v) for row in rows]
 free=[j for j in range(n) if j not in piv];maxval=[min(row[-1]//row[j] for row in M if row[j]) for j in range(n)]
 num=0;hist=Counter()
 for v in product(*(range(maxval[j]+1) for j in free)):
  y=[0]*n
  for j,x in zip(free,v):y[j]=x
  for j,a in zip(piv,rows):
   t=a[-1]-sum(x*a[z] for z,x in zip(free,v))
   if t.denominator!=1 or not 0<=t<=maxval[j]:break
   y[j]=int(t)
  else:
   hist['integer']+=1
   oo=dict(o);oo['patterns']=[k for k,m in zip(o['patterns'],y) if m]
   yy=[m for m in y if m]
   points=position_data(oo,yy)
   if not points:continue
   hist['pencil']+=1
   sizes=Counter()
   for k,m in zip(oo['patterns'],yy):sizes[len(k)]+=m
   hours=1
   for _,choices in points.values():hours*=len(choices)
   print(idx,'blocks',dict(sizes),'fiber-point options',hours,flush=True)
   allout.append(dict(index=idx,**oo,y=yy))
 print(idx,dict(hist),flush=True)
(d/'point31.json').write_text(json.dumps(allout,separators=(',',':'))+'\n')

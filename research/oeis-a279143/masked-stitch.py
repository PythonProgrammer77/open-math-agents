from pathlib import Path
import sys,json,collections
d=Path(__file__).resolve().parent
exec((d/'two-copy.py').read_text().split('def trial')[0])
masks={tuple(key):v for key,v in json.loads((d/'wall-types.json').read_text())}
def match(l,r,mask):
 if mask==9:return l==r
 if mask==6:return l!=r
 return z.Or(*[z.And(l if i&2 else z.Not(l),r if i&1 else z.Not(r)) for i in range(4) if mask&(1<<i)])
H=4;Y=4
def get(par):
 S=z.Solver();S.set(timeout=1000);parts=[]
 for a in [0,1]:
  b={(h,x,j):z.Bool(f's{a}_{h}_{x}_{j}') for h in range(-H,6) for x in range(-5,9) for j in range(-Y,Y+1)}
  def v(h,x,j):return b[h,abs(x) if a==0 else x,j]
  for h in range(-H,6):
   for x in range(0 if a==0 else -4,8):
    for j in range(1-Y,Y):
     q=v(h,x,j);e,w,n,s=[v(h,X,J) for X,J in [(x+1,j),(x-1,j),(x,j+1),(x,j-1)]]
     if (x+j+par)%2:
      S.add(z.Implies(q,z.And(e,w,n,s)));vv=z.Not(z.Or(e,w,n,s))
     else:vv=z.Xor(z.Xor(z.Not(q),w),z.Xor(e,z.Xor(n,s)))
     if h<5:S.add(v(h+1,x,j)==vv)
  parts.append(b)
 return S,*parts
for par in [0,1]:
 S,l,r=get(par);sums=collections.Counter();fail=[]
 for y in range(72+par,96,2):
  for u in range(y+36,y+42):
   S.push()
   for h in range(-H,6):
    t=u-1+h
    for j in range(-Y,Y+1):
     for x in range(3):
      a=l[h,x,j];S.add(a if c(t,x,y+j) else z.Not(a))
     for x in range(-4,9):
      if h>x:continue
      a=l[h,abs(x),j];b=r[h,x,j]
      S.add(a==b if x>=4 else match(a,b,masks[x,t%6,(y+j)%24]))
   wanted=match(l[5,4,0],r[5,4,0],9)
   res=str(S.check(z.Not(wanted)));sums[res]+=1
   if res!='unsat':fail.append((u%6,y%24))
   S.pop()
 print('parity',par,'x4 phase constraints',dict(sums),'fail examples',fail[:12],flush=True)

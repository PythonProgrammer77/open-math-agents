from pathlib import Path
import json,math,re
d=Path(__file__).resolve().parent
A=[5,7,11,13,17,19,31,37,41,61,73,109,151,241,331]
B=[3,23,29,43,67,71,89,97,113,127,257,281,337,353,397,433,449,577,641,673,683,1153,1429,2113,2689,5153,5419,6337,7393,20857,38737,65537,86171,122921,312709,599479,6700417,7416361,15790321]
K=int('132430318140059718398963877387394625974301919973914'+'2231792024697220514811752089042898559422886932054246281'+'43798648568555082755511814932143700294388691289')
def order(base,p):
 t=p-1;g=p-1;q=2
 while q*q<=g:
  if g%q==0:
   while g%q==0:g//=q
   while t%q==0 and pow(base,t//q,p)==1:t//=q
  q+=1
 if g>1:
  while t%g==0 and pow(base,t//g,p)==1:t//=g
 return t
def classes(P):
 res=[]
 for p in P:
  r=-pow(K,-1,p)%p;t=order(2,p);e=next(i for i in range(t) if pow(2,i,p)==r);res.append([p,t,e,r])
 T=math.lcm(*(t for p,t,e,r in res))
 assert all(any(a%t==e for p,t,e,r in res) for a in range(T))
 return T,res
ta,ca=classes(A);tb,cb=classes(B);L=math.lcm(*(order(3,p) for p in A))
W=math.prod(A); V=math.prod(B)
def crt(vals):
 k=0;m=1
 for p,r in vals:k+=m*((r-k)*pow(m,-1,p)%p);m*=p
 return k
print('periods',ta,tb,'3-period',L,'max',max(B),'3-residue',-pow(K,-1,3)%3)
print('A',ca)
print('B',cb)
# For each b find whether the union of the rows in the smaller covering alone
# eliminates all exponents a. Set the mixed cover to match b=1.
C=crt([(p,r*3%p) for p,t,e,r in ca]);R=crt([(p,r) for p,t,e,r in ca]);S=crt([(p,r) for p,t,e,r in cb])
print('mixed CRT',W,C,'plain CRT',V,S)
(d/'transfer.json').write_text(json.dumps(dict(ta=ta,tb=tb,L=L,ca=ca,cb=cb,W=W,V=V,C=C,R=R,S=S)))

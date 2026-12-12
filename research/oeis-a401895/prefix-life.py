import sys
kmax,depth,cap=map(int,sys.argv[1:4])
layer=[(7,8,7,8,32,17,-1)];T=10
last=[0]*(kmax+1);first=last.copy();peak=1;tested=0
for w in range(1,depth+1):
 nxt=[]
 for A,B,U,V,D,C,k in layer:
  if D==2 and A==V:print('ROOT',A,'width',w,flush=True);sys.exit(3)
  if k>=0:last[k]=w
  if k<0 and w%6==0 and w//6>kmax:continue
  for a in range(10):
   b=(-C-4*a)%10
   AA=10*A+a;BB=10*B+b;DD=100*D-30*(b*A+a*B)-3*a*b
   tested+=1
   if not 0<DD<=3*(AA+BB+1)+2:continue
   num=C+3*(a*V+b*U)+3*a*b*T
   assert num%10==0
   j=k
   if j<0 and (w+1)%6==0 and (AA%1000000 not in (0,777000) or BB%1000000 not in (0,858000)):
    j=(w+1)//6-1
    if j>kmax:continue
    first[j]+=1
   nxt.append((AA,BB,U+a*T,V+b*T,DD,num//10,j))
 layer=nxt;T*=10;peak=max(peak,len(layer))
 if w%75==0 or not layer:print('depth',w,'active',len(layer),'peak',peak,'tested',tested,flush=True)
 if not layer:break
 if len(layer)>cap:print('state cap');break
for k in range(kmax+1):print('first defect block',k,'initial',first[k],'last width',last[k])
print('remaining',len(layer),'peak',peak,'tested',tested,flush=True)

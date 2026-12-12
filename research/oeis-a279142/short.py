from pathlib import Path
p=Path(__file__).resolve().parent
exec((p/'height.py').read_text().split('for r in (3,7')[0])
bad=[];counts={};witness=[]
for x in range(1,993,8):
 a=(x+5)//2;b=a-6;row=[]
 for w in (1,2,4,8,16,32):
  if x+6+w>=N:break
  extra=F(a+w,b)^F(a+w,a)
  tip=0
  for i in range(1,w+1):
   for j in range(1,7):tip^=E(a+i,b+j)
  pat=(7*((1<<(6*(N//6+1)))-1)//63)&MASK
  badword=((tip>>(x+12))^pat)&((1<<(N-x-12))-1);row.append((w,badword.bit_count(),extra.bit_count(),(extra&-extra).bit_length()-1))
  if w==(4 if x%16==1 else 8):
   if badword:bad.append((x,w,(badword&-badword).bit_length()-1))
   z=F(a+w,b)^((MASK//3)*2)
   counts['light' if z>>(x+12) else 'dark']=counts.get('light' if z>>(x+12) else 'dark',0)+1
   if z>>(x+12) and len(witness)<10:witness.append((x,w,((z>>(x+12))&-(z>>(x+12))).bit_length()-1))
 if x<70:print(x,row,flush=True)
print('bad short pattern',len(bad),bad[:15],'exterior face after x+12',counts,'lit witnesses',witness,flush=True)

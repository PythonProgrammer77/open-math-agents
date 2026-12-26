\\ Auxiliary exact computations for MO 213033. PARI/GP 2.17.3.
\\ Run with gp -q MordellSmall.gp < /dev/null
default(parisizemax,500000000);
ensure69(c,m)=if(!c,error(m))
{
my(Z=polcyclo(7,y),z=Mod(y,Z),s=z+1/z);
my(w(i)=prod(j=1,3,subst(lift(s),y,z^j)^lift(Mod(j,7)^(-i))));
my(U=[z,Mod(7,Z),w(2),w(4)],e=[1,0,2,4]);
my(C=select(j->j%7!=0,[1..24]));
my(S=matrix(22,21,i,j,if(i==22,1,my(b=(C[i]*C[j])%49);13<=b&&b<=36)));
ensure69(matrank(Mod(1,2)*S)==21,"signatures");
for(i=1,4,
  my(u=U[i],v=subst(lift(u),y,z^3)/u^lift(Mod(3,7)^e[i]));
  ensure69(i==2||abs(norm(u))==1,"unit");
  ensure69(#nfroots(Z,x^7-lift(v))>0,"eigenclass");
  my(T=factor(polresultant(Z,x^7-lift(u),y))[1,1]);
  if(poldegree(T)<42,T=polcompositum(T,polcyclo(7,x))[1]);
  ensure69(poldegree(T)==42&&polisirreducible(T),"Kummer line");
  T=polredbest(T);
  my(g=polredbest(nfsubfields(T,7,1)[1]),B=bnfinit(g,1));
  print("septic ",g," D = ",B.disc);
  ensure69(B.no==1&&bnfcertify(B)==1&&bnfnarrow(B)[1]==1,"septic class");
  my(h=polredbest(polcompositum(g,x^2+7)[1]),A=bnfinit(h,1));
  print("quadratic compositum ",h," D = ",A.disc);
  ensure69(A.no==1&&bnfcertify(A,1)==1,"degree 14 class");
);
for(i=1,3,
  my(T=polredbest(polresultant(Z,x^7-lift(U[4]*z^i),y)));
  my(h=polredbest(nfsubfields(T,14,1)[1]),A=bnfinit(h,1));
  print("mixed line ",i," D = ",A.disc);
  ensure69(A.no==1&&bnfcertify(A,1)==1,"mixed class");
);
print("All checks passed.")
}
quit

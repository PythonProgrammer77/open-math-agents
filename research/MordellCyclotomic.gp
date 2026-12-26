\\ MO 213033. Run with PARI/GP using gp -q MordellCyclotomic.gp
\\ See MordellCyclotomic.md for the deduction from these finite checks.
check69(ok, msg) = if(!ok,error(msg))
{
my(c=x^3+x^2-2*x-1, d=x^3-3, H=polcompositum(c,d,1));
check69(#H==1,"compositum");
my(f=H[1][1],s=H[1][2],t=H[1][3]);
check69(poldegree(f)==9 && polisirreducible(f),"degree");
check69(subst(c,x,s)==0 && t^3==3,"equations");
my(B=bnfinit(f,1));
check69(bnfcertify(B)==1,"unconditional class group certification");
check69(B.no==1 && B.sign==[3,3],"class number or signature");
my(C=matrix(9,9,i,j,polcoef(lift(s^((j-1)%3)*t^((j-1)\3)),i-1)));
my(W=matrix(9,9,i,j,polcoef(lift(B.zk[j]),i-1)),D=W^-1*C);
check69(denominator(D)==1 && abs(matdet(D))==1,"integral basis");
check69(polisirreducible(Mod(1,2)*c),"dyadic residue field");
check69(polisirreducible(Mod(1,7)*d),"noncube at 7");
check69(subst(c,x,Mod(1,7)*x)==Mod(1,7)*(x-2)^3,"ramification at seven");
my(U=[-1+0*t,1+s,1-s-s^2,1-(2*s+s^2)*t+(1+s)*t^2,-1+s+s^2+s*t+t^2,-2+(-2-s+s^2)*t-t^2]);
my(rows=matrix(6,6),I=C^-1);
for(i=1,6,
  my(u=U[i],v=u^63-1);
  check69(abs(norm(u))==1,"unit");
  my(a=I*vector(9,j,polcoef(lift(v),j-1))~/2);
  check69(denominator(a)==1,"residue not one modulo two");
  for(j=1,6, rows[i,j]=a[j]%2);
  for(j=7,9, check69(a[j]%2==0,"quadratic coefficient"))
);
check69(matdet(rows)%2==1,"independence modulo four");
print("Class number ",B.no,", signature ",B.sign,", discriminant ",B.disc);
print("Unit residues (A0 A1 A2 B0 B1 B2)");
for(i=1,6,print(rows[i,]));
print("All checks passed.")
}
quit

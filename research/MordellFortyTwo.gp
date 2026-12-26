\\ Conditional on GRH for the bnfinit class group computations.
\\ PARI 2.17.3. Run with gp -q MordellFortyTwo.gp < /dev/null.
default(parisizemax,800000000);
check(c,m)=if(!c,error(m))
{
my(M=polcyclo(7,y),z=Mod(y,M),s=z+z^-1);
my(w(i)=prod(j=1,3,subst(lift(s),y,z^j)^lift(Mod(j,7)^(-i))));
my(a=w(2),b=w(4),U=concat([b],concat(vector(7,j,a*b^(j-1)),vector(49,j,7*a^((j-1)%7)*b^((j-1)\7)))));
my(A=polsubcyclo(7,3),pols=List());
check(#U==57,"projective plane over F7");
for(i=1,#U,
 my(u=U[i],f=polredbest(factor(polresultant(M,x^7-lift(u),y))[1,1]));
 if(poldegree(f)==7,f=polredbest(polcompositum(f,A)[1]));
 check(poldegree(f)==21 && polisirreducible(f),"degree");
 listput(pols,f);
);
my(V=Set(Vec(pols)));
print(#V," polynomials after removing duplicates.");
for(i=1,#V,
 my(f=V[i],B=bnfinit(f,1));
 check(B.no==1 && bnfnarrow(B)[1]==1,"narrow class");
 check(B.sign==[3,9] && abs(B.disc)==7^valuation(B.disc,7),"discriminant or signature");
 print([f,valuation(B.disc,7),B.no,bnfnarrow(B)[1]]);
);
print("All conditional checks passed.")
}
quit

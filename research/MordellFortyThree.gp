\\ Exact checks for the solvable case in MO 213033, using PARI/GP 2.17.3
\\ Run gp -q MordellFortyThree.gp < /dev/null
default(parisizemax,1200000000);
test69(c,m)=if(!c,error(m))
{
my(Z=polcyclo(42),z=Mod(x,Z),a=Mod(3,49));
test69(znorder(a)==42,"generator");
my(h=98*prod(j=1,21,-sum(k=0,41,lift(a^k)*z^(k*(2*j-1)))/98));
test69(h==43,"relative class number");
print("Relative class number ",lift(h));
my(g=x^7-7*x^5-7*x^4+7*x^3+14*x^2-9,F=x^21-5*x^14-8*x^7-1);
test69(polisirreducible(F)&&polisirreducible(g),"irreducibility");
test69(#nfisincl(g,F,1)>0&&#nfisincl(polsubcyclo(7,3),F,1)>0,"compositum");
my(A=bnfinit(F,1));
test69(A.no==1&&bnfcertify(A)==1&&bnfnarrow(A)[1]==1,"narrow class number");
print("Degree 21 discriminant ",A.disc,", certified narrow class number 1.");
print("All checks passed.")
}
quit

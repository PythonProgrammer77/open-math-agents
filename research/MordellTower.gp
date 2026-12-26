\\ Cyclotomic class number and modular symbol calculation for MO 213033. PARI/GP 2.17.3.
\\ No choice of real or imaginary period is needed.
default(parisizemax,1500000000);
default(threadsizemax,384000000);
require69(ok,msg)=if(!ok,error(msg))
{
my(E=ellinit([0,-3]),N=ellglobalred(E)[1]);
require69(N==972 && ellap(E,7)==5,"conductor or trace");
my(M=msinit(N,2),d=msdim(M),id=matid(d),W=id);
forprime(p=5,13,
  W=W*matker((mshecke(M,p)-ellap(E,p)*id)*W);
  print("p = ",p,"  ap = ",ellap(E,p),"  dimension = ",matsize(W)[2])
);
require69(matsize(W)[2]==2,"simultaneous eigenspace");
my(limit69=5,hm=1,te=2*6^2*2^3);
for(n=2,limit69,
  my(q=7^n,r=Mod(3,q),l=eulerphi(q),a=vector(l,j,lift(r^(j-1))));
  require69(znorder(r)==l,"generator");
  my(P=Polrev(a),U=polcyclo(l),V=polcyclo(l/3));
  hm*=7*polresultant(U,P)*polresultant(V,P)/(2*q)^(poldegree(U)+poldegree(V));
  require69(type(hm)=="t_INT"&&hm>0,"relative class");
  print("n=",n," h- digits=",#digits(hm)," gcd42=",gcd(hm,42)," time=",gettime());
  forstep(e=-1,1,2,
  my(U=W*matker((msstar(M)-e*id)*W));
  require69(matsize(U)[2]==1,"sign eigenspace");
  my(v=U[,1]/content(U[,1]));
  if(mseval(M,v,[oo,1/7])<0,v=-v);
  require69(msissymbol(M,v) && mshecke(M,7)*v==5*v && msstar(M)*v==e*v,"symbol");
  my(paths=mspathgens(M)[1]);
  for(i=1,#paths,require69(denominator(mseval(M,v,paths[i]))==1,"integrality"));
  for(i=1,#paths,require69(mseval(M,v,-paths[i])==e*mseval(M,v,paths[i]),"reflection"));
  my(a0=mseval(M,v,[oo,0]),A=vector(6,a,mseval(M,v,[oo,a/7])));
  print("sign ",e,"  m(0) = ",a0,"  values = ",A);
  require69(a0==1+e && A==if(e==1,[3,0,0,0,0,3],[1,0,0,0,0,-1]),"initial values");
  my(R=Polrev(vector(l,j,mseval(M,v,[oo,a[j]/q]))),c=if(e==1,2,1));
  te*=polresultant(polcyclo(l/c),R)*polresultant(polcyclo(l/(3*c)),R);
  print("symbol digits=",#digits(te)," time=",gettime());
 );
 print("gcd at ",n," = ",gcd(te,hm),"  v197 = ",valuation(te,197));
 require69(gcd(hm,42)==1 && te!=0,"bad prime");
 require69(gcd(te,hm)==if(n==2,1,197),"gcd");
 require69(valuation(te,197)==if(n==2,0,2),"valuation");
 require69(n!=2||hm==43,"first layer");
);
print("All checks passed.")
}
quit

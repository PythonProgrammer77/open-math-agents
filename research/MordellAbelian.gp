\\ Exact modular symbol calculation for MO 213033. PARI/GP 2.17.3.
\\ No choice of real or imaginary period is needed.
default(parisizemax,400000000);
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
  for(a=1,6,
    require69(sum(b=0,6,mseval(M,v,[oo,(a+7*b)/49]))+a0==5*A[a],"first step")
  );
  forstep(j=(1-e)/2,5,2,
    my(t1=sum(a=1,6,Mod(a,7)^j*A[a]),t2=sum(a=1,6,Mod(a,7)^j*(5*A[a]-a0)));
    require69(t1!=0 && t2!=0,"residue vanished");
    print("j = ",j,"  S1 = ",lift(t1),"  S2 = ",lift(t2),"  mod 7")
  )
);
print("All checks passed.")
}
quit

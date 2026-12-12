\\ Exhaust every smaller even center with an odd perfect-power neighbor.
\\ The absolute differences must both be composite for a counterexample.
\\ PARI proves primality with isprime before a witness is counted.
default(parisizemax,1000000000);
witness(m)={
  my(b=1,lo,hi);
  for(k=1,789,
    b*=2;lo=abs(m-b-1);hi=abs(m-b+1);
    if(lo<=1 || hi<=1,return(k));
    if(ispseudoprime(lo) && isprime(lo),return(k));
    if(ispseudoprime(hi) && isprime(hi),return(k))
  );
  error("missing witness for ",m);
};
{
  my(bound=444813635232,seen=Map(),largest=0);
  forstep(u=3,sqrtint(bound+1),2,
    my(c=u^2);
    while(c<=bound+1,
      forstep(m=c-1,c+1,2,
        if(m<bound && !mapisdefined(seen,m),
          largest=max(largest,witness(m));mapput(seen,m,1)
        )
      );
      c*=u
    )
  );
  if(#seen!=674741 || largest!=789 || witness(0)!=1 || witness(2)!=1,
    error("unexpected count or endpoint")
  );
  print("Verified all 674743 smaller centers with an odd perfect-power neighbor. The maximum first witness exponent is 789.");
}
quit;

from pathlib import Path
import json,sys

def simulate(a,d,N,report=None):
    x=a; bound=max(8*N,2*a+8)
    A=1<<a; rev=1<<(bound-a); pos=1<<max(0,d);neg=1<<max(0,-d)
    P=Q=0;count=0;minimum=None;blocks=0
    for i in range(2,N+1):
        valid=~(neg|(rev>>(bound-x))) & ((1<<x)-2) if x else 0
        if valid:
            jump=(valid&-valid).bit_length()-1
            neg |= 1<<jump
            nxt=x-jump
        else:
            good=~(pos|(A>>x)) & ~1
            jump=(good&-good).bit_length()-1
            P+=x;Q+=jump;count+=1
            minimum=x if minimum is None else min(x,minimum)
            nxt=x+jump
            pos|=1<<jump
            if report:report((i,x,jump,nxt))
        if nxt>bound:
            rev<<=nxt+N-bound
            bound=nxt+N
        x=nxt; A|=1<<x;rev|=1<<(bound-x)
        if i in (100,1000,10000,N):
            def mex(bits,first=1):
                t=~bits & ~((1<<first)-1);return (t&-t).bit_length()-1
            print(json.dumps(dict(a=a,d=d,N=i,ascent_count=count,sum_sources=P,sum_ascent_lengths=Q,
                average_surplus=(P-Q)/count if count else None,terminal=x,negative_mass=Q+a-x+max(0,-d),
                certified_through=(P-(Q+a-x+max(0,-d))-1)//count if count else 0,min_missing_vertex=mex(A),
                min_missing_pos=mex(pos),min_missing_neg=mex(neg),max_vertex=A.bit_length()-1)),flush=True)
if __name__=='__main__':
    a,d,N=map(int,sys.argv[1:]);simulate(a,d,N)

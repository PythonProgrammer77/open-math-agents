"""Distribution of the label on the extra box by exact polynomial interpolation."""
from math import factorial, prod
from functools import cache

def det(M):
    prev=sgn=1
    n=len(M)
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if M[i][k]),None)
        if pivot is None:
            return 0
        if pivot!=k:
            M[pivot],M[k]=M[k],M[pivot]
            sgn*=-1
        pivot=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a=pivot*M[i][j]-M[i][k]*M[k][j]
                assert a%prev==0
                M[i][j]=a//prev
        prev=pivot
    return sgn*M[-1][-1]

def distribution(shape,r):
    """Row r is one-based. Entry k counts label k+1 on the added box."""
    assert 1<=r<=len(shape) and min(shape)>0 and sorted(shape,reverse=True)==list(shape)
    N=sum(shape)
    b=list(reversed(range(len(shape))))
    L=[a+j for a,j in zip(shape,b)]
    scale=prod(map(factorial,L))
    def entry(i,t,z):
        lo=max(t,L[r-1]) if i<r else t
        return sum(z**(h-t)*(factorial(L[i])//(factorial(L[i]-h)*factorial(h-t)))
                   for h in range(lo,L[i]+1))
    vals=[det([[entry(i,t,z) for t in b] for i in range(len(shape))])
          for z in range(N+1)]
    coeff=[0]*(N+1)
    falling=[1]
    for k in range(N+1):
        assert vals[0]%factorial(k)==0
        for j,a in enumerate(falling):
            coeff[j]+=a*(vals[0]//factorial(k))
        falling=[x-k*y for x,y in zip([0]+falling,falling+[0])]
        vals=[y-x for x,y in zip(vals,vals[1:])]
    ans=[v*factorial(j)*factorial(N-j) for j,v in enumerate(coeff)]
    assert all(v>=0 and v%scale==0 for v in ans)
    return [v//scale for v in ans]

def independent(shape,r):
    N=sum(shape)
    @cache
    def extend(mu,placed):
        if sum(mu)==N and placed:
            return 1
        a=0
        for i,lim in enumerate(shape):
            if mu[i]<lim and (i==0 or mu[i-1]>mu[i]):
                a+=extend(mu[:i]+(mu[i]+1,)+mu[i+1:],placed)
        if not placed and mu[r-1]==shape[r-1]:
            a+=extend(mu,True)
        return a
    return extend((0,)*len(shape),False)

def partitions(n,top):
    if not n:
        yield ()
    for k in range(min(n,top),0,-1):
        for p in partitions(n-k,k):
            yield (k,)+p

if __name__=='__main__':
    total=0
    for n in range(1,11):
        for p in partitions(n,n):
            for r in range(1,len(p)+1):
                assert sum(distribution(p,r))==independent(p,r)
                total+=1
    print(total,"partition/row pairs checked")
    for n in range(1,9):
        p=tuple(range(n,0,-1))
        print(n,[sum(distribution(p,r)) for r in range(1,n+1)])
    print("label distribution for (4,3,2,1), row 2:",distribution((4,3,2,1),2))

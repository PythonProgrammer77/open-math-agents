"""Floating-point demonstrations of two criteria. For rigorous numerical
certificates, replace machine comparisons by outward-rounded interval bounds.
"""
from cmath import exp
from math import ceil, pi

def parameters(a,b,c,k):
    assert k>=0
    R = ceil(abs(a)+abs(b)+abs(c))+1
    L = 1+abs(b)+k*abs(c)
    return R,L,lambda z:z+a+b*exp(-z)+c*exp(-k*z)

def polygon(a,b,c,k,N):
    R,L,H=parameters(a,b,c,k)
    prev=H(-R*1j)
    count=0
    for j in range(1,2*R*N+1):
        if abs(prev)<=L/N:
            return None   # finer mesh or a root on the axis
        cur=H(1j*(j/N-R))
        sign=int(cur.imag>0)-int(prev.imag>0)
        if sign:
            t=-prev.imag/(cur.imag-prev.imag)
            if (prev+t*(cur-prev)).real<0:
                count+=sign
        prev=cur
    return count

def grid(a,b,c,k,N):
    R,L,H=parameters(a,b,c,k)
    return all(abs(H(complex(i/N,j/N-R)))>2*L/N
               for i in range(R*N+1) for j in range(2*R*N+1))

if __name__=='__main__':
    tests=0
    # G(z-i*t) with G(z)=z+d exp(-z), split the coefficient for k=1.
    for t in (0,.37,-2.5):
        for d in (.1,.5,1,1.5,1.6,2,4,7.8,8,11,14,15):
            b=d*exp(1j*t)
            exact=2*sum(pi/2+2*pi*j<d for j in range(4))
            for N in (16,64,256,1024,4096):
                ans=polygon(-1j*t,b/3,2*b/3,1,N)
                if ans is not None:
                    break
            assert ans==exact, (d,t,N,ans)
            tests+=1
    for arg in [(0,.5,0,1),(0,.5,.1,2),(.2j,.7,.05,1.5),
                (0,2,0,1),(-2,0,0,0),(-1,.1,.1,2)]:
        n=polygon(*arg,256)
        assert n is not None and grid(*arg,64)==(n==0)
        tests+=1
    print(tests,"tests passed")

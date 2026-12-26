"""Quadrature of the exact Fourier integral, using SciPy."""
from math import pi, sqrt, exp
import cmath
from scipy.integrate import quad
from scipy.special import erfcx
from scipy.optimize import brentq

def constants(c):
    def moments(s):
        r=2*sqrt(s/pi)/erfcx(c*sqrt(s))
        m=[1]
        for j in range(1,5):
            m.append(((2*j-1)*m[-1]+c**(2*j-1)*r)/(2*s))
        return m
    s=brentq(lambda s:moments(s)[1]-1,0.25,4/(1-c*c))
    _,_,m2,m3,m4=moments(s)
    v=m2-1
    k3=m3-3*m2+2
    k4=m4-4*m3+6*m2-3-3*v*v
    C=-1/(s*s*v)+k3/(2*s*v*v)+k4/(8*v*v)-5*k3*k3/(24*v**3)
    B=sqrt(pi/s)/2*exp(s*(1-c*c))*erfcx(c*sqrt(s))
    return s,v,B,C

def exact_ratio(c,n,s,v):
    # Divide the exact integral by its leading Gaussian approximation.
    def f(x):
        t=x/sqrt(n*v)
        w=s-1j*t
        phi=(cmath.exp(1j*t*(c*c-1))*cmath.sqrt(s/w)
             *erfcx(c*cmath.sqrt(w))/erfcx(c*sqrt(s)))
        return (phi**n * s/w).real
    z,err=quad(f,0,float('inf'),epsabs=2e-11,epsrel=2e-11,limit=500)
    assert err<1e-9
    return z*sqrt(2/pi)

if __name__=='__main__':
    for c in (.1,.3,.5,.7,.9):
        s,v,B,C=constants(c)
        print("c, rate, variance, base, correction:",c,s,v,B,C)
        for n in (16,64,256,1024):
            ratio=exact_ratio(c,n,s,v)
            print(n,"ratio",ratio,"n*(ratio-1)",n*(ratio-1))
            assert abs(ratio-1-C/n)<1/n**2
        # Independent moment integration at the chosen rate.
        z=quad(lambda x: exp(-s*x*x),c,float('inf'))[0]
        assert abs(B-z*exp(s))<1e-9
        assert abs(quad(lambda x:(x*x-1)*exp(-s*x*x)/z,c,float('inf'))[0])<1e-9

"""The unique-root formula, an attaining point, and numerical cross-checks."""
from math import comb, cos, pi, sin, atan, sqrt, gcd


def solve(p, q):
    assert p >= 0 and q >= 0 and p != q
    g = gcd(p,q)
    l, h = sorted((p//g, q//g))
    if (l+h)%2:
        return 2, 1/(2*g)
    a, b = (h+l)//2, (h-l)//2
    lo, hi = 0., 1.
    for _ in range(80):
        z = (lo+hi)/2
        if b*atan(b*z)+a*atan(a*z) < pi/2:
            lo = z
        else:
            hi = z
    z = (lo+hi)/2
    m = 2/sqrt((1+(a*z)**2)*(1+(b*z)**2))
    # b*i - a*j = (a-b-1)/2
    i = (pow(b,-1,a)*((a-b-1)//2)) % a
    x = ((pi/2+i*pi+atan(b*z))/a)/(2*pi*g)
    return m,x


def polynomial(a,b):
    # Coefficients in ascending powers of z^2.
    return [(-1)**j * sum(comb(a,k)*a**k*comb(b,2*j-k)*b**(2*j-k)
                         for k in range(2*j+1))
            for j in range((a+b)//2+1)]


if __name__ == '__main__':
    count = 0
    for q in range(1,41):
        for p in range(q):
            m,x = solve(p,q)
            f = lambda t: abs(cos(2*pi*p*t) - cos(2*pi*q*t))
            assert 0 <= x <= 1 and abs(m-f(x)) < 1e-11
            assert max(f(i/2048) for i in range(2049)) <= m+1e-11
            count += 1
    assert polynomial(3,2) == [1,-67,216]
    print(count,"pairs checked, including zero and common factors.")
    for p,q in ((1,3),(1,5),(3,7),(3,4),(9,33)):
        print(p,q,solve(p,q))

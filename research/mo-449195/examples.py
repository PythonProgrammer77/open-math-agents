"""Exhaust all words up to length six on two antipodal pairs and one fixed vertex."""
from itertools import product
letters=(-2,-1,1,2,3)
def bar(x):
    return 3 if x==3 else -x

def twist(x,y):
    return (y,x) if y in (x,bar(x)) else (bar(y),bar(x))

def U(w):
    return tuple(bar(y) if sum(abs(x)!=abs(y) for x in w[:j])%2 else y
                 for j,y in enumerate(w))

if __name__=='__main__':
    count=0
    for n in range(7):
        for w in product(letters,repeat=n):
            v=U(w)
            assert U(v)==w
            for j in range(n-1):
                z=w[:j]+twist(*w[j:j+2])+w[j+2:]
                assert U(z)==v[:j]+(v[j+1],v[j])+v[j+2:]
                count+=1
    print(count,"exchanges checked")

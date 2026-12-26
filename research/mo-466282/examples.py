"""Independent checks by tagged merge, necklace enumeration, and direct formulas."""
from math import isqrt

def tilings(w):
    if w==0:
        yield ()
    for i in (1,2):
        if w>=i:
            for rest in tilings(w-i):
                yield (i,)+rest

def words(r,total):
    if r==0:
        if total==0:
            yield ()
        return
    for k in range(total+1):
        for head in tilings(k):
            for tail in words(r-1,total-k):
                yield (head,)+tail

def primitive(w):
    # Test primitivity and being the first word of the rotation class.
    return all(w < w[j:]+w[:j] for j in range(1,len(w)))

def B(j):
    return j+j*(j+1)//6

def A(i):
    return i+(isqrt(24*i-7)-1)//2

if __name__=='__main__':
    N=100000
    i=j=1
    for rank in range(1,N+1):
        if 3*i<=j*(j+1)//2:
            assert rank==A(i)
            i+=1
        else:
            assert rank==B(j)
            j+=1
    print("Tagged merge checked:",N)
    for r in range(1,25):
        count=sum(primitive(w) for w in words(r,3))
        assert count==B(r+1)
        print(r,count)
    for r in range(1,10001):
        all_words=3*r+2*r*(r-1)+r*(r-1)*(r-2)//6
        periodic=r//3 if r%3==0 else 0
        assert all_words-periodic==r*B(r+1)
    print("Witt identity checked through 10000")

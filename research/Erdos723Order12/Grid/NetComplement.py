"""Exact local relation signatures and complementary-cut tests in field planes."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

from NetChartChange import ALT
from NetOverlay import AFF, BASES, BLOCKS, binary_span, binkernel, masks

def block_form(words):
    flat = [sum(a << (12*j) for j,a in enumerate(masks(z))) for z in words]
    space = binary_span(flat)
    gram = [sum(((x&y).bit_count()%2)<<k for k,y in enumerate(flat)) for x in flat]
    g = len(flat)-len(binkernel(gram))
    gauss = sum((-1)**(x.bit_count()//2) for x in space)
    nonsingular_radical = any(all((x&y).bit_count()%2 == 0 for y in flat)
                              and x.bit_count()%4 == 2 for x in space)
    # Minimal dimension for the quadratic image in a nondegenerate minus space:
    # the form has rank g. Equality permits neither a nonsingular radical
    # nor a nonnegative Gauss sum on the nondegenerate quotient.
    defect = g if gauss < 0 and not nonsingular_radical else g+2
    return len(words), g, gauss, nonsingular_radical, defect

def field_rows(q):
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'Enumerators'))
    from PositiveControls import plane
    lines = plane(q)
    return [tuple(next(s for s in range(q) if (lines[q*j+s]>>i)&1)
                  for j in range(q+1)) for i in range(q*q)]

def field_shortening(q,rows,axes):
    # Represent an even mask modulo the full direction by fixing its last bit
    # to zero and using its next-to-last bit for parity.
    allcells = (1<<(q*q))-1
    cols = []
    for j in axes:
        lines = [sum(1<<i for i,row in enumerate(rows) if row[j] == s) for s in range(q)]
        cols.extend(x^lines[-2] for x in lines[:-2])
    gens = binkernel(cols+[allcells])
    n = q-2
    mask = (1<<n)-1
    def norm(z):
        sizes = [((z>>(j*n))&mask).bit_count() for j in range(len(axes))]
        return sum(t+t%2 for t in sizes)//2%2
    # Eliminate two-dimensional symplectic planes in the restricted quadratic form.
    def polar(x,y):return norm(x)^norm(y)^norm(x^y)
    def gauss(rest):
        for j,x in enumerate(rest):
            for k in range(j):
                y = rest[k]
                if not polar(x,y):
                    continue
                others = [a^(x if polar(a,y) else 0)^(y if polar(a,x) else 0)
                          for i,a in enumerate(rest) if i not in (j,k)]
                return (-2 if norm(x) and norm(y) else 2)*gauss(others)
        return 0 if any(map(norm,rest)) else 1<<len(rest)
    return len(gens),gauss(gens)

def ring_kernel_size(q,rows,axes):
    from flint import fmpz_mat
    from math import gcd,prod
    if not axes:return 1
    def record(row):
        return [int(row[j] == k)-int(row[j] == q-2) for j in axes for k in range(q-2)]
    base=record(rows[0])
    matrix=[[a-b for a,b in zip(record(row),base)] for row in rows[1:]]
    form=fmpz_mat(matrix).snf()
    return prod(gcd(int(form[j,j]),q) for j in range(form.ncols()))

def controls(q,with_smith):
    rows=field_rows(q)
    axes=tuple(range(q+1))
    # The small orders test all unordered cuts. Larger orders test a nonnested
    # sequence of cuts; exact computations at large prime powers use Z/q.
    if q<=5:
        sets=[s for n in range((q+1)//2+1) for s in combinations(axes,n)]
    else:
        pattern=axes[::2]+axes[1::2]
        sets=[pattern[:n] for n in sorted({0,1,2,(q+1)//2})]
    for s in sets:
        t=tuple(j for j in axes if j not in s)
        if q%4==0:
            _,gs=field_shortening(q,rows,s)
            _,gt=field_shortening(q,rows,t)
            exponent=(q-2)*(len(t)-len(s))//2
            # Single-block Gauss sign is (-1)^(q/4).
            assert gt == (-1)**(q//4)*(1<<exponent)*gs
        if with_smith:
            ks=ring_kernel_size(q,rows,s);kt=ring_kernel_size(q,rows,t)
            assert kt == ks * q**((q-2)*(len(t)-len(s))//2)
    return len(sets)

def cosets4():
 rows=field_rows(4);full=(1<<16)-1
 block=[]
 for j in range(5):
  ls=[sum(1<<k for k,r in enumerate(rows) if r[j]==a) for a in range(4)]
  vals={}
  for tag in range(4):
   m=tag|((tag.bit_count()%2)<<2);x=sum(v for a,v in enumerate(ls) if m>>a&1)
   vals[min(x,x^full)]=(-1)**(m.bit_count()//2)
  block.append(vals)
 def eval(s):
  h={0:1}
  for j in s:
   out=Counter()
   for x,n in h.items():
    for y,q in block[j].items():
     w=x^y;out[min(w,w^full)]+=n*q
   h={x:n for x,n in out.items() if n}
  return h
 for n in range(3):
  for s in combinations(range(5),n):
   t=set(range(5))-set(s)
   a,b=eval(s),eval(t)
   assert {x:-2**(5-2*n)*v for x,v in a.items()}==b
 return 16

if __name__=='__main__':
    print('All labeled cosets in the order-four control:',cosets4(),'complementary cuts')
    full=binkernel([d[i]^d[10] for d in BLOCKS for i in range(10)]+[AFF])
    for v,w in [(BASES,(6,6,8,False,8)),(ALT,(6,2,0,True,4)),(full,(16,8,4096,False,10))]:
        assert block_form(v)==w
        print('dimension, polar rank, signed sum, nonsingular radical, defect bound:',w)
    for q in (3,4,5,8,9,16):
        with_smith='--ring' in sys.argv and q<16
        print('Field order',q,controls(q,with_smith),'cuts; integral Smith:',with_smith)

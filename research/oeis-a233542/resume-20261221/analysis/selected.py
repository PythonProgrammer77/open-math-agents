"""Reconstruct the subset used for the kernel proof in Many233.lean."""
import ast
from math import isqrt,prod
from pathlib import Path
from exact import table, trace

def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))

def optimize():
    # Each row keeps a prefix of its allowed exponents. For a given
    # maximum exponent, including every smaller choice only helps.
    rows={u:[r for r in range(1,26) if (u<<r)<40972800 and prime((u<<r)+1)]
          for u in table()}
    best={0:(1,[])}
    for rs in rows.values():
        new={}
        for b,(w,seq) in best.items():
            for cnt,r in enumerate(rs,1):
                if b+r>3080:
                    continue
                if new.get(b+r,(0,None))[0]<w*cnt:
                    new[b+r]=(w*cnt,seq+[cnt])
        best=new
    w,t,b,seq=max((w*(1+(3081-b)//4),w,b,seq) for b,(w,seq) in best.items())
    used=[(u,rows[u][:ct]) for u,ct in zip(rows,seq)]
    assert b==3065 and t==prod(len(v) for _,v in used) and w==5*t>2**617
    return used,w

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    used,w=optimize()
    src=Path(__file__).resolve().parent.parent/'lean'
    actual=(src/'Table233.lean').read_text().split('def selected : Rows :=')[1].split('set_option')[0]
    assert used==ast.literal_eval(actual.strip())
    U=prod(u for u,_ in used)
    q=(U<<3080)-1
    initial=trace(221,U,q)
    explicit=(src/'Explicit233.lean').read_text()
    for key,value in [('qFull',q),('initial',initial)]:
        assert int(explicit.split('def '+key+' : ℕ := ')[1].splitlines()[0])==value
    print('rows',len(used),'entries',sum(len(v) for _,v in used))
    print('maximum exponent sum',sum(max(v) for _,v in used))
    print('prime bits',q.bit_length())
    print('inputs',w)


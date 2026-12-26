"""Project coordinatewise squares over QQ using only polynomial linear algebra.
Tested with SymPy 1.14.0. Intended for small inputs. Run as python3 examples.py.
"""
from itertools import product
from sympy import Matrix, Poly, QQ, expand, eye, symbols, zeros, prod


def dense(columns, rows):
    return Matrix.hstack(*columns) if columns else zeros(rows, 0)


def kernel(A, ys):
    """Columns generating ker A over QQ[ys]. No monomial ordering required."""
    A = A.applyfunc(expand)
    n = A.cols
    nz = [(i, j) for i in range(A.rows) for j in range(n) if A[i, j] != 0]
    if not nz:
        return eye(n)
    unit = [(i, j) for i, j in nz if A[i, j].is_number]
    i, j = unit[0] if unit else min(nz, key=lambda ij: Poly(A[ij], *ys).total_degree())
    free = [l for l in range(n) if l != j]
    row = A.row(i)
    rest = A.extract([l for l in range(A.rows) if l != i], range(n))
    if unit:
        B = eye(n)[:, free]
        B[j, :] = -row[:, free] / row[j]
    else:
        pivot = row[j]
        t = next((x for x in ys if pivot.has(x) and Poly(pivot, x).LC().is_number), None)
        undo = {}
        if t is None:
            t = ys[-1]
            b = int(Poly(pivot, *ys).total_degree()) + 1
            shear = {y: t**(b**(a+1)) for a, y in enumerate(ys[:-1])}
            row = row.applyfunc(lambda h: expand(h.xreplace({y:y+v for y,v in shear.items()})))
            undo = {y:y-v for y,v in shear.items()}
        p = row[j]
        d = int(Poly(p, t).degree())
        # Dividing in EX works because the leading coefficient is a rational unit.
        def divide(g):
            q, r = Poly(g, t, domain="EX").div(Poly(p, t, domain="EX"))
            return expand(q.as_expr()), r
        columns, coeffs, lifts = [], [], []
        for l in free:
            v = zeros(n, 1)
            v[j], v[l] = -row[l], p
            columns.append(v)
            for a in range(d):
                q, r = divide(t**a * row[l])
                coeffs.append(Matrix([expand(r.nth(b)) for b in range(d)]))
                u = zeros(n, 1)
                u[j], u[l] = -q, t**a
                lifts.append(u)
        H = kernel(dense(coeffs, d), tuple(y for y in ys if y != t))
        B = dense(columns, n).row_join(dense(lifts, n) * H)
        B = B.applyfunc(lambda g: expand(g.xreplace(undo)))
    if rest.rows == 0:
        return B
    return (B * kernel(rest * B, ys)).applyfunc(expand)


def minimal(forms, ys):
    """Discard generated forms by row reduction on homogeneous components."""
    basis = []
    for g in forms:
        d = Poly(g, *ys).total_degree()
        rows = {}

        def independent(v):
            while v:
                a = max(v)
                if a not in rows:
                    rows[a] = {b:c/v[a] for b,c in v.items()}
                    return True
                c = v[a]
                for b,r in rows[a].items():
                    v[b] = v.get(b,0)-c*r
                    if not v[b]:
                        del v[b]
            return False

        from itertools import combinations_with_replacement
        for h in basis:
            terms = Poly(h, *ys).as_dict()
            m = d-Poly(h, *ys).total_degree()
            if m < 0:
                continue
            for inds in combinations_with_replacement(range(len(ys)), m):
                independent({tuple(a[i]+inds.count(i) for i in range(len(ys))):c
                             for a,c in terms.items()})
        if independent(Poly(g, *ys).as_dict()):
            basis.append(g)
    return basis


def square_image(fs, xs, ys):
    """Homogeneous generators for the contraction of (fs) by y_i -> x_i^2."""
    assert len(xs) == len(ys) and xs
    parity = list(product((0, 1), repeat=len(xs)))
    index = {e:i for i,e in enumerate(parity)}
    cols = [(-1, parity[0])] + [(f, e) for f in fs for e in parity]
    A = zeros(len(parity), len(cols))
    for j, (f, e) in enumerate(cols):
        for a, c in Poly(f, *xs, domain=QQ).terms():
            b = [u+v for u,v in zip(a,e)]
            A[index[tuple(u%2 for u in b)],j] += c*prod(y**(u//2) for y,u in zip(ys,b))
    # Only the block containing the first column can affect the output.
    keep = {0}
    while True:
        rows = [i for i in range(A.rows) if any(A[i,j] for j in keep)]
        new = {j for j in range(A.cols) if any(A[i,j] for i in rows)}
        if new == keep:
            break
        keep = new
    A = A.extract(rows, sorted(keep))
    B = kernel(A, ys)
    assert (A * B).applyfunc(expand) == zeros(A.rows, B.cols)
    out = set()
    for f in B.row(0):
        pieces = {}
        for a,c in Poly(f,*ys,domain=QQ).terms():
            h = sum(a)
            pieces[h] = pieces.get(h,0) + c*prod(y**b for y,b in zip(ys,a))
        for g in pieces.values():
            if g:
                out.add(Poly(g,*ys,domain=QQ).monic().as_expr())
    return minimal(sorted(out,key=lambda g:(Poly(g,*ys).total_degree(),str(g))),ys)


if __name__ == "__main__":
    x,y,z,w = xs = symbols("x y z w")
    X,Y,Z,W = ys = symbols("X Y Z W")
    conic = (Z-X-Y)**2-4*X*Y
    for fs, n, expected in [
        ([x+y+z],3,[conic]),
        ([z-x-y,w-x+y],4,[Z+W-2*X-2*Y,conic]),
        ([x*y-z*w],4,[X*Y-Z*W]),
        ([x*y,x*z],3,[X*Y,X*Z]),
        ([x*y-z**2],3,[X*Y-Z**2]),
        ([],3,[]),
    ]:
        vs = ys[:n]
        gs = square_image(fs,xs[:n],vs)
        # Check equality in both directions using homogeneous row spaces.
        assert minimal(gs+expected,vs) == gs
        assert minimal(expected+gs,vs) == expected
        print(fs, "=>", gs, flush=True)

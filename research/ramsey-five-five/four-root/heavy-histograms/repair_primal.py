"""Reconstruct a feasible basic solution exactly from integer active constraints."""
from fractions import Fraction as F

def independent_system(equations,size,prime):
    basis={};chosen=[]
    for source,rhs in equations:
        row=[v%prime for v in source]
        while True:
            lead=next((i for i,v in enumerate(row) if v),None)
            if lead is None:break
            if lead not in basis:
                inv=pow(row[lead],-1,prime);basis[lead]=[x*inv%prime for x in row];chosen.append(source+[rhs]);break
            pivot=basis[lead];v=row[lead]
            row=[(l-v*r)%prime for l,r in zip(row,pivot)]
        if len(chosen)==size:return chosen
    return None

def exact_solution(a):
    n=len(a);prev=1
    for k in range(n-1):
        pivot=next(i for i in range(k,n) if a[i][k])
        if pivot!=k:a[k],a[pivot]=a[pivot],a[k]
        p=a[k][k]
        for i in range(k+1,n):
            v=a[i][k]
            for j in range(k+1,n+1):
                numerator=a[i][j]*p-v*a[k][j]
                a[i][j]=numerator//prev
            a[i][k]=0
        prev=p
    x=[F(0)]*n
    for i in range(n-1,-1,-1):x[i]=(F(a[i][-1])-sum(a[i][j]*x[j] for j in range(i+1,n)))/a[i][i]
    return x

def reconstruct(ub,rows,solver,check):
    sol=solver.getSolution();basis=solver.getBasis()
    vals=sol.col_value;rowvals=sol.row_value
    for tolerance in (1e-7,1e-9,1e-12):
        fixed={j:u for j,(u,v) in enumerate(zip(ub,vals)) if u>0 and abs(v-u)<tolerance}
        free=[j for j,v in enumerate(vals) if v>tolerance and j not in fixed]
        pos={j:i for i,j in enumerate(free)};order=sorted(range(len(rows)),key=lambda i:(rows[i][0]!=rows[i][1],str(basis.row_status[i]).endswith('kBasic')))
        eqs=[]
        for i in order:
            lo,hi,co=rows[i]
            if lo==hi:rhs=lo
            elif lo is not None and abs(rowvals[i]-lo)<=1e-7:rhs=lo
            elif hi is not None and abs(rowvals[i]-hi)<=1e-7:rhs=hi
            else:continue
            a=[0]*len(free)
            for j,v in co.items():
                if j in pos:a[pos[j]]=v
                else:rhs-=v*fixed.get(j,0)
            if any(a):eqs.append((a,rhs))
        for p in (1000003,1000033):
            square=independent_system(eqs,len(free),p)
            if square is None:continue
            out={**fixed,**dict(zip(free,exact_solution(square)))}
            doc=['primal',[(k,F(v).numerator,F(v).denominator) for k,v in sorted(out.items()) if v]]
            try:check(ub,rows,doc);return doc
            except AssertionError:pass
    raise ValueError('could not reconstruct the rational feasible point')

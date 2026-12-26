"""Check the resolvent identities and compare the two sample covariance laws."""
import numpy as np

def law(t,a,x):
    return a*x+np.mean(t*x/(1+t*x))

def root(t,a,rho):
    lo,hi=0,rho/a
    for _ in range(64):
        s=(lo+hi)/2
        if law(t,a,s)<rho:
            lo=s
        else:
            hi=s
    return (lo+hi)/2

def sample(t,a,m,rng):
    d=len(t)
    G=rng.normal(size=(m,d))
    W=G*np.sqrt(t/d)
    A=a*np.eye(m)+W@W.T
    Q=np.linalg.inv(A)
    x=np.trace(Q)/d
    qg=Q@G
    u=(G*qg).sum(axis=0)/d
    y=u/(1-t*u)
    assert abs(m/d-a*x-np.mean(t*y/(1+t*y)))<2e-12
    # Directly remove three columns and check both Sherman-Morrison identities.
    for j in (0,d//2,d-1):
        col=W[:,j]
        Qj=np.linalg.inv(A-np.outer(col,col))
        assert abs(G[:,j]@Qj@G[:,j]/d-y[j])<2e-12
        assert -1e-10<=np.trace(Qj-Q)<=1/a+1e-10
    r=root(t,a,m/d)
    assert a*abs(x-r)<=np.mean(t*np.abs(y-x))+2e-12
    return x

if __name__=='__main__':
    rng=np.random.default_rng(402958)
    for d in (16,32,64,128):
        for t in (np.ones(d),np.tile([.5,1.5],d//2)):
            trials=[sample(t,.5,d,rng) for _ in range(12)]
            print(d,"first eigenvalue",t[0],"root",round(root(t,.5,1),8),
                  "sample mean",round(float(np.mean(trials)),8))
    print("96 matrix checks passed")

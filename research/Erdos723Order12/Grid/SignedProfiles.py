"""Apply the weight-18 point-pencil and pair-count tests beyond support thirty."""
from Audit30 import *
from TypePencils30 import HERE
from time import monotonic
def run(size,out):
    rep=0;signs=0;surv=0
    with out.open('w') as f:
        for k,(w,m,h) in enumerate(profiles(size)):
            count=0;good=0
            for n in signed_inputs(w,m):
                if n>n[13:]+n[:13]:continue
                count+=1
                blocks=surviving(w,n,False)
                if blocks:
                    print(json.dumps(dict(w=w,group_multiplicities=m,orbit=h,multiplicities=n,patterns=blocks),separators=(',',':')),file=f,flush=True)
                    good+=1
            print('profile',k,'orbit',h,'signed candidates',count,'passed',good,flush=True)
            rep+=1;signs+=count;surv+=good
    print('total',size,rep,signs,surv,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),Path(sys.argv[2]))

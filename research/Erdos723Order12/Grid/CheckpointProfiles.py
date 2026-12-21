"""Resume the support-profile filters one GL(3,3) orbit at a time."""
from itertools import product
from pathlib import Path
import argparse,json
from Audit30 import R,profiles,signed_inputs,surviving


def group():
    labels=R+[tuple(-x%3 for x in v) for v in R]
    ids=dict(zip(labels,range(26)))
    for x,y,z in product(labels,repeat=3):
        image=[tuple((a*i+b*j+c*k)%3 for i,j,k in zip(x,y,z)) for a,b,c in labels]
        if (0,0,0) not in image:yield tuple(ids[q] for q in image)


def signed_orbits(w,m,group_elements):
    g=[p for p in group_elements if all(m[i]==m[p[i]%13] for i in range(13))]
    pending=set(tuple(n) for n in signed_inputs(w,m));out=[]
    while pending:
        n=min(pending)
        orbit={tuple(n[i] for i in p) for p in g}
        assert orbit<=pending
        pending-=orbit;out.append((n,len(orbit)))
    return out


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('size',type=int);a.add_argument('path',type=Path);a.add_argument('profile',type=int);a.add_argument('--first',type=int,default=0);a.add_argument('--stop',type=int,default=1000000);a.add_argument('--list',action='store_true');a.add_argument('--resume',type=Path);args=a.parse_args()
    groups=list(group());assert len(groups)==11232
    w,m,h=next(v for i,v in enumerate(profiles(args.size)) if i==args.profile)
    orbits=signed_orbits(w,m,groups)
    print('profile',args.profile,'sign orbits',len(orbits),'signed mass',sum(k for n,k in orbits),flush=True)
    if not args.list:
        args.path.mkdir(exist_ok=True,parents=True)
        snapshot=args.resume or Path(__file__).resolve().parent/'Checkpoints'/f'support{args.size}-profile{args.profile}.json'
        saved=json.loads(snapshot.read_text()) if snapshot.exists() else {}
        for i,(n,k) in enumerate(orbits):
            if not args.first<=i<args.stop:continue
            path=args.path/f'support-{args.size}-profile-{args.profile}-orbit-{i}.json'
            if path.exists():continue
            data=saved.get(str(i))
            if data is None:
                b=surviving(w,list(n),False)
                data=dict(projective_weights=w,group_multiplicities=m,projective_orbit=h,signed_multiplicities=n,signed_orbit=k,patterns=b or [])
            else:
                assert tuple(data['projective_weights'])==tuple(w) and tuple(data['group_multiplicities'])==tuple(m)
                assert data['projective_orbit']==h and tuple(data['signed_multiplicities'])==n and data['signed_orbit']==k
                assert isinstance(data['patterns'],list)
            
            tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(data,separators=(',',':'))+'\n');tmp.replace(path)
            print('orbit',i,'mass',k,'patterns',len(data['patterns']),flush=True)

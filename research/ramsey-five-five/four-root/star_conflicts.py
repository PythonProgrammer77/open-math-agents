"""Find exact one-crossing contradictions in a partial two-shore gluing."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json
from link_roles import graph6


def analyze(A,B,M):
    V=range(43);adj={};unknown=[];forced={};blocked=[]
    for i,j in combinations(V,2):
        if i==0:c=int(j<=21)
        elif j<=21:c=(A[i-1]>>(j-1))&1
        elif i>21:c=1-((B[i-22]>>(j-22))&1)
        else:c=None if M[i-1][j-22]=='?' else int(M[i-1][j-22])
        adj[i,j]=adj[j,i]=c
        if c is None:unknown.append((i,j))
    while True:
        layer={};hits=[]
        for x,y in unknown:
            if adj[x,y] is not None:continue
            triangles={}
            for color in (0,1):
                high=[v for v in V if v not in (x,y) and adj[v,x]==adj[v,y]==color]
                witness=next((q for q in combinations(high,3) if all(adj[i,j]==color for i,j in combinations(q,2))),None)
                if witness is not None:triangles[color]=witness
            if len(triangles)==2:hits.append({'pair':[x,y],'blue':triangles[0],'red':triangles[1]})
            elif triangles:
                col,w=next(iter(triangles.items()));layer[x,y]=(1-col,w)
        if hits:return {'initial_unknown':len(unknown),'prior_forcings':list(forced.values()),'conflicts':hits,'same_layer_forced':len(layer)}
        if not layer:return {'initial_unknown':len(unknown),'prior_forcings':list(forced.values()),'conflicts':[],'unassigned':sum(adj[x,y] is None for x,y in unknown)}
        for pair,(new,w) in layer.items():
            x,y=pair;adj[x,y]=adj[y,x]=new;forced[pair]=[x,y,new,list(w)]

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('donors',type=Path);p.add_argument('folder',type=Path);p.add_argument('output',type=Path);z=p.parse_args();graphs=list(map(graph6,z.donors.read_text().splitlines()));out={}
    for file in sorted(z.folder.glob('*.json')):
        a,b=map(int,file.stem.split('-'));out[file.stem]=d=analyze(graphs[a],graphs[b],json.loads(file.read_text())['crossings'])
        print(file.stem,'prior forcing steps',len(d['prior_forcings']),'immediately contradictory edges',len(d['conflicts']),d['conflicts'][:1])
    z.output.write_text(json.dumps(out,indent=2)+'\n')

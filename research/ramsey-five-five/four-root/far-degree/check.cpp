#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <map>
#include <numeric>
using namespace std;
constexpr int M[5]={90,96,100,105,110};
struct Checker {
    int n,budget,redBudget,edges,normalBase,full;
    vector<int> d,w,rr,bb,target,adj,last,redDegree;
    vector<vector<vector<int>>> choices;
    vector<int> wt;
    long long assignments=0,graphs=0,local=0,joint=0,ramsey=0;
    bool colored(int b,vector<vector<int>>& all)const {
        vector<int> g(n);
        for(int i=0;i<n;i++)g[i]=b?(full^(1<<i)^adj[i]):adj[i];
        for(int i=0;i<n;i++){
            int deg=b?42-d[i]:d[i],floor=M[deg-19]-(b?bb[i]:rr[i]);
            for(int s=g[i];;s=(s-1)&g[i]){
                if(__builtin_popcount((unsigned)s)<=4) {
                    vector<int> role;bool good=true;
                    for(int j=0;j<n;j++)if(s>>j&1){
                        if(s&g[j]){good=false;break;}
                        role.push_back(b?42-d[j]:d[j]);
                    }
                    bool needs_quartet=deg<=20&&floor==M[deg-19];
                    int supply=0;
                    for(int degree:role)supply+=degree-21;
                    if(good&&(!needs_quartet||supply>=2))all[i].push_back(s);
                }
                if(!s)break;
            }
            if(all[i].empty())return false;
        }
        return true;
    }
    bool reciprocal(const vector<vector<int>>& domains,int left,vector<int>& chosen)const{
        if(left==0)return true;
        vector<int> best;int select=-1;
        for(int i=0;i<n;i++)if(left>>i&1){
            vector<int> good;
            for(int s:domains[i]){
                bool ok=true;
                for(int j=0;j<n;j++)if(!(left>>j&1)&&((s>>j&1)!=(chosen[j]>>i&1))){ok=false;break;}
                if(ok)good.push_back(s);
            }
            if(good.empty())return false;
            if(select<0||good.size()<best.size()){select=i;best=move(good);}
        }
        for(int v:best){chosen[select]=v;if(reciprocal(domains,left^(1<<select),chosen))return true;}
        return false;
    }
    bool hasFive(int b)const{
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((adj[i]>>j&1)==1-b)
        for(int k=0;k<j;k++)if((adj[k]>>i&1)==1-b&&(adj[k]>>j&1)==1-b)
        for(int l=0;l<k;l++)if((adj[l]>>i&1)==1-b&&(adj[l]>>j&1)==1-b&&(adj[l]>>k&1)==1-b)
        for(int m=0;m<l;m++)if((adj[m]>>i&1)==1-b&&(adj[m]>>j&1)==1-b&&(adj[m]>>k&1)==1-b&&(adj[m]>>l&1)==1-b)return true;
        return false;
    }
    void check(){
        graphs++;
        if(hasFive(0)||hasFive(1))return;
        ramsey++;
        vector<vector<int>> A(n),B(n);
        if(!colored(0,A)||!colored(1,B))return;
        local++;
        vector<int> z(n);
        if(!reciprocal(A,full,z)||!reciprocal(B,full,z))return;
        joint++;
    }
    void generate(int i) {
        if(i==n){check();return;}
        for(int j=i;j<n;j++) {
            int residual=target[j]-wt[adj[j]],lo=0,hi=0;
            for(int k=i;k<n;k++)if(k!=j){lo+=min(0,w[k]);hi+=max(0,w[k]);}
            if(residual<lo||residual>hi)return;
        }
        int val=target[i]-wt[adj[i]];
        if(val < -20||val>20)return;
        for(int s:choices[i][val+20]){
            adj[i]|=s;
            for(int j=i+1;j<n;j++)if(s>>j&1)adj[j]|=1<<i;
            generate(i+1);
            for(int j=i+1;j<n;j++)if(s>>j&1)adj[j]^=1<<i;
            adj[i]^=s;
        }
    }
    void deficits(int i,int r,int b){
        if(i==n){
            assignments++;for(int j=0;j<n;j++){int deg=d[j],nb=42-deg;target[j]=M[deg-19]+M[23-deg]-nb*(nb-1)/2+edges-21*deg-rr[j]-bb[j];}
            generate(0);return;
        }
        for(int a=0;a<=r;a++)for(int z=0;z<=b;z++){
            if(i&&d[i]==d[i-1]&&make_pair(a,z)<make_pair(rr[i-1],bb[i-1]))continue;
            rr[i]=a;bb[i]=z;deficits(i+1,r-a,b-z);
        }
    }
    Checker(array<int,5> counts,int r):redBudget(r){
        int m=0;for(int j=0;j<5;j++){m+=(19+j)*counts[j];if(j!=2)for(int t=0;t<counts[j];t++)d.push_back(19+j);}
        edges=m/2;budget=(counts[2]-11*(counts[0]+counts[4]))/2;n=d.size();full=(1<<n)-1;
        for(int a:d)w.push_back(a-21);
        adj.assign(n,0);rr.resize(n);bb.resize(n);target.resize(n);
        wt.resize(1<<n);for(int s=1;s<=full;s++){int k=__builtin_ctz((unsigned)s);wt[s]=wt[s^(1<<k)]+w[k];}
        choices.assign(n,vector<vector<int>>(41));for(int i=0;i<n;i++)for(int s=0;s<=full;s++)if(!(s&((1<<(i+1))-1)))choices[i][wt[s]+20].push_back(s);
        deficits(0,r,budget-r);
    }
};
int main(){
    for(int lo=0;lo<=3;lo++)for(int a=0;a<=40;a++)for(int b=0;b<=40-a;b++){
        int hi=3-lo,mid=40-a-b,total=19*lo+20*a+21*mid+22*b+23*hi;
        if(mid<33||total%2||total>902)continue;
        std::array<int,5> n{lo,a,mid,b,hi};
        for(int r=0;r<=(mid-33)/2;r++){
            Checker c(n,r);
            for(int v:n)std::cout<<v<<' ';
            std::cout<<r<<' '<<c.assignments<<' '<<c.graphs<<' '<<c.ramsey<<' '<<c.local<<' '<<c.joint<<'\n';
        }
    }
}

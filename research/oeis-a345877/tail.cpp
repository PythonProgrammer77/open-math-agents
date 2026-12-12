#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using Int = int64_t;
struct Event { Int n, x; };
Event next_event(Int q, Int n, Int x) {
    Int y=n+1-x;
    Int l=(q-x%q)%q, r=(q-y%q)%q;
    if (l<=r) return {n+2*l,x+l};
    return {n+2*r+1,y+r};
}
std::vector<int> zvalues(const std::vector<Int>& a){
    int n=a.size(),l=0,r=0;
    std::vector<int> z(n);
    for(int i=1;i<n;i++){
        if(i<=r)z[i]=std::min(r-i+1,z[i-l]);
        while(i+z[i]<n && a[z[i]]==a[i+z[i]])++z[i];
        if(i+z[i]-1>r){l=i;r=i+z[i]-1;}
    }
    return z;
}
Int lift_test(Int q, Event start, Event after) {
    Int P=after.n-start.n,d=after.x-start.x,x=start.x;
    if(d<0||d>P)return -1;
    Int d0=d;
    for(Int n=start.n;n<after.n;n++){
        if(x%q==0){
            if(d%q)return -1;
            x/=q;d/=q;
        }else{
            if(x%std::gcd(q,d)==0)return -1;
            x=n+1-x;d=P-d;
        }
    }
    return (x==after.x && d==d0)?P:-1;
}
int main(int argc,char**argv){
    if(argc<4)return 1;
    int a=atoi(argv[1]),b=atoi(argv[2]),E=atoi(argv[3]),H=argc>4?atoi(argv[4]):700;
    assert(H*3+2<E);
    long long tested=0,proposed=0,maxh=0,best=0;
    for(int q=a;q<=b;q++){
        std::vector<Event> v;v.reserve(E);
        v.push_back(next_event(q,1,1));
        for(int j=1;j<E;j++)v.push_back(next_event(q,v.back().n+1,v.back().x/q));
        for(int end=3*H+3;end<E;end=std::min(E,end+std::max(1,(E-3*H)/6))){
            if(end==E)break;
            std::vector<Int> gaps(3*H);for(int j=0;j<3*H;j++)gaps[j]=v[end-j].n-v[end-j-1].n;
            auto z=zvalues(gaps);
            for(int h=1;h<=H;h++)if(z[h]>=2*h){
                proposed++;maxh=std::max(maxh,(long long)h);
                auto s=v[end-h],t=v[end];
                if(t.x-s.x!=s.x-v[end-2*h].x)continue;
                tested++;auto period=lift_test(q,s,t);
                if(period>0){
                    std::cout<<"CERT q "<<q<<" start "<<s.n<<" x "<<s.x<<" period "<<period<<" shift "<<t.x-s.x<<" events "<<h<<std::endl;
                    return 0;
                }
            }
            best=std::max(best,(long long)v[end].n);
        }
    }
    std::cout<<"q "<<a<<".."<<b<<" divisions "<<E<<" max period in division events "<<H<<" candidates "<<proposed<<" equal translations "<<tested<<" largest tested time "<<best<<" largest recurring word "<<maxh<<" no certified affine tail\n";
}

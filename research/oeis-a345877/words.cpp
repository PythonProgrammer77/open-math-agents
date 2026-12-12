#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using I = int64_t;
I mod(I a,I p){a%=p;return a<0?a+p:a;}
struct Report{I words=0,states=0,cyclic=0,orbits=0,actual=0;};
bool analyze(int q,int h,int w,I cap,Report& rep,int sample){
    for(int j=1;j<h;j++){
        int rot=(w>>j)|((w% (1<<j))<<(h-j));
        if(rot<=w)return false;
    }
    I P=1,sign=1,c=0;
    for(int j=0;j<h;j++){
        int right=(w>>j)&1;
        if(right){c=P-c;sign=-sign;}
        P*=q;
    }
    I b=P-sign, a=c, g=std::gcd(b,a);a/=g;b/=g;
    if(!a||a==b)return false;
    assert(std::gcd(b,I(q))==1);
    I width=6*b+1,size=width*q;
    if(size>cap)return false;
    int inv=1;while(mod(b*inv,q)!=1)++inv;
    std::vector<I> slopes(h+1);slopes[0]=a;
    for(int j=0;j<h;j++){
        I u=(w>>j)&1?b-slopes[j]:slopes[j];
        assert(u%q==0);slopes[j+1]=u/q;
    }
    assert(slopes.back()==a);
    auto next=[&](I id)->I{
        I n=id/width,z=id%width-3*b;
        for(int j=0;j<h;j++){
            I x=mod(inv*mod(z+slopes[j]*n,q),q), l=mod(-x,q),r=mod(x-n-1,q);
            bool right=r<l;
            if(right!=bool((w>>j)&1)) return -1;
            I t=right?r:l,delta=2*t+1+right;
            I zz=(right?-z:z)+b*(t+right)-q*slopes[j+1]*delta;
            assert(zz%q==0);
            z=zz/q;n=(n+delta)%q;
            if(z>3*b||z< -3*b)return -1;
        }
        return n*width+z+3*b;
    };
    std::vector<int> mark(size,0),path;int cycles=0;I viable=0;rep.words++;rep.states+=size;
    for(int v=0;v<size;v++)if(!mark[v]){
        path.clear();I u=v;
        while(u>=0&&!mark[u]){
            mark[u]=v+1;path.push_back(u);u=next(u);
        }
        bool good=u>=0&&(mark[u]==-2||mark[u]==v+1);
        if(u>=0&&mark[u]==v+1)cycles++;
        if(good)viable+=path.size();
        for(int u:path)mark[u]=good?-2:-1;
    }
    if(!cycles)return false;
    rep.cyclic++;rep.orbits+=cycles;
    std::cout<<"template q="<<q<<" h="<<h<<" bits="<<w<<" slope="<<a<<"/"<<b
             <<" cycles="<<cycles<<" viable="<<viable<<std::endl;
    I n=1,x=1;
    for(int j=0;j<sample;j++){
        I z=b*x-a*n;
        if(z>=-3*b&&z<=3*b&&mark[(n%q)*width+z+3*b]==-2){
            std::cout<<"CAPTURE q "<<q<<" time "<<n<<" value "<<x<<" phase "<<w<<" slope "<<a<<"/"<<b<<std::endl;rep.actual++;return true;
        }
        I l=mod(-x,q),r=mod(x-n-1,q);
        if(l<=r){x=(x+l)/q;n+=2*l+1;}
        else{x=(n+1-x+r)/q;n+=2*r+2;}
    }
    return false;
}
int main(int argc,char**v){
    int q0=argc>1?atoi(v[1]):2,q1=argc>2?atoi(v[2]):15,hmax=argc>3?atoi(v[3]):7;
    I cap=argc>4?atoll(v[4]):900000;
    int sample=argc>5?atoi(v[5]):250000;
    Report R;
    for(int q=q0;q<=q1;q++)for(int h=2;h<=hmax;h++)for(int w=1;w<(1<<h)-1;w++)
        if(analyze(q,h,w,cap,R,sample))return 0;
    std::cout<<"summary q="<<q0<<".."<<q1<<" h<="<<hmax<<" cap="<<cap<<" words="<<R.words<<" states="<<R.states<<" words with cycles="<<R.cyclic<<" distinct cyclic orbits="<<R.orbits<<" canonical captures="<<R.actual<<"\n";
}

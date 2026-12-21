// Expand gauge-fixed signed block choices. Each output stores a root and a replay size.
#define PENCIL31_LIBRARY
#include "PencilRoot31.cpp"
#include <bitset>
#include <iomanip>
struct Alternative31 {
    vector<Mask> blocks;
    bitset<465> pairs;
};
struct Expansion31 {
    vector<vector<Alternative31>> families;
    array<Mask,128> blocks{};
    vector<size_t> order;
    uint64_t solutions=0,failed=0,nodes=0;
    int packet,rootHint=-1;
    string mode;
    filesystem::path base;
    ofstream records,survivors;
    void visit(size_t depth,int position,const bitset<465>& used){
        if(depth==order.size()){
            if(position!=128||used.count()!=465)throw runtime_error("invalid internal design");
            auto b=blocks;sort(b.begin(),b.end());solutions++;
            if(mode=="count")return;
            auto p=search31(b,8,3000,rootHint);
            if(p.root<0){p=search31(b,43,20000);}
            if(p.root<0){
                failed++;survivors<<packet<<" "<<solutions-1;
                for(auto x:b)survivors<<" "<<x;
                survivors<<"\n";
            }else{rootHint=p.root;nodes+=p.nodes;}
            records.put(char(p.root<0?255:p.root));
            for(int shift=0;shift<24;shift+=8)records.put(char(p.nodes>>shift));
            return;
        }
        for(const auto& a:families[order[depth]])if((a.pairs&used).none()){
            copy(a.blocks.begin(),a.blocks.end(),blocks.begin()+position);
            visit(depth+1,position+a.blocks.size(),used|a.pairs);
        }
    }
    void read(istream& in,int n){
        families.resize(n);order.resize(n);iota(order.begin(),order.end(),0);
        for(auto& family:families){
            int nOptions,k;in>>nOptions>>k;family.resize(nOptions);
            for(auto& a:family){
                a.blocks.resize(k);
                for(auto& b:a.blocks){
                    in>>b;
                    for(int j=0;j<31;j++)if(b>>j&1)
                        for(int i=0;i<j;i++)if(b>>i&1)a.pairs.set(j*(j-1)/2+i);
                }
            }
        }
        stable_sort(order.begin(),order.end(),[&](int a,int b){return families[a].size()<families[b].size();});
    }
    void run(){
        if(mode!="count"){
            auto f=base/to_string(packet);records.open(f.string()+".run",ios::binary);
            survivors.open(f.string()+".open");
            if(!records||!survivors)throw runtime_error("cannot open root manifest");
        }
        visit(0,0,{});
        if(mode!="count"){
            records.close();survivors.close();
            if(!records||!survivors)throw runtime_error("manifest write failed");
            filesystem::rename((base/to_string(packet)).string()+".run",(base/to_string(packet)).string()+".roots");
        }
    }
};
int main(int argc,char** argv){
    if(argc!=6)return 2;
    ifstream in(argv[1]);filesystem::path out=argv[2];filesystem::create_directories(out);
    int first=stoi(argv[3]),last=stoi(argv[4]);string mode=argv[5];
    int sig,id,mult,n;
    while(in>>sig>>id>>mult>>n){
        Expansion31 e;e.packet=id;e.base=out;e.mode=mode;e.read(in,n);
        if(id<first)continue;if(id>=last)break;
        if(mode!="count"&&filesystem::exists(out/(to_string(id)+".roots")))continue;
        e.run();
        cout<<sig<<" "<<id<<" "<<mult<<" "<<e.solutions<<" "<<e.failed<<" "<<e.nodes<<endl;
    }
}

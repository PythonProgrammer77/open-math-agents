// Generate only exterior pencils meeting the chosen roots and passing the proved profile filter.
#define SUPPORT30_LIBRARY
#include "SupportCover.cpp"
#include <set>
using Trace=vector<int>;
struct Allowed {
    array<int,30> label;
    vector<Trace> types,profiles;
    uint64_t use[24][14]{};
    explicit Allowed(const char* file){
        ifstream f(file);
        for(int& i:label)f>>i;
        auto read=[&](vector<Trace>& out){
            int n;f>>n;
            for(int i=0;i<n;i++){int k;f>>k;Trace a(k);for(auto &v:a)f>>v;
                sort(a.begin(),a.end());out.push_back(move(a));}
        };read(types);read(profiles);
        if(!f||profiles.size()!=36)throw runtime_error("invalid profile filter");
        for(int i=0;i<36;i++){
            array<int,24> qty{};for(int t:profiles[i])use[t][++qty[t]]|=uint64_t(1)<<i;
        }
    }
    int identify(uint32_t b)const{
        Trace t;for(int j=0;j<30;j++)if(b>>j&1)t.push_back(label[j]);
        sort(t.begin(),t.end());
        auto it=find(types.begin(),types.end(),t);
        if(it==types.end())throw runtime_error("unknown signed block type");return it-types.begin();
    }
};
struct RootPencils {
    const Allowed& filter;
    array<uint32_t,127> b;
    array<Trace,30> through;
    array<int,127> type{};array<int,24> count{};
    array<bool,127> cached{};array<vector<Trace>,127> by;
    RootPencils(const Allowed& f,const array<uint32_t,127>& masks):filter(f),b(masks){
        for(int j=0;j<127;j++){type[j]=f.identify(b[j]);
            for(int i=0;i<30;i++)if(b[j]>>i&1)through[i].push_back(j);}
    }
    void fill(int root,uint32_t left,uint64_t possible,Trace& path){
        if(!left){auto p=path;sort(p.begin(),p.end());by[root].push_back(move(p));return;}
        int i=countr_zero(left);
        for(int j:through[i])if((b[j]&left)==b[j]){
            int t=type[j];uint64_t next=possible&filter.use[t][count[t]+1];
            if(!next)continue;
            count[t]++;path.push_back(j);
            fill(root,left^b[j],next,path);
            path.pop_back();count[t]--;
        }
    }
    const vector<Trace>& get(int i){
        if(!cached[i]){int t=type[i];Trace path{i};count[t]++;
            fill(i,((1u<<30)-1)^b[i],filter.use[t][1],path);count[t]--;cached[i]=true;}
        return by[i];
    }
    bool exclude(const Trace& roots,int limit,filesystem::path dest){
        set<Trace> pencils;array<bool,127> seen{};
        for(auto r:roots){const auto& pp=get(r);pencils.insert(pp.begin(),pp.end());seen[r]=true;}
        int id[127][127],n=0;
        for(int i=0;i<127;i++)for(int j=i+1;j<127;j++)
            id[i][j]=id[j][i]=(seen[i]||seen[j])&&!(b[i]&b[j])?n++:-1;
        DLX solver(n,limit);
        for(auto& p:pencils){Trace cols;
            for(int a:p)if(seen[a])for(int z:p)if(z!=a&&(!seen[z]||a<z))cols.push_back(id[a][z]);
            solver.row(cols);
        }
        if(solver.search()!=0)return false;
        auto tmp=dest.string()+".new";ofstream out(tmp,ios::binary);put(out,roots.size());for(int a:roots)put(out,a);
        for(auto n:solver.tree)put(out,n);out.close();if(!out)throw runtime_error("write error");
        filesystem::rename(tmp,dest);return true;
    }
};
int main(int argc,char**argv){
    if(argc!=7)return 2;Allowed filt(argv[2]);ifstream f(argv[1]);filesystem::create_directories(argv[3]);
    int first=stoi(argv[4]),last=stoi(argv[5]),level=stoi(argv[6]),index=-1,cert=0,open=0;string line;
    while(getline(f,line)){index++;if(index<first)continue;if(index>=last)break;
        filesystem::path dest=filesystem::path(argv[3])/(to_string(index)+".tree");
        if(filesystem::exists(dest))continue;
        istringstream row(line);int z;for(int j=0;j<5;j++)row>>z;array<uint32_t,127>b;for(auto& x:b)row>>x;
        if(!row)throw runtime_error("truncated input");
        RootPencils r(filt,b);Trace order(127);iota(order.begin(),order.end(),0);
        auto priority=[&](int j){auto& t=filt.types[r.type[j]];
            return t.front()==t.back()?0:t.size()==4?1:t.size()==2?2:3;};
        stable_sort(order.begin(),order.end(),[&](int a,int z){return priority(a)<priority(z);});
        bool ok=false;
        for(int k=0;k<(level?127:15)&&!ok;k++)ok=r.exclude({order[k]},level?50000:2500,dest);
        for(int k:{2,3,6,10,15,24,40,80,127}){if(ok)break;
            ok=r.exclude(Trace(order.begin(),order.begin()+k),level?150000:3000,dest);}
        if(ok)cert++;else {open++;cout<<"open "<<index<<'\n'<<flush;}
    }
    cout<<"range "<<first<<" "<<last<<" newly certified "<<cert<<" open "<<open<<endl;
    return 0;
}

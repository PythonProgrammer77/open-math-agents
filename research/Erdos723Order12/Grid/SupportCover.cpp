// Project the exterior exact cover onto the disjoint pairs incident to marked blocks.
#define COVER_LIBRARY
#include "../Overlap/ClassCover.cpp"
#include <cassert>
#include <sstream>

struct Boundary30 {
    array<uint32_t,127> block;
    vector<vector<int>> partitions;
    array<vector<int>,30> through;
    array<int,127> small{},degree{};
    explicit Boundary30(const array<uint32_t,127>& b):block(b){
        int total=0;
        for(int i=0;i<127;i++){
            total+=popcount(b[i]);
            assert(popcount(b[i])>=2 && popcount(b[i])<=4);
            for(int p=0;p<30;p++)if(b[i]>>p&1)through[p].push_back(i);
            for(int j=0;j<i;j++)assert(popcount(b[j]&b[i])<=1);
        }
        assert(total==390);
        for(auto& t:through)assert(t.size()==13);
        vector<int> row;
        generate((1u<<30)-1,row);
        sort(partitions.begin(),partitions.end());
        for(auto& t:partitions)for(int j:t){degree[j]++;if(t.size()<=9)small[j]++;}
    }
    void generate(uint32_t left,vector<int>& path){
        if(!left){auto row=path;sort(row.begin(),row.end());partitions.push_back(move(row));return;}
        if(path.size()+(popcount(left)+3)/4>13)return;
        int pivot=countr_zero(left);
        for(int b:through[pivot])if((block[b]&left)==block[b]){
            path.push_back(b);generate(left^block[b],path);path.pop_back();
        }
    }
};

bool project(const Boundary30& g,vector<int> marked,int limit,const filesystem::path& dest){
    array<bool,127> active{};
    for(int b:marked)active[b]=true;
    int ids[127][127],n=0;
    for(int i=0;i<127;i++)for(int j=i+1;j<127;j++)
        ids[i][j]=ids[j][i]=(active[i]||active[j]) && !(g.block[i]&g.block[j]) ? n++ : -1;
    DLX solver(n,limit);
    vector<int> row;
    for(auto& t:g.partitions){
        row.clear();
        for(int a:t)if(active[a])for(int b:t)if(a!=b && (!active[b] || a<b))
            row.push_back(ids[a][b]);
        if(!row.empty())solver.row(row);
    }
    if(solver.search()!=0)return false;
    auto tmp=dest.string()+".new";ofstream out(tmp,ios::binary);
    put(out,marked.size());for(auto j:marked)put(out,j);
    for(auto j:solver.tree)put(out,j);
    out.close();if(!out)throw runtime_error("certificate write failed");
    filesystem::rename(tmp,dest);return true;
}

#ifndef SUPPORT30_LIBRARY
int main(int argc,char** argv){
    if(argc!=6)return 2;
    int first=stoi(argv[3]),last=stoi(argv[4]),strength=stoi(argv[5]);
    filesystem::create_directories(argv[2]);
    ifstream input(argv[1]);string line;int idx=-1;
    while(getline(input,line)){
        ++idx;if(idx<first)continue;if(idx>=last)break;
        auto dest=filesystem::path(argv[2])/(to_string(idx)+".tree");
        if(filesystem::exists(dest))continue;
        istringstream s(line);int ignored;
        for(int k=0;k<5;k++)s>>ignored;
        array<uint32_t,127> b{};for(auto& v:b)s>>v;
        if(!s)throw runtime_error("bad input");
        Boundary30 g(b);vector<int> order(127);iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](int a,int b){
            return make_tuple(-popcount(g.block[a]),g.small[a],g.degree[a])<
                   make_tuple(-popcount(g.block[b]),g.small[b],g.degree[b]);});
        bool done=false;
        for(int a=0;a<(strength?127:12) && !done;a++)
            done=project(g,{order[a]},strength?50000:2200,dest);
        for(int k:{2,3,4,7,12,23,45,84,127}){
            if(done)break;
            done=project(g,vector<int>(order.begin(),order.begin()+k),strength?350000:3500,dest);
        }
        cout<<idx<<" "<<g.partitions.size()<<" "<<(done?"certified":"open")<<"\n"<<flush;
    }
}
#endif

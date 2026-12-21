// At most one meeting for every pair of selected exterior points, even away from the roots.
#define SUPPORT30_LIBRARY
#include "SupportCover.cpp"
bool secondary(const Boundary30& d,vector<int> roots,int limit,filesystem::path dest){
    array<bool,blockCount> flagged{};
    for(auto b:roots)flagged[b]=true;
    int ids[blockCount][blockCount];int n=0;
    for(int a=0;a<blockCount;a++)for(int b=a+1;b<blockCount;b++)if(!(d.block[a]&d.block[b])&&(flagged[a]||flagged[b]))
        ids[a][b]=n++;
    int primary=n;
    for(int a=0;a<blockCount;a++)for(int b=a+1;b<blockCount;b++)if(!(d.block[a]&d.block[b])&&!flagged[a]&&!flagged[b])
        ids[a][b]=n++;
    DLX m(n,limit);
    m.left[0]=primary;m.right[primary]=0;
    for(int i=primary+1;i<=n;i++)m.left[i]=m.right[i]=i;
    vector<int> cols;
    for(auto& row:d.partitions){
        if(none_of(row.begin(),row.end(),[&](int j){return flagged[j];}))continue;
        cols.clear();
        for(size_t a=0;a<row.size();a++)for(size_t b=a+1;b<row.size();b++)
            cols.push_back(ids[row[a]][row[b]]);
        m.row(cols);
    }
    if(m.search()!=0)return false;
    auto tmp=dest.string()+".new";ofstream out(tmp,ios::binary);
    put(out,roots.size());for(auto v:roots)put(out,v);
    for(auto v:m.tree)put(out,v);
    out.close();if(!out)throw runtime_error("could not write proof");filesystem::rename(tmp,dest);return true;
}
int main(int argc,char** argv){
    if(argc!=6)return 2;
    ifstream in(argv[1]);string line;int idx=stoi(argv[3]),limit=stoi(argv[4]),seed=stoi(argv[5]);
    for(int j=0;j<=idx;j++)if(!getline(in,line))return 2;
    istringstream s(line);int h;for(int k=0;k<metadataCount;k++)s>>h;
    array<uint32_t,blockCount> b;for(auto& t:b)s>>t;Boundary30 d(b);
    vector<int> order(blockCount);iota(order.begin(),order.end(),0);
    stable_sort(order.begin(),order.end(),[&](int a,int b){
        return make_tuple(-popcount(d.block[a]),d.small[a],d.degree[a])<make_tuple(-popcount(d.block[b]),d.small[b],d.degree[b]);});
    int start=order[0];
    for(int i=0;i<32;i++){
        vector<int> roots{start,order[(i*13+seed)%(blockCount-1)+1]};
        if(secondary(d,roots,limit,argv[2])){cout<<"excluded with two roots "<<roots[0]<<" "<<roots[1]<<endl;return 0;}
    }
    for(int n:{3,4,5,8,13}){
        vector<int> roots(order.begin(),order.begin()+n);
        if(secondary(d,roots,limit,argv[2])){cout<<"excluded with "<<n<<" roots"<<endl;return 0;}
    }
    cout<<"budget produced no certificate"<<endl;
}

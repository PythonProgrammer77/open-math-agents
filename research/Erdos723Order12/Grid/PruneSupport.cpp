// A selected exterior partition must extend to a resolution through each of its blocks.
#define SUPPORT30_LIBRARY
#include "SupportCover.cpp"
struct Resolution:DLX {
    vector<int> owner,path,found;
    using DLX::DLX;
    void add(const vector<int>& r,int id){
        int start=left.size();row(r);owner.resize(left.size());
        fill(owner.begin()+start,owner.end(),id);
    }
    int dfs(){
        if(!right[0]){found=path;return 1;}
        if(++nodes>budget)return -1;
        int c=right[0];for(int j=right[c];j;j=right[j])if(size[j]<size[c])c=j;
        tree.push_back(c-1);cover(c);
        for(int i=down[c];i!=c;i=down[i]){
            path.push_back(owner[i]);
            for(int j=right[i];j!=i;j=right[j])cover(col[j]);
            int ans=dfs();if(ans)return ans;
            for(int j=left[i];j!=i;j=left[j])uncover(col[j]);
            path.pop_back();
        }
        uncover(c);return 0;
    }
};
struct PencilTest {
    vector<int> partners,parts;
    vector<vector<int>> edges;
    vector<int> solution;
    vector<uint16_t> tree;
    PencilTest(const Boundary30& d,int root,const vector<char>& alive){
        for(int k=0;k<blockCount;k++)if(!(d.block[root]&d.block[k]))partners.push_back(k);
        for(size_t j=0;j<alive.size();j++)if(alive[j]){
            auto& r=d.partitions[j];if(!binary_search(r.begin(),r.end(),root))continue;
            parts.push_back(j);edges.emplace_back();
            for(int b:r)if(b!=root)edges.back().push_back(b);
        }
    }
    int query(int forced,int budget){
        array<int,blockCount> ix{};ix.fill(-1);
        if(forced>=0)for(int b:edges[forced])ix[b]=-2;
        vector<int> back;for(int b:partners)if(ix[b]==-1){ix[b]=back.size();back.push_back(b);}
        Resolution solver(back.size(),budget);vector<int> row;
        for(size_t i=0;i<edges.size();i++){
            row.clear();
            for(int b:edges[i]){if(ix[b]<0)break;row.push_back(ix[b]);}
            if(row.size()==edges[i].size())solver.add(row,i);
        }
        int ans=solver.dfs();
        solution=move(solver.found);tree.clear();
        if(ans==1 && forced>=0)solution.push_back(forced);
        if(!ans)for(auto c:solver.tree)tree.push_back(back[c]);
        return ans;
    }
};
void writeTree(ostream& out,const vector<uint16_t>& t){
    put(out,t.size()&65535);put(out,t.size()>>16);for(auto b:t)put(out,b);
}
int main(int argc,char** argv){
    if(argc!=5&&argc!=6)return 2;
    ifstream in(argv[1]);int index=stoi(argv[3]),lim=stoi(argv[4]);string line;
    for(int j=0;j<=index;j++)if(!getline(in,line))return 2;
    istringstream s(line);int ignored;for(int j=0;j<metadataCount;j++)s>>ignored;
    array<uint32_t,blockCount> masks;for(auto& b:masks)s>>b;
    Boundary30 d(masks);vector<char> alive(d.partitions.size(),1);
    if(argc==6){
        ifstream initial(argv[5],ios::binary);
        vector<char> admitted((istreambuf_iterator<char>(initial)),{});
        if(admitted.size()!=alive.size())throw runtime_error("wrong initial pencil mask");
        alive=move(admitted);
    }
    if(alive.size()>=65535)throw runtime_error("row index exceeds certificate encoding");
    filesystem::path dest=argv[2];auto tmp=dest.string()+".new";
    ofstream out(tmp,ios::binary);
    for(int pass=0;pass<5;pass++){
        vector<int> ord(blockCount);iota(ord.begin(),ord.end(),0);
        array<int,blockCount> small{},deg{};
        for(size_t j=0;j<alive.size();j++)if(alive[j])for(int b:d.partitions[j]){
            if(d.partitions[j].size()<=9)small[b]++;deg[b]++;
        }
        stable_sort(ord.begin(),ord.end(),[&](int a,int b){
            return make_tuple(-popcount(masks[a]),small[a],deg[a])<make_tuple(-popcount(masks[b]),small[b],deg[b]);});
        int removed=0;
        for(int root:ord){
            PencilTest test(d,root,alive);
            int ans=test.query(-1,100000);
            if(!ans){
                put(out,root);put(out,0);writeTree(out,test.tree);out.close();
                filesystem::rename(tmp,dest);
                cout<<"excluded at block "<<root<<" after "<<removed<<" deletions in pass "<<pass<<"\n";return 0;
            }
            vector<char> seen(test.parts.size(),0);
            if(ans==1)for(int j:test.solution)seen[j]=1;
            vector<pair<int,vector<uint16_t>>> rejected;
            for(size_t i=0;i<seen.size();i++)if(!seen[i]){
                int status=test.query(i,lim);
                if(!status)rejected.emplace_back(test.parts[i],test.tree);
                if(status==1)for(int j:test.solution)seen[j]=1;
            }
            if(!rejected.empty()){
                put(out,root);put(out,rejected.size());
                for(auto& [j,t]:rejected){put(out,j);writeTree(out,t);alive[j]=false;removed++;}
            }
        }
        cout<<"pass "<<pass<<" removed "<<removed<<endl;
        if(!removed)break;
    }
    // Retain the certified deletions, then search the reduced incidence relation.
    out.close();filesystem::rename(tmp,dest.string()+".deletions");
    ofstream keep(dest.string()+".alive",ios::binary);
    keep.write(alive.data(),alive.size());keep.close();
    vector<vector<int>> residual;for(size_t j=0;j<alive.size();j++)if(alive[j])residual.push_back(d.partitions[j]);
    d.partitions=move(residual);d.small.fill(0);d.degree.fill(0);
    for(auto& row:d.partitions)for(int b:row){d.degree[b]++;if(row.size()<=9)d.small[b]++;}
    vector<int> order(blockCount);iota(order.begin(),order.end(),0);
    stable_sort(order.begin(),order.end(),[&](int a,int b){
        return make_tuple(-popcount(masks[a]),d.small[a],d.degree[a])<make_tuple(-popcount(masks[b]),d.small[b],d.degree[b]);});
    for(int p=0;p<24;p++)for(int k:{2,3,4,6,9,16}){
        vector<int> roots{order[0]};for(int i=0;i<k-1;i++)roots.push_back(order[1+(p*5+i)%(blockCount-1)]);
        if(project(d,roots,50000,dest.string()+".terminal")){
            cout<<"exclusion after certified deletions"<<endl;return 0;
        }
    }
    cout<<"deletions retained; no terminal certificate"<<endl;return 1;
}

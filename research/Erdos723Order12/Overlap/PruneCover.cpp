// Necessary residual resolutions at each block, with proof-producing row deletion.
#define COVER_LIBRARY
#include "ClassCover.cpp"
using Word=uint16_t;
void u32(ostream& out,uint32_t x){put(out,x&65535);put(out,x>>16);}
struct RootModel {
    vector<vector<int>> row,through;
    vector<int> original;
    vector<bool> used;
    vector<int> chosen,solution;
    vector<Word> proof;
    int limit=0,nodes=0;
    RootModel(const Design& d,const vector<char>& alive,int root){
        vector<int> id(117,-1);
        for(int i=0;i<117;i++)if(!(d.blocks[i]&d.blocks[root])){id[i]=through.size();through.emplace_back();}
        for(size_t j=0;j<d.classes.size();j++){
            const auto& cl=d.classes[j];
            if(!alive[j] || !binary_search(cl.begin(),cl.end(),root))continue;
            int r=row.size();row.emplace_back();original.push_back(j);
            for(int t:cl)if(t!=root){row.back().push_back(id[t]);through[id[t]].push_back(r);}
        }
        used.assign(80,false);
    }
    // Use a tiny exact-cover matrix, with forced rows imposed by compressing
    // away their eight disjoint-partner columns before building a DLX instance.
    int search(int forced,int budget){
        proof.clear();solution.clear();
        vector<char> occupied(80,0);
        if(forced>=0)for(int p:row[forced])occupied[p]=1;
        vector<int> rem(80,-1),back;
        for(int i=0;i<80;i++)if(!occupied[i]){rem[i]=back.size();back.push_back(i);}
        struct Solver:DLX {
            using DLX::DLX;
            vector<int> owner,stack,found;
            void add(const vector<int>& r,int id){
                int before=left.size();row(r);owner.resize(left.size());
                fill(owner.begin()+before,owner.end(),id);
            }
            int explore(){
                if(right[0]==0){found=stack;return 1;}
                if(++nodes>budget)return -1;
                int c=right[0];
                for(int j=right[c];j;j=right[j])if(size[j]<size[c]){c=j;if(!size[c])break;}
                tree.push_back(c-1);cover(c);
                for(int i=down[c];i!=c;i=down[i]){
                    stack.push_back(owner[i]);
                    for(int j=right[i];j!=i;j=right[j])cover(col[j]);
                    int result=explore();if(result)return result;
                    for(int j=left[i];j!=i;j=left[j])uncover(col[j]);
                    stack.pop_back();
                }
                uncover(c);return 0;
            }
        } engine(back.size(),budget);
        vector<int> v;v.reserve(8);
        for(size_t i=0;i<row.size();i++){
            v.clear();
            for(int p:row[i]){
                if(occupied[p])break;
                v.push_back(rem[p]);
            }
            if(v.size()==8)engine.add(v,i);
        }
        int status=engine.explore();nodes=engine.nodes;
        if(status==0)for(int k:engine.tree)proof.push_back(back[k]);
        if(status==1){solution=engine.found;if(forced>=0)solution.push_back(forced);}
        return status;
    }
};
void record(ostream& out,const vector<Word>& tree){u32(out,tree.size());for(auto c:tree)put(out,c);}
bool prune(const Design& d,const filesystem::path& dst,int strength){
    vector<char> alive(d.classes.size(),1);
    vector<int> order(117);iota(order.begin(),order.end(),0);
    auto tmp=dst.string()+".new";
    ofstream out(tmp,ios::binary);
    for(int pass=0;pass<7;pass++){
        array<int,117> sizes{};
        for(size_t i=0;i<alive.size();i++)if(alive[i])for(int k:d.classes[i])sizes[k]++;
        stable_sort(order.begin(),order.end(),[&](int a,int b){return sizes[a]<sizes[b];});
        int removed=0;
        for(int root:order){
            RootModel sub(d,alive,root);
            int status=sub.search(-1,strength?40000:1500);
            if(status==0){
                put(out,root);put(out,0);record(out,sub.proof);out.close();
                if(!out)throw runtime_error("write error");
                filesystem::rename(tmp,dst);return true;
            }
            vector<char> good(sub.row.size(),0);
            if(status==1)for(int j:sub.solution)good[j]=1;
            vector<pair<int,vector<Word>>> rejected;
            for(int j=0;j<int(sub.row.size());j++){
                if(good[j])continue;
                int outcome=sub.search(j,strength?3000:100);
                if(outcome==0)rejected.emplace_back(sub.original[j],sub.proof);
                if(outcome==1)for(int v:sub.solution)good[v]=1;
            }
            if(!rejected.empty()){
                put(out,root);put(out,rejected.size());
                for(auto& [j,proof]:rejected){
                    put(out,j);record(out,proof);alive[j]=0;removed++;
                }
            }
        }
        if(!removed)break;
    }
    // Try selected disjoint pairs after deleting all globally impossible classes.
    vector<Parallel> left;
    for(size_t j=0;j<alive.size();j++)if(alive[j])left.push_back(d.classes[j]);
    Design reduced=d;reduced.classes=move(left);
    auto temp_tree=dst.string()+".tail";
    for(int k:{2,3,5,8,15,32,64,117}){
        vector<int> marked(order.begin(),order.begin()+k);
        if(!test(reduced,marked,strength?400000:12000,temp_tree))continue;
        put(out,65535);ifstream inp(temp_tree,ios::binary);out<<inp.rdbuf();out.close();
        filesystem::remove(temp_tree);filesystem::rename(tmp,dst);return true;
    }
    out.close();filesystem::remove(tmp);return false;
}
int main(int argc,char** argv){
    if(argc!=6)return 2;
    const int start=stoi(argv[3]),stop=stoi(argv[4]),level=stoi(argv[5]);
    ifstream input(argv[1]);int state,i=-1;
    while(input>>state){
        array<int,12> b;for(int& x:b)input>>x;
        ++i;if(i<start)continue;if(i>=stop)break;
        auto stem=filesystem::path(argv[2])/to_string(i);
        auto dst=stem.string()+".prune";
        if(filesystem::exists(stem.string()+".tree") || filesystem::exists(dst))continue;
        Design d(state,b);
        bool ok=prune(d,dst,level);
        cout<<i<<' '<<(ok?"certified":"open")<<'\n'<<flush;
    }
}

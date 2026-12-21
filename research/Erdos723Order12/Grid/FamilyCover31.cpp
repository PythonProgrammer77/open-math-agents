// Refute all internal realizations of a point-signature packet at once.
#define COVER_LIBRARY
#include "../Overlap/ClassCover.cpp"
#include <map>
#include <set>
#include <sstream>
using Mask=uint32_t;
using Family=vector<vector<Mask>>;
using Packet=vector<Family>;
constexpr Mask support=(1u<<31)-1;
struct RootProjection {
    vector<Mask> possible;
    array<vector<int>,31> through{};
    vector<vector<int>> pairColumns;
    vector<vector<int>> choices;
    int primary=0;
    explicit RootProjection(const Packet& packet,Mask root) {
        set<Mask> blocks;
        for(const auto& family:packet)for(const auto& option:family)
            blocks.insert(option.begin(),option.end());
        possible.assign(blocks.begin(),blocks.end());
        int count=possible.size();
        vector<vector<int>> primal,secondary;
        set<vector<int>> seenMandatory,seenOptional;
        for(int i=0;i<31;i++)for(int j=i+1;j<31;j++){
            Mask pair=(1u<<i)|(1u<<j);
            if(pair&root)continue;
            bool canMeet=false;vector<int> disjoint;
            for(int t=0;t<count;t++)if((possible[t]&pair)==pair){
                if(possible[t]&root)canMeet=true;else disjoint.push_back(t);
            }
            if(disjoint.empty())continue;
            if(canMeet)seenOptional.insert(disjoint);else seenMandatory.insert(disjoint);
        }
        for(const auto& family:packet)for(int x=0;x<31;x++) {
            if(root>>x&1)continue;
            set<int> counts, candidates;
            for(const auto& opt:family){
                int n=0;
                for(Mask b:opt)if(!(b&root)&&(b>>x&1)){
                    n++;candidates.insert(lower_bound(possible.begin(),possible.end(),b)-possible.begin());
                }
                counts.insert(n);
            }
            if(*counts.rbegin()!=1)continue;
            vector<int> col(candidates.begin(),candidates.end());
            if(*counts.begin()==1)seenMandatory.insert(col);else seenOptional.insert(col);
        }
        for(const auto& col:seenMandatory){primal.push_back(col);seenOptional.erase(col);}
        for(const auto& col:seenOptional)secondary.push_back(col);
        primary=primal.size();
        pairColumns.resize(count);
        int index=0;
        for(const auto* cols:{&primal,&secondary})for(const auto& col:*cols) {
            for(int a:col)pairColumns[a].push_back(index);
            index++;
        }
        for(int t=0;t<count;t++)if(!(possible[t]&root))
            for(int x=0;x<31;x++)if(possible[t]>>x&1)through[x].push_back(t);
        vector<int> blocksInPencil;
        enumerate(support^root,blocksInPencil);
    }
    void enumerate(Mask remaining,vector<int>& path){
        if(!remaining){
            vector<int> row;
            for(int t:path)row.insert(row.end(),pairColumns[t].begin(),pairColumns[t].end());
            sort(row.begin(),row.end());
            if(!row.empty()&&row[0]<primary&&adjacent_find(row.begin(),row.end())==row.end())
                choices.push_back(move(row));
            return;
        }
        if(path.size()+1+(popcount(remaining)+3)/4>13)return;
        int p=countr_zero(remaining);
        for(int i:through[p]){
            Mask b=possible[i];
            if((b&remaining)==b){path.push_back(i);enumerate(remaining^b,path);path.pop_back();}
        }
    }
    bool exclude(int budget, Mask root,const filesystem::path& output) {
        int n=primary;
        for(const auto& v:pairColumns)if(!v.empty())n=max(n,v.back()+1);
        DLX dlx(n,budget);
        dlx.right[primary]=0;dlx.left[0]=primary;
        for(int i=primary+1;i<=n;i++)dlx.left[i]=dlx.right[i]=i;
        sort(choices.begin(),choices.end());
        choices.erase(unique(choices.begin(),choices.end()),choices.end());
        for(const auto& row:choices)dlx.row(row);
        if(dlx.search()!=0)return false;
        ofstream f(output,ios::binary);put(f,root&65535);put(f,root>>16);
        for(auto v:dlx.tree)put(f,v);
        return true;
    }
};
int main(int argc,char** argv){
    if(argc!=7)return 2;
    int first=stoi(argv[3]),last=stoi(argv[4]),rootLimit=stoi(argv[5]),budget=stoi(argv[6]);
    ifstream f(argv[1]);filesystem::create_directories(argv[2]);
    int idx,k;
    while(f>>idx>>k){
        Packet p(k);
        for(auto& family:p){
            int m,t;f>>m>>t;family.assign(m,vector<Mask>(t));
            for(auto& option:family)for(auto& b:option)f>>b;
        }
        if(idx<first)continue;
        if(idx>=last)break;
        set<Mask> roots;
        for(const auto& family:p)for(Mask b:family[0])
            if(all_of(family.begin(),family.end(),[&](const auto& opt){return find(opt.begin(),opt.end(),b)!=opt.end();}))
                roots.insert(b);
        vector<Mask> r(roots.begin(),roots.end());
        stable_sort(r.begin(),r.end(),[](Mask a,Mask b){return popcount(a)>popcount(b);});
        bool done=false;
        auto file=filesystem::path(argv[2])/(to_string(idx)+".tree");
        if(filesystem::exists(file))continue;
        int attempts=0;
        for(auto rt:r){
            RootProjection m(p,rt);
            if(m.exclude(budget,rt,file)){done=true;break;}
            if(++attempts==rootLimit)break;
        }
        cout<<idx<<" "<<(done?"excluded":"open")<<" roots tried "<<attempts+(int)done<<endl;
    }
}

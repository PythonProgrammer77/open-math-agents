// Replay projected exact-cover trees. Reconstruct only pencils hitting a named block.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Row=vector<unsigned>;
void need(bool x,const char* message){if(!x)throw runtime_error(message);}

#ifdef SUPPORT31
constexpr int pointCount=31, blockCount=128, metadataCount=2;
#else
constexpr int pointCount=30, blockCount=127, metadataCount=5;
#endif
struct Replay {
    vector<Row> rows,columns;
    vector<bool> forbidden,used;
    Row words;size_t pos=0;
    void check(size_t covered){
        need(covered<columns.size(),"surviving exact cover");
        need(pos<words.size(),"missing proof branch");
        unsigned pivot=words[pos++];
        need(pivot<columns.size()&&!used[pivot],"invalid branch pivot");
        for(unsigned j:columns[pivot])if(!forbidden[j]){
            Row deleted;
            for(unsigned a:rows[j]){
                need(!used[a],"intersecting forced rows");used[a]=true;
                for(unsigned k:columns[a])if(!forbidden[k]){deleted.push_back(k);forbidden[k]=true;}
            }
            check(covered+rows[j].size());
            for(unsigned a:rows[j])used[a]=false;
            for(unsigned k:deleted)forbidden[k]=false;
        }
    }
};
struct Profiles {
    array<unsigned,pointCount> tag{};
    vector<Row> types;
    set<Row> allowed;
    void read(const filesystem::path& file) {
        ifstream f(file);for(auto& x:tag) f>>x;
        int n;f>>n;need(n>0,"empty profile type table");
        auto next=[&](){unsigned k;f>>k;Row v(k);for(auto& a:v)f>>a;sort(v.begin(),v.end());return v;};
        while(n--)types.push_back(next());
        f>>n;need(n>0,"empty allowable profile set");
        while(n--)allowed.insert(next());
        need(bool(f),"truncated profile table");
    }
    unsigned type(uint32_t b) const {
        Row v;for(unsigned p=0;p<pointCount;p++)if(b>>p&1)v.push_back(tag[p]);
        sort(v.begin(),v.end());auto it=find(types.begin(),types.end(),v);
        need(it!=types.end(),"unknown block type");return it-types.begin();
    }
};
struct Input {
    const Profiles* restriction=nullptr;
    array<unsigned,blockCount> types{};
    array<uint32_t,blockCount> block{};array<Row,pointCount> on;set<Row> pencils;
    void enumerate(uint32_t remaining,Row& chosen){
        if(!remaining){
            if(restriction){
                Row p;for(auto b:chosen)p.push_back(types[b]);sort(p.begin(),p.end());
                if(!restriction->allowed.contains(p))return;
            }
            Row sorted=chosen;sort(sorted.begin(),sorted.end());pencils.insert(move(sorted));return;
        }
        if(chosen.size()>=13)return;
        int p=31-countl_zero(remaining);
        for(unsigned j:on[p])if((remaining&block[j])==block[j]){
            chosen.push_back(j);enumerate(remaining^block[j],chosen);chosen.pop_back();
        }
    }
    size_t run(const filesystem::path& file){
        for(unsigned j=0;j<blockCount;j++){
            if(restriction)types[j]=restriction->type(block[j]);
            need(block[j]>0 && block[j]<(1u<<pointCount),"point labels");
            for(int p=0;p<pointCount;p++)if(block[j]>>p&1)on[p].push_back(j);
        }
        for(int p=0;p<pointCount;p++){
            need(on[p].size()==13,"point degree");
            for(int q=p+1;q<pointCount;q++){
                int count=0;for(unsigned j:on[p])count+=(block[j]>>q)&1;
                need(count==1,"internal pair coverage");
            }
        }
        Replay r;ifstream in(file,ios::binary);need(bool(in),"missing certificate");
        for(int a=in.get();a!=EOF;a=in.get()){
            int b=in.get();need(b!=EOF,"odd certificate length");r.words.push_back(a+256*b);
        }
        need(!r.words.empty(),"missing roots");unsigned n=r.words[0];
        need(n>0&&n<=blockCount&&r.words.size()>n+1,"root count");
        set<unsigned> roots(r.words.begin()+1,r.words.begin()+1+n);
        need(roots.size()==n&&*roots.rbegin()<blockCount,"bad root IDs");r.pos=n+1;
        for(auto a:roots){Row p{a};enumerate(((1u<<pointCount)-1)^block[a],p);}
        array<array<int,blockCount>,blockCount> id{};for(auto& row:id)row.fill(-1);
        for(unsigned a=0;a<blockCount;a++)for(unsigned b=a+1;b<blockCount;b++)
            if(!(block[a]&block[b])&&(roots.contains(a)||roots.contains(b))){
                id[a][b]=r.columns.size();r.columns.emplace_back();
            }
        for(auto& p:pencils){
            Row v;
            for(size_t j=0;j<p.size();j++)for(size_t k=j+1;k<p.size();k++){
                int c=id[p[j]][p[k]];if(c>=0)v.push_back(c);
            }
            need(!v.empty(),"empty projected class");
            for(unsigned c:v)r.columns[c].push_back(r.rows.size());
            r.rows.push_back(move(v));
        }
        size_t start=r.pos;
        r.forbidden.assign(r.rows.size(),false);r.used.assign(r.columns.size(),false);
        r.check(0);need(r.pos==r.words.size(),"surplus certificate");
        return r.pos-start;
    }
};
int main(int argc,char** argv){
    if(argc!=5&&argc!=6)return 2;
    Profiles profiles;if(argc==6)profiles.read(argv[5]);
    int first=stoi(argv[3]),last=stoi(argv[4]);ifstream in(argv[1]);string line;
    int count=0,j=-1;uint64_t nodes=0;
    while(getline(in,line)){
        ++j;if(j<first)continue;if(j>=last)break;
        istringstream s(line);int ignored;
        for(int k=0;k<metadataCount;k++)s>>ignored;
        Input d;if(argc==6)d.restriction=&profiles;for(auto& b:d.block)s>>b;need(bool(s),"truncated design");
        nodes+=d.run(filesystem::path(argv[2])/(to_string(j)+".tree"));count++;
    }
    need(count==last-first,"short file of designs");
    cout<<count<<" internal systems, "<<nodes<<" independently replayed proof nodes\n";
    return 0;
}

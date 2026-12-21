// Standalone replay of all 31-point family choices and one-block resolution certificates.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Option=vector<Mask>;
using Family=vector<Option>;
void require31(bool test,const char* msg){if(!test)throw runtime_error(msg);}
struct AuditRoot {
    vector<Mask> blocks;
    array<vector<int>,31> incident;
    vector<vector<int>> rows,locations;
    vector<int> count,sequence;
    vector<bool> inactive,covered;
    int visited=0,limit;
    void pencils(Mask left) {
        if(!left){rows.push_back(sequence);return;}
        if(sequence.size()==12)return;
        int pivot=31-countl_zero(left);
        for(int b:incident[pivot])if(!(blocks[b]&~left)){
            sequence.push_back(b);pencils(left^blocks[b]);sequence.pop_back();
        }
    }
    void branch(int remaining){
        require31(remaining>0,"an exterior resolution survived");
        require31(++visited<=limit,"replay exceeds node count");
        int best=-1;
        for(size_t c=0;c<count.size();c++)if(!covered[c]&&(best<0||count[c]<count[best])){
            best=c;if(count[c]==0)break;
        }
        for(int r:locations[best])if(!inactive[r]){
            vector<int> removed;
            for(int c:rows[r]){
                covered[c]=true;
                for(int k:locations[c])if(!inactive[k]){
                    removed.push_back(k);inactive[k]=true;
                    for(int h:rows[k])count[h]--;
                }
            }
            branch(remaining-rows[r].size());
            for(int c:rows[r])covered[c]=false;
            for(int k:removed){inactive[k]=false;for(int h:rows[k])count[h]++;}
        }
    }
    AuditRoot(const vector<Mask>& all,int root,int expected):limit(expected){
        require31(root>=0&&root<(int)all.size(),"invalid root number");
        Mask r=all[root];
        for(Mask b:all)if(!(b&r)){
            int n=blocks.size();blocks.push_back(b);
            for(int p=0;p<31;p++)if(b>>p&1)incident[p].push_back(n);
        }
        require31(blocks.size()==size_t(127-12*popcount(r)),"wrong disjoint-partner count");
        pencils(0x7fffffff^r);
        locations.resize(blocks.size());covered.assign(blocks.size(),false);
        for(size_t i=0;i<rows.size();i++)for(int c:rows[i])locations[c].push_back(i);
        for(const auto& v:locations)count.push_back(v.size());
        inactive.assign(rows.size(),false);branch(blocks.size());
        require31(visited==limit,"incorrect node count in manifest");
    }
};
struct PacketAudit {
    vector<Family> families;
    vector<vector<bitset<465>>> pairs;
    vector<Mask> current;
    ifstream manifest;int id;uint64_t leaves=0,nodes=0,open=0;
    void enumerate(int layer,bitset<465> covered){
        if(layer==(int)families.size()){
            require31(covered.all()&&current.size()==128,"incomplete internal design");
            int a=manifest.get(),b=manifest.get(),c=manifest.get(),d=manifest.get();
            require31(min({a,b,c,d})>=0,"truncated manifest");
            leaves++;
            if(a==255){open++;return;}
            int expected=b+256*c+65536*d;auto sorted=current;sort(sorted.begin(),sorted.end());
            AuditRoot check(sorted,a,expected);nodes+=check.visited;return;
        }
        for(size_t j=0;j<families[layer].size();j++)if(!(pairs[layer][j]&covered).any()){
            const auto& alt=families[layer][j];auto size=current.size();
            current.insert(current.end(),alt.begin(),alt.end());
            enumerate(layer+1,covered|pairs[layer][j]);current.resize(size);
        }
    }
    void run(const filesystem::path& path){
        stable_sort(families.begin(),families.end(),[](const auto& a,const auto& b){return a.size()<b.size();});
        for(const auto& f:families){
            pairs.emplace_back();
            for(const auto& option:f){
                bitset<465> bits;
                for(auto b:option){
                    require31(popcount(b)>=2&&popcount(b)<=4&&b<=0x7fffffff,"invalid block mask");
                    int k=0;
                    for(int j=1;j<31;j++)for(int i=0;i<j;i++,k++)if((b>>i&1)&&(b>>j&1)){
                        require31(!bits.test(k),"point pair repeated in an option");bits.set(k);
                    }
                }
                pairs.back().push_back(bits);
            }
        }
        manifest.open(path,ios::binary);require31(bool(manifest),"missing manifest");enumerate(0,{});
        require31(manifest.get()==EOF,"excess manifest entries");
    }
};
int main(int argc,char** argv){
    if(argc!=5)return 2;
    int first=stoi(argv[3]),last=stoi(argv[4]);ifstream in(argv[1]);filesystem::path dir=argv[2];
    int signature,id,multiplicity,num;
    while(in>>signature>>id>>multiplicity>>num){
        PacketAudit p;p.families.resize(num);
        for(auto& f:p.families){
            int m,n;in>>m>>n;f.assign(m,Option(n));for(auto& opt:f)for(auto& mask:opt)in>>mask;
        }
        if(id<first)continue;if(id>=last)break;
        p.run(dir/(to_string(id)+".roots"));
        cout<<signature<<" "<<id<<" "<<multiplicity<<" "<<p.leaves<<" "<<p.open<<" "<<p.nodes<<endl;
    }
}

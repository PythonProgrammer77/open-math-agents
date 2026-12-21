// Test necessary exact covers of the disjoint triple pairs incident to marked triples.
// An UNSAT result is accompanied by a tree of uncovered pair choices, in preorder.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Triple = uint32_t;
using Parallel = array<int,9>;
const int base[12][3]={{0,1,2},{0,3,6},{0,4,8},{0,5,7},{1,3,8},{1,4,7},{1,5,6},{2,3,7},{2,4,6},{2,5,8},{3,4,5},{6,7,8}};
const int extra[16]={13,14,16,17,19,20,22,23,25,26,28,29,31,32,34,35};
constexpr uint32_t allpoints=(1u<<27)-1;
struct Design {
    vector<Triple> blocks;
    array<vector<int>,27> pencil;
    vector<Parallel> classes;
    array<int,117> count{};
    Design(int state,const array<int,12>& rhs) {
        array<int,36> coef;
        coef.fill(1);
        for(int j=0;j<16;j++) if((state>>j)&1)coef[extra[j]]=2;
        for(int p=0;p<9;p++)blocks.push_back(7u<<(3*p));
        for(int i=0;i<12;i++)for(int x=0;x<3;x++)for(int y=0;y<3;y++){
            int z=((rhs[i]-coef[3*i]*x-coef[3*i+1]*y+12)*coef[3*i+2])%3;
            blocks.push_back((1u<<(3*base[i][0]+x))|(1u<<(3*base[i][1]+y))|(1u<<(3*base[i][2]+z)));
        }
        for(int j=0;j<117;j++)for(int i=0;i<27;i++)if(blocks[j]>>i&1)pencil[i].push_back(j);
        for(int i=0;i<117;i++)for(int j=0;j<i;j++)if(popcount(blocks[i]&blocks[j])>1)throw runtime_error("non-Steiner input");
        Parallel row{};
        enumerate(0,0,row);
        sort(classes.begin(),classes.end());
        for(auto& c:classes)for(int i:c)count[i]++;
    }
    void enumerate(uint32_t used,int depth,Parallel& row){
        if(used==allpoints){auto s=row;sort(s.begin(),s.end());classes.push_back(s);return;}
        int p=countr_zero(allpoints^used);
        for(int i:pencil[p])if(!(used&blocks[i])){
            row[depth]=i;enumerate(used|blocks[i],depth+1,row);
        }
    }
};
struct DLX {
    vector<int> left,right,up,down,col,size;
    vector<uint16_t> tree;
    int budget,nodes=0;
    explicit DLX(int n,int limit):left(n+1),right(n+1),up(n+1),down(n+1),col(n+1),size(n+1),budget(limit){
        for(int i=0;i<=n;i++){left[i]=i?i-1:n;right[i]=i==n?0:i+1;up[i]=down[i]=col[i]=i;}
    }
    void row(const vector<int>& js){
        int first=left.size(),n=js.size();
        for(int j=0;j<n;j++){
            int c=js[j]+1,index=left.size();
            left.push_back(first+(j+n-1)%n);right.push_back(first+(j+1)%n);
            up.push_back(up[c]);down.push_back(c);col.push_back(c);
            down[up[c]]=index;up[c]=index;size[c]++;
        }
    }
    void cover(int c){
        right[left[c]]=right[c];left[right[c]]=left[c];
        for(int i=down[c];i!=c;i=down[i])for(int j=right[i];j!=i;j=right[j]){
            down[up[j]]=down[j];up[down[j]]=up[j];size[col[j]]--;
        }
    }
    void uncover(int c){
        for(int i=up[c];i!=c;i=up[i])for(int j=left[i];j!=i;j=left[j]){
            size[col[j]]++;down[up[j]]=j;up[down[j]]=j;
        }
        right[left[c]]=c;left[right[c]]=c;
    }
    int search(){
        if(right[0]==0)return 1;
        if(++nodes>budget)return -1;
        int c=right[0];
        for(int j=right[c];j;j=right[j])if(size[j]<size[c]){c=j;if(size[c]==0)break;}
        tree.push_back(c-1);
        cover(c);
        for(int i=down[c];i!=c;i=down[i]){
            for(int j=right[i];j!=i;j=right[j])cover(col[j]);
            int result=search();
            if(result)return result;
            for(int j=left[i];j!=i;j=left[j])uncover(col[j]);
        }
        uncover(c);return 0;
    }
};
void put(ostream& out,uint16_t x){out.put(char(x&255));out.put(char(x>>8));}
bool test(const Design& d,vector<int> mark,int limit,const filesystem::path& dest){
    sort(mark.begin(),mark.end());
    array<bool,117> selected{};
    for(auto k:mark)selected[k]=true;
    int ids[117][117]{};
    int m=0;
    for(int a=0;a<117;a++)for(int b=a+1;b<117;b++){
        int v= ((selected[a]||selected[b]) && !(d.blocks[a]&d.blocks[b]))?m++:-1;
        ids[a][b]=ids[b][a]=v;
    }
    DLX model(m,limit);
    vector<int> row;row.reserve(36);
    for(const auto& cl:d.classes){
        row.clear();
        for(int i=0;i<9;i++)if(selected[cl[i]])for(int j=0;j<9;j++)
            if(i!=j && (!selected[cl[j]] || i<j))row.push_back(ids[cl[i]][cl[j]]);
        if(!row.empty())model.row(row);
    }
    if(model.search()!=0)return false;
    auto tmp=dest.string()+".new";ofstream out(tmp,ios::binary);
    put(out,mark.size());for(int i:mark)put(out,i);
    for(auto c:model.tree)put(out,c);
    out.close();if(!out)throw runtime_error("writing certificate");
    filesystem::rename(tmp,dest);return true;
}
#ifndef COVER_LIBRARY
int main(int argc,char** argv){
    if(argc!=6)return 2;
    const int start=stoi(argv[3]),stop=stoi(argv[4]),level=stoi(argv[5]);
    filesystem::create_directories(argv[2]);
    ifstream input(argv[1]);int state,i=-1;
    while(input>>state){
        array<int,12> b;for(int& x:b)input>>x;
        ++i;if(i<start)continue;if(i>=stop)break;
        auto dst=filesystem::path(argv[2])/(to_string(i)+".tree");
        if(filesystem::exists(dst))continue;
        Design d(state,b);
        vector<int> idx(117);iota(idx.begin(),idx.end(),0);
        stable_sort(idx.begin(),idx.end(),[&](int a,int b){return d.count[a]<d.count[b];});
        bool solved=false;
        // Every possible cover must solve each projection. Choosing marked blocks
        // by their actual numbers of parallel classes only orders the tests.
        for(int j=0;j<(level?117:6) && !solved;j++)solved=test(d,{idx[j]},level?20000:1500,dst);
        for(int k:{2,3,4,6,9,13,20,32,55,117}){
            if(solved)break;
            vector<int> mark(idx.begin(),idx.begin()+k);
            solved=test(d,mark,level?180000:5000,dst);
        }
        cout<<i<<' '<<d.classes.size()<<' '<<(solved?"certified":"open")<<'\n'<<flush;
    }
    return 0;
}

#endif

// Resolution of the 79 disjoint partners of one four-secant on a 31-point support.
#define COVER_LIBRARY
#include "../Overlap/ClassCover.cpp"
#include <sstream>
using Mask=uint32_t;
struct Resolution31 {
    array<Mask,128> blocks{};
    vector<Mask> partners;
    array<vector<int>,31> through{};
    vector<int> current;
    vector<vector<int>> rows;
    DLX searcher;
    Resolution31(const array<Mask,128>& b,int root,int budget)
        :blocks(b),searcher(127-12*popcount(b[root]),budget) {
        for(Mask x:b)if(!(x&b[root])){
            int i=partners.size();partners.push_back(x);
            for(Mask v=x;v;v&=v-1)through[countr_zero(v)].push_back(i);
        }
        if(partners.size()!=size_t(127-12*popcount(b[root])))throw runtime_error("incorrect disjoint degree");
        generate(((1u<<31)-1)^b[root]);
        sort(rows.begin(),rows.end());
        for(const auto& row:rows)searcher.row(row);
    }
    void generate(Mask left){
        if(!left){auto r=current;sort(r.begin(),r.end());rows.push_back(move(r));return;}
        if(current.size()+1+(popcount(left)+3)/4>13)return;
        for(int j:through[countr_zero(left)]){
            Mask b=partners[j];if((b&left)!=b)continue;
            current.push_back(j);generate(left^b);current.pop_back();
        }
    }
};
struct Proof31 {int root=-1,nodes=0;};
Proof31 search31(const array<Mask,128>& b,int trials,int budget,int preferred=-1) {
    vector<int> order;
    if(preferred>=0)order.push_back(preferred);
    for(int i=0;i<128;i++)if(popcount(b[i])==4 && i!=preferred)order.push_back(i);
    for(int i=0;i<(int)order.size()&&i<trials;i++){
        int rt=order[i];Resolution31 r(b,rt,budget);
        if(r.searcher.search()==0)return {rt,r.searcher.nodes};
    }
    return {};
}
#ifndef PENCIL31_LIBRARY
int main(int argc,char** argv){
    if(argc!=4)return 2;
    ifstream f(argv[1]);int trials=stoi(argv[2]),budget=stoi(argv[3]);string s;
    while(getline(f,s)){
        istringstream in(s);int source,id;in>>source>>id;
        array<Mask,128>b;for(auto& v:b)in>>v;
        if(!in)throw runtime_error("truncated input");
        auto proof=search31(b,trials,budget);
        cout<<id<<" "<<proof.root<<" "<<proof.nodes<<"\n";
    }
}
#endif

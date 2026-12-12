// Independent certificate checker for the (84,129) fixed-side gluing obstruction.
// Input: A84.g6, r45_24.g6, certificates.tsv (one record per side-degree profile).
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask=unsigned;
using Counts=std::array<int,19>;
void require(bool test,const char*message) { if(!test) throw std::runtime_error(message); }

std::vector<Mask> decode(const std::string& text) {
    int n=text.at(0)-63;
    require(n>0 && n<31,"order");
    std::vector<Mask> a(n);
    int high=1,low=0;
    for(size_t j=1;j<text.size();++j){
        int digit=text[j]-63;
        require(digit>=0 && digit<64,"invalid encoding");
        for(int mask=32;mask && high<n; mask/=2) {
            if (digit & mask) {
                a.at(high)|=1u<<low; a.at(low)|=1u<<high;
            }
            if (++low==high) {++high;low=0;}
        }
    }
    require(high==n,"short graph6");
    return a;
}
int main() {
    std::ifstream big("r45_24.g6"), small("A84.g6"), certs("certificates.tsv");
    require(big.good() && small.good() && certs.good(),"input files");
    std::map<Counts,std::vector<int>> by_degree;
    std::string s;
    int line_no=0;
    while(std::getline(big,s)) {
        ++line_no;
        int ed=0;
        for(size_t i=1;i<s.size();++i) ed+=std::popcount(Mask(s[i]-63));
        if(ed!=129)continue;
        auto h=decode(s);require(h.size()==24,"H order");
        Counts counts{};
        for(Mask r:h)++counts.at(23-std::popcount(r));
        by_degree[counts].push_back(line_no);
    }
    std::map<int,std::pair<Counts,int>> profiles;
    std::set<int> sizes;
    int all_h=0;
    for(const auto& [counts, ids]:by_degree) {
        profiles[ids.front()]={counts,int(ids.size())};all_h+=ids.size();
        for(int t=0;t<=18;++t)if(counts[t])sizes.insert(t);
    }
    require(line_no==352366 && all_h==147,"catalog order");
    int nA=0;
    std::array<long long,3> killed{};
    std::vector<unsigned char> independence(1<<18);
    while(std::getline(small,s)) {
        ++nA;
        auto a=decode(s);require(a.size()==18,"A order");
        int degree_sum=0; for (auto g:a)degree_sum+=std::popcount(g);
        require(degree_sum==168,"A edges");
        std::vector<Mask> triples;
        for(int i=0;i<18;++i)for(int j=i+1;j<18;++j)
            if(!((a[i]>>j)&1))
                for(int k=j+1;k<18;++k)
                    if(!(((a[i]|a[j])>>k)&1))triples.push_back((1u<<i)|(1u<<j)|(1u<<k));
        std::array<std::vector<std::vector<int>>,19> options;
        // Compute independence number by deletion/contraction of a highest vertex,
        // independently from the producer's counts of independent 2/3/4-sets.
        for(Mask mask=1;mask<(1u<<18);++mask) {
            const int v=std::bit_width(mask)-1;
            const Mask rest=mask^(1u<<v);
            independence[mask]=std::max<int>(independence[rest],1+independence[rest & ~a[v]]);
            const int t=std::popcount(mask);
            if(independence[mask]>3 || !sizes.contains(t))continue;
            auto& feat=options[t].emplace_back();
            for(int i=0;i<18;++i)if((mask>>i)&1)feat.push_back(i);
            for(int j=0;j<int(triples.size());++j)
                if((mask&triples[j])==triples[j])feat.push_back(18+j);
        }
        std::set<int> seen;
        for(size_t h=0;h<profiles.size();++h) {
            std::string rec;require(bool(std::getline(certs,rec)),"missing certificate");
            std::istringstream fields(rec);
            int index,id,kind;require(bool(fields>>index>>id>>kind),"bad record");
            require(index==nA && profiles.contains(id) && seen.insert(id).second,"wrong pair");
            require(kind>=0 && kind<=2,"uncertified pair");
            std::vector<int> w(18+triples.size(),1);std::fill_n(w.begin(),18,0);
            if(kind==1){int vertex,p;require(bool(fields>>vertex>>p),"row price");w.at(vertex)=p;}
            if(kind==2)for(int& p:w)require(bool(fields>>p),"dual price");
            std::string extra;require(!(fields>>extra),"trailing certificate fields");
            long long upper=0,lower=0;
            for(int i=0;i<18;++i)upper+=(7+std::popcount(a[i]))*w[i];
            for(size_t j=18;j<w.size();++j){ require(w[j]>=0,"negative triple price");upper+=4*w[j];}
            bool impossible=false;
            for(int t:sizes) {
                const int count=profiles.at(id).first[t];
                if(!count)continue;
                if(options[t].empty()){impossible=true;break;}
                int minimum=1000000000;
                for(const auto& option:options[t]){
                    int c=0;for(int feature:option)c+=w[feature];
                    minimum=std::min(minimum,c);
                }
                lower+=count*minimum;
            }
            require(impossible || lower>upper,"certificate inequality failed");
            killed[kind]+=profiles.at(id).second;
        }
    }
    require(nA==12374 && !std::getline(certs,s),"catalog A length or extra certificates");
    std::cout<<nA<<" A graphs, "<<all_h<<" H graphs, "<<profiles.size()<<" H profiles: "
             <<killed[0]<<" uniform + "<<killed[1]<<" one-row + "<<killed[2]<<" joint = "
             <<killed[0]+killed[1]+killed[2]<<" exact exclusions\n";
}

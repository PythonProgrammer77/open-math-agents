// Independent verifier. Rebuild the triples and all relevant parallel classes.
// A proof node names an uncovered pair; replay explores every compatible class.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using PC=array<int,9>;
using Entries=vector<unsigned>;
static void need(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
struct Matrix {
    vector<vector<int>> cols,rows;
    vector<bool> used,live;
    Matrix(int n):cols(n),used(n,false){}
    int add(vector<int> x){
        int r=rows.size();for(int c:x){need(c>=0&&c<int(cols.size()),"bad column");cols[c].push_back(r);}
        rows.push_back(move(x));live.push_back(true);return r;
    }
    void select(int r,vector<int>& removed){
        for(int c:rows[r]){
            need(!used[c],"row intersects chosen class");used[c]=true;
            for(int j:cols[c])if(live[j]){live[j]=false;removed.push_back(j);}
        }
    }
    void restore(int r,const vector<int>& removed){
        for(int c:rows[r])used[c]=false;
        for(int j:removed)live[j]=true;
    }
    void replay(const Entries& tr,size_t& pos,size_t end,size_t marked){
        need(marked<cols.size(),"a cover satisfies this branch");need(pos<end,"missing branch");
        unsigned c=tr[pos++];need(c<cols.size()&&!used[c],"invalid pivot");
        for(int r:cols[c])if(live[r]){
            vector<int> removed;select(r,removed);replay(tr,pos,end,marked+rows[r].size());restore(r,removed);
        }
    }
};
struct Checker {
    vector<unsigned> triples;
    array<vector<int>,27> on;
    set<PC> collected;
    vector<PC> classes;
    vector<bool> live;
    uint64_t nodes=0;
    void complete(PC& choice,int n,unsigned remaining){
        if(!remaining){
            need(n==9,"class length");auto c=choice;sort(c.begin(),c.end());collected.insert(c);return;
        }
        if(n>=9)throw runtime_error("too many triples in a class");
        int p=31-countl_zero(remaining);
        for(int t:on[p])if((triples[t]&remaining)==triples[t]){
            choice[n]=t;complete(choice,n+1,remaining^triples[t]);
        }
    }
    void initialize(int state,const array<int,12>& rhs){
        for(int p=0;p<9;p++)triples.push_back(7u<<(3*p));
        int bno=0,bit=0;
        for(int a=0;a<9;a++)for(int b=a+1;b<9;b++)for(int c=b+1;c<9;c++){
            if((a/3+b/3+c/3)%3 || (a%3+b%3+c%3)%3)continue;
            int sy=1,sz=1;
            if(a!=0){sy=(state>>bit++&1)?-1:1;sz=(state>>bit++&1)?-1:1;}
            for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++){
                if((x+sy*y+sz*z-rhs[bno])%3)continue;
                triples.push_back((1u<<(a*3+x))|(1u<<(b*3+y))|(1u<<(c*3+z)));
            }
            ++bno;
        }
        need(bno==12&&bit==16&&triples.size()==117,"design size");
        for(int i=0;i<117;i++)for(int p=0;p<27;p++)if(triples[i]>>p&1)on[p].push_back(i);
        for(int a=0;a<27;a++)for(int b=a+1;b<27;b++){
            int n=0;for(int j:on[a])n+=(triples[j]>>b)&1;need(n==1,"Steiner axiom");
        }
    }
    void tail(const Entries& words,size_t pos,bool rebuild){
        need(pos<words.size(),"missing final tree");
        unsigned n=words[pos++];need(n>0&&n<=117&&words.size()>pos+n,"bad root list");
        set<int> roots(words.begin()+pos,words.begin()+pos+n);pos+=n;
        need(roots.size()==n&&*roots.rbegin()<117,"bad roots");
        if(rebuild){
            PC c{};
            for(int t:roots){c[0]=t;complete(c,1,((1u<<27)-1)^triples[t]);}
            classes.assign(collected.begin(),collected.end());live.assign(classes.size(),true);
        }
        int pid[117][117];for(auto& row:pid)fill(begin(row),end(row),-1);
        int k=0;
        for(int a=0;a<117;a++)for(int b=a+1;b<117;b++)if((roots.contains(a)||roots.contains(b))&&!(triples[a]&triples[b]))pid[a][b]=k++;
        Matrix m(k);
        for(size_t t=0;t<classes.size();t++)if(live[t]){
            const auto& c=classes[t];vector<int> row;
            for(int a=0;a<9;a++)for(int b=a+1;b<9;b++)if(pid[c[a]][c[b]]>=0)row.push_back(pid[c[a]][c[b]]);
            if(!row.empty())m.add(move(row));
        }
        nodes+=words.size()-pos;m.replay(words,pos,words.size(),0);
        need(pos==words.size(),"unused final alternatives");
    }
    void batches(const Entries& words){
        PC c{};complete(c,0,(1u<<27)-1);classes.assign(collected.begin(),collected.end());
        live.assign(classes.size(),true);size_t pos=0;
        while(pos<words.size()){
            unsigned root=words[pos++];if(root==65535){tail(words,pos,false);return;}
            need(root<117&&pos<words.size(),"bad deletion root");
            unsigned count=words[pos++];int id[117],k=0;
            for(int i=0;i<117;i++)id[i]=(triples[i]&triples[root])?-1:k++;
            need(k==80,"wrong residual size");
            Matrix m(k);vector<int> index(classes.size(),-1),drop;
            for(size_t j=0;j<classes.size();j++)if(live[j]&&binary_search(classes[j].begin(),classes[j].end(),int(root))){
                vector<int> row;for(int t:classes[j])if(unsigned(t)!=root)row.push_back(id[t]);
                index[j]=m.add(move(row));
            }
            for(unsigned i=0;i<max(1u,count);i++){
                int forced=-1;vector<int> removed;
                if(count){
                    need(pos<words.size(),"missing class id");unsigned z=words[pos++];
                    need(z<index.size()&&index[z]>=0,"invalid forced class");
                    drop.push_back(z);forced=index[z];m.select(forced,removed);
                }
                need(pos+2<=words.size(),"missing tree length");
                size_t len=words[pos]+(size_t(words[pos+1])<<16);pos+=2;size_t end=pos+len;
                need(end<=words.size()&&len>0,"truncated local proof");
                m.replay(words,pos,end,forced<0?0:8);
                need(pos==end,"unused local proof");nodes+=len;
                if(forced>=0)m.restore(forced,removed);
            }
            if(!count){need(pos==words.size(),"unused terminal proof");return;}
            for(int j:drop){need(live[j],"duplicate deletion");live[j]=false;}
        }
        throw runtime_error("no terminal contradiction");
    }
    Checker(int state,const array<int,12>& rhs,const filesystem::path& path){
        ifstream in(path,ios::binary);need(bool(in),"missing certificate");Entries words;
        for(int a=in.get();a!=EOF;a=in.get()){
            int b=in.get();need(b!=EOF,"incomplete tree word");words.push_back(a+(b<<8));
        }
        initialize(state,rhs);
        if(path.extension()==".prune")batches(words);else tail(words,0,true);
    }
};
int main(int argc,char** argv){
    if(argc!=5)return 2;
    ifstream in(argv[1]);int state,i=-1,start=stoi(argv[3]),stop=stoi(argv[4]),cnt=0;
    uint64_t nodes=0;
    while(in>>state){
        array<int,12> b;for(int& v:b)in>>v;++i;
        if(i<start)continue;
        if(i>=stop)break;
        auto s=(filesystem::path(argv[2])/to_string(i)).string();
        Checker checker(state,b,filesystem::exists(s+".tree")?s+".tree":s+".prune");
        nodes+=checker.nodes;cnt++;
    }
    need(cnt==stop-start,"input short");
    cout<<cnt<<" representative(s), "<<nodes<<" independently verified branching nodes"<<endl;
}

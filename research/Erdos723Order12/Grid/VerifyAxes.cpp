// Independent integer enumeration. Exact cover uses linked-column deletion and restoration.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Row=vector<int>;
using Array=array<int,4>;

struct Cover {
    struct Node {int left,right,up,down,col,id;};
    vector<Node> a;
    vector<int> count,path;
    function<void(const Row&)> visit;
    explicit Cover(int n):count(n+1) {
        for(int i=0;i<=n;i++)a.push_back({i-1,i+1,i,i,i,-1});
        a[0].left=n;a[n].right=0;
    }
    void add(const Row& cols,int id) {
        assert(!cols.empty());
        int first=a.size(),last=first;
        for(int col:cols) {
            int c=col+1,k=a.size(),up=a[c].up;
            assert(c>0 && c<int(count.size()));
            a.push_back({last,first,up,c,c,id});
            a[up].down=k;a[c].up=k;count[c]++;
            a[last].right=k;a[first].left=k;last=k;
        }
    }
    void hide(int c) {
        a[a[c].left].right=a[c].right;a[a[c].right].left=a[c].left;
        for(int i=a[c].down;i!=c;i=a[i].down) {
            for(int j=a[i].right;j!=i;j=a[j].right){
                a[a[j].down].up=a[j].up;a[a[j].up].down=a[j].down;count[a[j].col]--;
            }
        }
    }
    void restore(int c) {
        for(int i=a[c].up;i!=c;i=a[i].up) {
            for(int j=a[i].left;j!=i;j=a[j].left){
                a[a[j].down].up=j;a[a[j].up].down=j;count[a[j].col]++;
            }
        }
        a[a[c].left].right=c;a[a[c].right].left=c;
    }
    void run(){
        int c=a[0].right;
        if(c==0){visit(path);return;}
        for(int k=a[c].right;k;k=a[k].right)if(count[k]<=count[c])c=k;
        hide(c);
        for(int r=a[c].down;r!=c;r=a[r].down){
            path.push_back(a[r].id);
            for(int j=a[r].right;j!=r;j=a[j].right)hide(a[j].col);
            run();
            for(int j=a[r].left;j!=r;j=a[j].left)restore(a[j].col);
            path.pop_back();
        }
        restore(c);
    }
};

int opp(int i){
    static array<int,10> v{9,2,1,6,8,7,3,5,4,0};
    return v.at(i);
}
int at(int axis,int label){
    if(axis==0)return label+2;
    if(axis==1)return 12+opp(label)+2;
    if(axis==2)return (label+2)*12;
    return (opp(label)+2)*12+1;
}

map<array<int,3>,int> outcomes;
int total,extensions;
void geometry(const vector<Array>& tuples) {
    assert(tuples.size()==90);
    vector<Row> lines{{0,13},{1,12}};
    for(int r=0;r<2;r++)for(int c=0;c<2;c++)for(int x=0;x<10;x++)
        lines.push_back({12*r+c,at(1-r,x),at(3-c,opp(x))});
    for(auto t:tuples)lines.push_back({at(0,t[0]),at(1,t[1]),at(2,t[2]),at(3,t[3])});
    assert(lines.size()==132);
    map<int,int> full,interior;
    for(int k=0;k<144;k++)if(k/12<2 || k%12<2){
        full.emplace(k,full.size());
        if(k/12!=2 && k%12!=2)interior.emplace(k,interior.size());
    }
    assert(full.size()==44 && interior.size()==40);
    vector<Row> classes;
    Cover atInfinity(full.size());
    for(int i=0;i<132;i++){
        Row ids;
        for(int k:lines[i])ids.push_back(full.at(k));
        atInfinity.add(ids,i);
    }
    atInfinity.visit=[&](const Row& group){assert(group.size()==12);classes.push_back(group);};
    atInfinity.run();
    int resolutionCount=0,cellCount=0;
    Cover resolve(132);
    for(size_t i=0;i<classes.size();i++)resolve.add(classes[i],i);
    resolve.visit=[&](const Row& selected){
        assert(selected.size()==11);
        resolutionCount++;
        Cover singleCell(51);
        for(int color=0;color<11;color++)for(int i:classes[selected[color]]) {
            Row ids{40+color};
            for(int k:lines[i])if(interior.count(k))ids.push_back(interior.at(k));
            if(ids.size()==1+lines[i].size())singleCell.add(ids,i);
        }
        singleCell.visit=[&](const Row& sol){assert(sol.size()==11);cellCount++;};
        singleCell.run();
    };
    resolve.run();extensions+=cellCount;
    outcomes[{int(classes.size()),resolutionCount,cellCount}]++;
}

int main(){
    using Pair=array<int,4>;
    map<Pair,int> ids;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int x=0;x<10;x++)for(int y=0;y<10;y++)
        if(y!=opp(x))ids.emplace(Pair{i,j,x,y},ids.size());
    assert(ids.size()==540);
    const Array special{1,1,1,0};
    set<Pair> reserved;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)reserved.insert({i,j,special[i],special[j]});
    vector<Array> rows;
    Cover trace(540);
    for(int n=0;n<10000;n++){
        int k=n,a=0,b=0;Array row{};
        for(int& t:row){t=k%10;k/=10;a+=t/3%3;b+=t%3;}
        if(a%3 || b%3)continue;
        Row items;bool ok=true;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            Pair p{i,j,row[i],row[j]};
            if(!ids.count(p) || (reserved.count(p) && row!=special))ok=false;
            else items.push_back(ids.at(p));
        }
        if(ok){trace.add(items,rows.size());rows.push_back(row);}
    }
    trace.visit=[&](const Row& solution){
        vector<Array> chosen;
        for(int i:solution)chosen.push_back(rows[i]);
        geometry(chosen);total++;
    };
    trace.run();
    for(auto [s,n]:outcomes)cout<<s[0]<<" pencils, "<<s[1]<<" resolutions, "<<s[2]<<" completions of one cell: "<<n<<" boundaries\n";
    assert(total==48 && extensions==0);
    cout<<"verified "<<total<<" boundaries\n";
}

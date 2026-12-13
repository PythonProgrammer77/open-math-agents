// Couple the twelve private classes of the quartet by a fractional matching
// on its six edge-score variables. Every displayed bound is exact rational arithmetic.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using L=long long;using Four=array<int,4>;using Six=array<int,6>;
const Six mask={3,5,9,6,10,12};constexpr L D=5354228880LL, none=-1000*D;
int edge(int i,int j){return find(mask.begin(),mask.end(),(1<<i)|(1<<j))-mask.begin();}
struct Rule{int node,left,right,missing;array<L,25> loss{};};
struct Piece{int vertices;vector<pair<int,int>> coefficients;};
vector<Piece> duals(const vector<Rule>&rules){
 int idx[6][6];for(auto&r:idx)fill(r,r+6,-1);vector<Piece> pieces;
 for(int t=0;t<12;++t){int a=rules[t].left,b=rules[t].right;idx[a][b]=idx[b][a]=t;pieces.push_back({(1<<a)|(1<<b),{{t,2}}});}
 for(unsigned s=0;s<64;++s)if(popcount(s)==3 || popcount(s)==5){
  vector<int> v;for(int j=0;j<6;++j)if(s>>j&1)v.push_back(j);
  do{if(v[1]>v.back())continue;vector<pair<int,int>> cs;for(int k=0;k<int(v.size());++k){int t=idx[v[k]][v[(k+1)%v.size()]];if(t<0)break;cs.emplace_back(t,1);}if(cs.size()==v.size())pieces.push_back({int(s),cs});}while(next_permutation(v.begin()+1,v.end()));
 }
 vector<Piece> result;
 auto pack=[&](auto&&self,int k,int used,vector<pair<int,int>> terms)->void{
  if(!terms.empty())result.push_back({used,terms});
  for(int i=k;i<int(pieces.size());++i)if(!(used & pieces[i].vertices)){auto cs=terms;cs.insert(cs.end(),pieces[i].coefficients.begin(),pieces[i].coefficients.end());self(self,i+1,used|pieces[i].vertices,cs);}
 };pack(pack,0,0,{});return result;
}
struct Sym{Four p;Six e;};
#include <memory>
#include <bitset>
#include <cstdlib>
#include "private_joint.h"
int main(int argc,char**argv){if(argc!=7 && argc!=10)return 2;unique_ptr<JointRoles> builder;ofstream joint_out;
 if(argc==10){builder=make_unique<JointRoles>(argv[7],argv[8]);joint_out.open(argv[9]);joint_out<<"frame prior population scalar_excluded joint_excluded distinct_loss_profiles\n";}ifstream fs(argv[1]),ls(argv[2]),hs(argv[3]),ts(argv[4]),ps(argv[5]);ofstream out(argv[6]);string line;getline(ls,line);getline(hs,line);getline(ts,line);getline(ps,line);
 L marginal[14][5][5],bounds[18][4][36][36];for(auto&r:marginal)for(auto&a:r)fill(a,a+5,none);for(auto&p:bounds)for(auto&q:p)for(auto&r:q)fill(r,r+36,none);
 int n,a,b,h;while(ls>>n>>a>>b>>h)marginal[n][a][b]=marginal[n][b][a]=max(marginal[n][a][b],(2*n-19)*(D/h));
 set<array<int,3>> extreme;array<int,3> f{};int t;L freq;while(hs>>a>>t){f[0]=4*a+t;for(int i=1;i<3;++i){hs>>a>>t;f[i]=4*a+t;}hs>>freq;sort(f.begin(),f.end());extreme.insert(f);}
 map<pair<Four,Six>,L> quad;while(getline(ts,line)){Four q;Six c;L m,l;istringstream in(line);for(int&v:q)in>>v;for(int&v:c)in>>v;in>>m>>l;assert(in);quad[{q,c}]=l;}
 int p,s,u,v;L hi,bound;while(ps>>p>>s>>u>>a>>v>>b>>hi>>bound){assert(bound<=hi);int x=4*u+a-1,y=4*v+b-1;bounds[p][s][x][y]=bounds[p][s][y][x]=hi-bound;}
 vector<Sym> actions;Four perm={0,1,2,3};do{Six ep{};for(int i=0;i<4;++i)for(int j=i+1;j<4;++j)ep[edge(i,j)]=edge(perm[i],perm[j]);actions.push_back({perm,ep});}while(next_permutation(perm.begin(),perm.end()));
 map<pair<Four,Six>,bitset<625>> members;L overlaps[3][4]{};bool join_ids=getenv("RAMSEY_OVERLAP_INPUT")!=nullptr;
 if(join_ids){ifstream stream(getenv("RAMSEY_OVERLAP_INPUT"));assert(stream);Four roots;Six edges;int d,cnt=0;while(stream>>roots[0]>>roots[1]>>roots[2]>>roots[3]){for(auto&v:edges)stream>>v;stream>>d;auto& row=members[{roots,edges}];assert(!row.test(d));row.set(d);++cnt;}assert(cnt==1427874);}
 int id=0,affected=0;L start=0,improved=0,removed=0,singles=0,joint_total=0,joint_frames=0,profile_count=0;Four T,degree{};Six c;
 out<<"frame bad surviving previous improved_ub\n";
 while(fs>>T[0]>>T[1]>>T[2]>>T[3]){for(int&v:c)fs>>v;++id;Four bottom{},top{};vector<Rule> rules;array<L,6>w{};L upper=0;
  for(int j=0;j<4;++j){int z=0,floor=0,ceil=24;for(int i=0;i<4;++i)if(i!=j){int n=c[edge(i,j)];f[z++]=4*n+T[i]-1;floor+=n-T[i];ceil=min(ceil,18+n);
    array<int,2> other{};int k=0;for(int h=0;h<4;++h)if(h!=i && h!=j)other[k++]=h;auto [l,r]=other;
    int left=edge(j,l),right=edge(j,r);int x=4*(c[left]-1-T[r])+T[r]-1,y=4*(c[right]-1-T[l])+T[l]-1;Rule rule{j,left,right,i,{}};
    assert(x>=0 && x<36 && y>=0 && y<36);for(int d=18;d<=24;++d){int pp=d-1-n;if(pp<15 || pp>17)continue;rule.loss[d]=bounds[pp][T[i]-1][x][y];}rules.push_back(rule);
   }sort(f.begin(),f.end());if(ceil==24 && !extreme.count(f))ceil=23;bottom[j]=max(18,floor);top[j]=ceil;}
  for(int k=0;k<6;++k){int q[2],z=0;for(int i=0;i<4;++i)if(!(mask[k]>>i&1))q[z++]=T[i];w[k]=marginal[c[k]][q[0]][q[1]];upper+=w[k];}
  L masked=quad.count({T,c})?quad[{T,c}]:upper;vector<Four> st;for(auto&op:actions){bool good=true;for(int i=0;i<4;++i)good&=T[i]==T[op.p[i]];for(int k=0;k<6;++k)good&=c[k]==c[op.e[k]];if(good)st.push_back(op.p);}
  unique_ptr<JointSix> model;int joint_bad=0;if(builder){model=make_unique<JointSix>(JointSix{builder->frame(T,c),w,rules,{}});assert(model->solve({})==masked);}
  static const vector<Piece> dual=duals(rules);vector<int> alive;
  for(int k=0;k<12;++k){bool some=false;for(int d=bottom[rules[k].node];d<=top[rules[k].node];++d)some|=rules[k].loss[d]>0;if(some)alive.push_back(k);}
  vector<Piece> choices;for(auto item:dual){bool relevant=true;for(auto [k,mult]:item.coefficients)if(find(alive.begin(),alive.end(),k)==alive.end()){relevant=false;break;}if(relevant)choices.push_back(item);}
  bool adjacent=false;int heavy=0;for(int a=0;a<6;++a)if(c[a]>=10){++heavy;for(int b=0;b<a;++b)if(c[b]>=10 && (mask[a]&mask[b]))adjacent=true;}
  bool opposite=!adjacent && heavy==2 && *max_element(c.begin(),c.end())>=12;auto member=members.find({T,c});
  int cap=43;for(int n:T)cap-=n;for(int n:c)cap+=n;int total=0,bad=0,tight=0;
  auto visit=[&](auto&&self,int j,int sum,int sq,int nfull)->void{
    if(j<4){for(degree[j]=bottom[j];degree[j]<=top[j] && sum+degree[j]<=cap;++degree[j]){int d=degree[j];if(nfull && d==24)continue;self(self,j+1,sum+d,sq+(d-21)*(d-21),nfull+(d==24));}return;}
    for(auto&q:st)if(Four{degree[q[0]],degree[q[1]],degree[q[2]],degree[q[3]]}<degree)return;
    int S=sq+(sq%2==0);if(masked*(5719+S)<6LL*S*D)return;++total;
    int category=adjacent?0:3;
    if(join_ids && opposite && *min_element(degree.begin(),degree.end())>=19 && *max_element(degree.begin(),degree.end())<=23){int code=0;for(int d:degree)code=5*code+d-19;category=member!=members.end() && member->second.test(code)?1:2;}
    ++overlaps[0][category];
    array<L,12> dx{};L largest=0,twoloss=0;for(int k:alive){dx[k]=rules[k].loss[degree[rules[k].node]];if(dx[k]<0)dx[k]=0;largest=max(largest,dx[k]);}
    if(!largest){++overlaps[1][category];++overlaps[2][category];return;}
    for(auto&part:choices){L score=0;for(auto [k,mult]:part.coefficients)score+=mult*dx[k];twoloss=max(twoloss,score);}
    if(model){L exact=model->solve(dx);assert(exact<=masked && 2*exact<=2*upper-twoloss);if(exact*(5719+S)<6LL*S*D)++joint_bad;else ++overlaps[2][category];}
    if(2*upper-twoloss<2*masked)++tight;
    if((2*upper-twoloss)*(5719+S)<12LL*S*D){++bad;singles+=(upper-largest)*(5719+S)<6LL*S*D;}else ++overlaps[1][category];
  };visit(visit,0,0,0,0);start+=total;removed+=bad;improved+=tight;if(bad)++affected;
  if(model){assert(joint_bad>=bad);joint_total+=joint_bad;joint_frames+=joint_bad>0;profile_count+=model->cache.size();if(joint_bad)joint_out<<id<<' '<<masked<<' '<<total<<' '<<bad<<' '<<joint_bad<<' '<<model->cache.size()<<'\n';}
  if(tight)out<<id<<' '<<bad<<' '<<total-bad<<' '<<total<<' '<<tight<<'\n';
 }
 assert(id==34926 && start==7734903);cout<<"input "<<start<<" sharper upper score "<<improved<<" eliminated "<<removed<<" on "<<affected<<" frames; single pair sufficient "<<singles<<" remaining "<<start-removed<<'\n';
 if(builder)cout<<"joint finite link-score optimum: excluded "<<joint_total<<" in "<<joint_frames<<" frames; additional over fractional cuts "<<joint_total-removed<<"; remaining "<<start-joint_total<<"; distinct frame and loss profiles "<<profile_count<<'\n';
 if(join_ids){cout<<"same-root overlaps: adjacent, opposite joined, opposite raw only, neither\n";for(auto&row:overlaps){for(auto n:row)cout<<n<<' ';cout<<'\n';}}

}

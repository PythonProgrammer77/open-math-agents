#pragma once
// Optimize six discrete link scores for each possible four-label demand.
// All pair caps refer to the same six variables. The returned optimum is an
// upper bound for a graph until concrete shared embeddings exist everywhere.
struct JointRoles {
    map<Four,vector<Six>> loads;
    map<array<int,4>,vector<L>> allowed;
    JointRoles(const char* vectors_path,const char* capacities_path){
        ifstream vs(vectors_path),cs(capacities_path);Four t;Six v;string line;getline(cs,line);
        while(vs>>t[0]>>t[1]>>t[2]>>t[3]){for(auto& k:v)vs>>k;loads[t].push_back(v);}
        int n,a,b,h,min_k,max_k;while(cs>>n>>a>>b>>h>>min_k>>max_k){assert(D%h==0);for(int k=0;k<=max_k;++k)allowed[{n,a,b,k}].push_back((2*n-19)*(D/h));}
        for(auto&[key,d]:allowed){sort(d.rbegin(),d.rend());d.erase(unique(d.begin(),d.end()),d.end());}
    }
    vector<array<vector<L>,6>> frame(const Four&t,const Six&c) const {
        vector<array<vector<L>,6>> out;for(const auto&needs:loads.at(t)){array<vector<L>,6> ds;bool ok=true;
            for(int k=0;k<6;++k){vector<int> r;for(int i=0;i<4;++i)if(!(mask[k]>>i&1))r.push_back(t[i]-1);sort(r.begin(),r.end());
                auto i=allowed.find({c[k],r[0],r[1],needs[5-k]});if(i==allowed.end()){ok=false;break;}ds[k]=i->second;}
            if(ok)out.push_back(ds);
        }return out;
    }
};
struct JointSix {
    vector<array<vector<L>,6>> forms;array<L,6> w;vector<Rule> rules;
    map<array<L,12>,L> cache;
    L solve(const array<L,12>&loss){
        auto it=cache.find(loss);if(it!=cache.end())return it->second;
        L cap[6][6];Six order={0,1,2,3,4,5},active{};
        for(auto&row:cap)fill(row,row+6,100*D);
        for(int k=0;k<12;++k)if(loss[k]>0){auto a=rules[k].left,b=rules[k].right;cap[a][b]=cap[b][a]=w[a]+w[b]-loss[k];++active[a];++active[b];}
        sort(order.begin(),order.end(),[&](int a,int b){return active[a]>active[b];});L best=none;
        for(auto& ds:forms){array<L,6> lim;lim.fill(100*D);
            auto dfs=[&](auto&& self,int j,L sofar,const array<L,6>&bounds)->void{
                L hi=sofar;array<L,6> tops{};
                for(int i=j;i<6;++i){auto e=order[i];auto f=lower_bound(ds[e].begin(),ds[e].end(),bounds[e],greater<L>());if(f==ds[e].end())return;hi+=tops[e]=*f;}
                if(hi<=best)return;bool possible=true;for(int i=j;i<6;++i)for(int k=i+1;k<6;++k)if(tops[order[i]]+tops[order[k]]>cap[order[i]][order[k]])possible=false;
                if(possible){best=hi;return;}assert(j+1<6);int e=order[j];
                for(auto val:ds[e]){if(val>bounds[e])continue;if(hi-tops[e]+val<=best)break;auto lim=bounds;
                    for(int k=j+1;k<6;++k){auto v=order[k];lim[v]=min(lim[v],cap[e][v]-val);}self(self,j+1,sofar+val,lim);}
            };dfs(dfs,0,0,lim);
        }return cache[loss]=best;
    }
};

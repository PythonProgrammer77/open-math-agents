// Reproduce any archived branching tree from the compact list of marked blocks.
#define main filtered_search_main
#include "FastZero.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=7)return 2;
    ifstream in(argv[1]),manifest(argv[3]);Allowed filter(argv[2]);
    int first=stoi(argv[5]),last=stoi(argv[6]);
    filesystem::create_directories(argv[4]);string row;uint64_t rebuilt=0;
    for(int j=0;j<last;j++){
        if(!getline(in,row))throw runtime_error("truncated design list");
        int i,n,nodes;manifest>>i>>n;
        if(i!=j||n<0||n>127)throw runtime_error("bad manifest entry");
        Trace roots(n);for(auto& b:roots)manifest>>b;manifest>>nodes;
        if(!manifest)throw runtime_error("truncated manifest");
        if(j<first)continue;
        if(n==0){if(j!=63426||nodes)throw runtime_error("unexpected exceptional system");continue;}
        istringstream f(row);int x;for(int k=0;k<5;k++)f>>x;
        array<uint32_t,127>b;for(auto& v:b)f>>v;
        if(!f)throw runtime_error("truncated input line");
        RootPencils r(filter,b);auto dest=filesystem::path(argv[4])/(to_string(i)+".tree");
        if(!r.exclude(roots,nodes,dest))throw runtime_error("certificate could not be reproduced");
        if(filesystem::file_size(dest)!=2ull*(1+roots.size()+nodes))throw runtime_error("wrong proof size");
        rebuilt+=nodes;
    }
    cout<<"reconstructed "<<rebuilt<<" proof nodes"<<endl;
}

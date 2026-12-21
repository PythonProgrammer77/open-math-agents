// Independent replay of conditional one-block resolutions. Columns use the actual block IDs.
#define main ordinary_replay_main
#include "VerifySupport.cpp"
#undef main
unsigned read16(istream& in){int a=in.get(),b=in.get();need(a>=0&&b>=0,"truncated deletion tree");return a+256*b;}
int main(int argc,char** argv){
    if(argc!=5&&argc!=6)return 2;
    ifstream masks(argv[1]);string line;
    for(int i=0;i<=stoi(argv[2]);i++)need(bool(getline(masks,line)),"bad system ID");
    istringstream fields(line);int ignored;for(int i=0;i<metadataCount;i++)fields>>ignored;
    Input d;for(auto& b:d.block)fields>>b;
    for(unsigned p=0;p<pointCount;p++)for(unsigned b=0;b<blockCount;b++)if(d.block[b]>>p&1)d.on[p].push_back(b);
    Row buf;d.enumerate((1u<<pointCount)-1,buf);
    vector<Row> all(d.pencils.begin(),d.pencils.end());vector<char> alive(all.size(),1);
    if(argc==6){
        ifstream initial(argv[5],ios::binary);vector<char> admitted((istreambuf_iterator<char>(initial)),{});
        need(admitted.size()==alive.size(),"wrong initial mask");alive=move(admitted);
    }
    ifstream cert(argv[3],ios::binary);need(bool(cert),"missing deletion file");
    uint64_t nodes=0;int batches=0,removed=0;
    while(cert.peek()!=EOF){
        unsigned root=read16(cert),n=read16(cert);need(root<blockCount&&n>0,"invalid deletion batch");
        Replay r;r.columns.resize(blockCount);vector<unsigned> projected(all.size(),~0u),discard;
        for(unsigned j=0;j<all.size();j++)if(alive[j]&&binary_search(all[j].begin(),all[j].end(),root)){
            Row v;for(unsigned z:all[j])if(z!=root)v.push_back(z);
            projected[j]=r.rows.size();for(unsigned a:v)r.columns[a].push_back(r.rows.size());
            r.rows.push_back(move(v));
        }
        for(unsigned i=0;i<n;i++){
            unsigned id=read16(cert),len=read16(cert);len+=65536*read16(cert);
            need(id<all.size()&&projected[id]!=~0u,"invalid forced candidate");
            r.words.clear();r.pos=0;for(unsigned h=0;h<len;h++)r.words.push_back(read16(cert));
            r.used.assign(blockCount,false);for(unsigned z=0;z<blockCount;z++)if(d.block[z]&d.block[root])r.used[z]=true;
            for(unsigned z:r.rows[projected[id]])r.used[z]=true;
            r.forbidden.assign(r.rows.size(),false);
            for(unsigned z=0;z<blockCount;z++)if(r.used[z])for(auto j:r.columns[z])r.forbidden[j]=true;
            r.check(count(r.used.begin(),r.used.end(),true));need(r.pos==len,"trailing pivots");
            nodes+=len;discard.push_back(id);
        }
        for(auto j:discard){need(alive[j],"duplicate deletion");alive[j]=false;removed++;}batches++;
    }
    ifstream chk(argv[4],ios::binary);vector<char> result((istreambuf_iterator<char>(chk)),{});
    need(alive==result,"invalid surviving mask");
    cout<<batches<<" batches, "<<removed<<" deletions, "<<nodes<<" independently replayed nodes\n";
}

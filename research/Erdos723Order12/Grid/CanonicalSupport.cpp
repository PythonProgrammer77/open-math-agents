// Encode 30-point block systems as uncolored incidence graphs for nauty labelg.
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
int main(int argc, char** argv) {
    int points = argc == 2 ? stoi(argv[1]) : 30;
    if(points!=30 && points!=31) return 2;
    int blockCount = points + 97;
    int metadata = points==30 ? 5 : 2;
    int vertices = points + blockCount;
    string line;
    while (getline(cin,line)) {
        istringstream input(line); int field;
        for(int i=0;i<metadata;i++) if(!(input>>field)) return 2;
        vector<uint32_t> blocks(blockCount);
        for(auto& block:blocks) if(!(input>>block)) return 2;
        string result="~";
        for(int shift : {12,6,0}) result+=char(63+((vertices>>shift)&63));
        int bits=0,value=0;
        for(int v=1;v<vertices;v++)for(int u=0;u<v;u++){
            bool edge=u<points && v>=points && ((blocks[v-points]>>u)&1);
            value=2*value+edge;
            if(++bits==6){result+=char(63+value);bits=0;value=0;}
        }
        if(bits)result+=char(63+(value<<(6-bits)));
        cout<<result<<'\n';
    }
}

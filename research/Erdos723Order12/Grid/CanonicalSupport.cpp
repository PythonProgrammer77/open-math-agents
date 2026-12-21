// Encode 30-point block systems as uncolored incidence graphs for nauty labelg.
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
int main() {
    string line;
    while (getline(cin,line)) {
        istringstream input(line); int field;
        for(int i=0;i<5;i++) if(!(input>>field)) return 2;
        vector<uint32_t> blocks(127);
        for(auto& block:blocks) if(!(input>>block)) return 2;
        string result="~?A\\";
        int bits=0,value=0;
        for(int v=1;v<157;v++)for(int u=0;u<v;u++){
            bool edge=u<30 && v>=30 && ((blocks[v-30]>>u)&1);
            value=2*value+edge;
            if(++bits==6){result+=char(63+value);bits=0;value=0;}
        }
        if(bits)result+=char(63+(value<<(6-bits)));
        cout<<result<<'\n';
    }
}

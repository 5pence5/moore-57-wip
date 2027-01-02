#include "pr.hpp"
// pairs "target seed" from stdin -> certificates, trying growing limits
void dump(const Cert&c,string&o){o+="["+to_string(c.kind)+",[";for(size_t i=0;i<c.d.size();i++)o+=(i?",":"")+to_string(c.d[i]);o+="],[";for(size_t i=0;i<c.ch.size();i++){if(i)o+=",";dump(c.ch[i],o);}o+="]]";}
int main(){vector<pair<string,string>>P;string a,b;while(cin>>a>>b)P.push_back({a,b});int C_[][3]={{1,2000,3},{2,2000,3},{3,4000,3},{20,400,1},{20,2000,1},{20,2000,2},{6,6000,4},{20,20000,1},{10,30000,3},{20,20000,2},{14,60000,2},{40,20000,1},{8,60000,4}};
 #pragma omp parallel for schedule(dynamic) num_threads(2)
 for(size_t i=0;i<P.size();i++){string o;for(auto&c:C_){Prover p;p.add(rd(P[i].first));p.lim=c[1];p.width=c[2];Cert C;if(p.prove(seed(rd(P[i].second)),c[0],C)){o=P[i].first+" "+P[i].second+" ";dump(C,o);break;}}
  #pragma omp critical
  {if(o.empty())fprintf(stderr,"FAIL %s %s\n",P[i].first.c_str(),P[i].second.c_str());else puts(o.c_str());}}}

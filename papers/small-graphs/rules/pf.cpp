#include "pr.hpp"
// pf depth lim width targets... : seeds from stdin in order; greedy chain; prints target seed cert(json)
void dump(const Cert&c){printf("[%d,[",c.kind);for(size_t i=0;i<c.d.size();i++)printf("%s%d",i?",":"",c.d[i]);printf("],[");for(size_t i=0;i<c.ch.size();i++){if(i)printf(",");dump(c.ch[i]);}printf("]]");}
int main(int c,char**v){int D=atoi(v[1]);long lim=atol(v[2]);int w=atoi(v[3]);vector<string>S,T;string l;while(cin>>l)S.push_back(l);for(int i=4;i<c;i++)T.push_back(v[i]);vector<char>ok(T.size());
 for(bool any=true;any;){any=false;for(int d=1;d<=D&&!any;d++)for(size_t i=0;i<T.size()&&!any;i++)if(!ok[i]){int b=1e9;Cert B;string bs;
  #pragma omp parallel for schedule(dynamic)
  for(size_t j=0;j<S.size();j++){Prover P;P.add(rd(T[i]));P.lim=lim;P.width=w;Cert C;if(P.prove(seed(rd(S[j])),d,C)){int q=leaves(C);
   #pragma omp critical
   if(q<b||(q==b&&S[j]<bs))b=q,B=C,bs=S[j];}}
  if(b<1e9){printf("%s %s ",T[i].c_str(),bs.c_str());dump(B);puts("");fprintf(stderr,"%s <= %s d%d %d\n",T[i].c_str(),bs.c_str(),d,b);ok[i]=1;S.push_back(T[i]);any=true;}}}
 for(size_t i=0;i<T.size();i++)if(!ok[i])fprintf(stderr,"OPEN %s\n",T[i].c_str());}

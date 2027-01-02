#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u;
int m,r,R; vector<vector<int>> P; int mul[6][6],inv_[6];
struct S{ vector<vector<pair<int,int>>> a; int n()const{return a.size();} };
string ps(int p){string s="[";for(int i=0;i<r;i++){if(i)s+=",";s+=to_string(P[p][i]);}return s+"]";}
template<class T> string ls(const vector<T>&v){string s="[";for(size_t i=0;i<v.size();i++){if(i)s+=",";s+=to_string(v[i]);}return s+"]";}
string lc(const vector<string>&v){string s="[";for(size_t i=0;i<v.size();i++){if(i)s+=",";s+=v[i];}return s+"]";}
void init(){ vector<int>p(r);iota(p.begin(),p.end(),0);do P.push_back(p);while(next_permutation(p.begin(),p.end()));R=P.size();
 for(int a=0;a<R;a++)for(int b=0;b<R;b++){vector<int>c(r);for(int i=0;i<r;i++)c[i]=P[b][P[a][i]];mul[a][b]=find(P.begin(),P.end(),c)-P.begin();}
 for(int a=0;a<R;a++)for(int b=0;b<R;b++)if(!mul[a][b])inv_[a]=b;}
bool adj(const S&s,int a,int b){for(auto&e:s.a[a])if(e.first==b)return true;return false;}
S add(const S&s,int a,int b,int g){S t=s;t.a[a].push_back({b,g});t.a[b].push_back({a,inv_[g]});return t;}
S addn(const S&s,int a){S t=s;t.a.push_back({});int b=t.n()-1;t.a[a].push_back({b,0});t.a[b].push_back({a,0});return t;}
// shortest path a->b, empty if longer than L
vector<int> path(const S&s,int a,int b,int L){vector<int>pr(s.n(),-2);pr[a]=-1;vector<int>f{a};for(int d=0;d<L;d++){vector<int>g;for(int x:f)for(auto&e:s.a[x])if(pr[e.first]==-2){pr[e.first]=x;g.push_back(e.first);}f=g;} if(pr[b]==-2)return{};vector<int>o;for(int x=b;x!=-1;x=pr[x])o.push_back(x);reverse(o.begin(),o.end());return o;}
struct WK{vector<int>w;int g;};
vector<WK> walks(const S&s,int x){vector<WK>c{{{x},0}};for(int d=0;d<m;d++){vector<WK>n;for(auto&q:c)for(auto&e:s.a[q.w[d]]){if(d&&e.first==q.w[d-1])continue;WK t=q;t.w.push_back(e.first);t.g=mul[q.g][e.second];n.push_back(t);}c=n;}return c;}
// conflict near a
bool two(const S&s,int a,string&out){ // conflict must use new edge at a; roots within m
  vector<int>f{a};set<int>all{a};for(int d=0;d<m;d++){vector<int>g;for(int x:f)for(auto&e:s.a[x])if(all.insert(e.first).second)g.push_back(e.first);f=g;}
  for(int x:all){auto c=walks(s,x);for(size_t i=0;i<c.size();i++)for(size_t j=0;j<i;j++)if(c[i].w[m]==c[j].w[m])for(int h=0;h<r;h++)if(P[c[i].g][h]==P[c[j].g][h]){out=".two "+to_string(h)+" "+ls(c[i].w)+" "+ls(c[j].w);return true;}}
  return false;}
u mix(u x){x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;x*=0xBF58476D1CE4E5B9ULL;x^=x>>32;return x;}
u hsh(const S&s){int N=s.n()*r;vector<u>c(N),e(N);for(int i=0;i<N;i++)c[i]=mix(s.a[i/r].size()+7);for(int it=0;it<8;it++){for(int v=0;v<s.n();v++)for(int i=0;i<r;i++){u t=0;for(auto&q:s.a[v])t+=mix(c[q.first*r+P[q.second][i]]);u f=0;for(int k=0;k<r;k++)if(k!=i)f+=mix(c[v*r+k]^0x55);e[v*r+i]=mix(c[v*r+i]*3+mix(t)+mix(f)*5);}c.swap(e);}u z=0;for(u x:c)z+=mix(x);return mix(z+N);}
// embedding of K into T (iso): sg node map, gg gauge perm index: sheet i of a -> P[gg[a]][i] of sg[a]
bool emb(const S&K,const S&T,vector<int>&sg,vector<int>&gg){
  vector<pair<int,int>>ed;{vector<int>seen(K.n(),0),q{0};seen[0]=1;for(size_t i=0;i<q.size();i++)for(size_t p=0;p<K.a[q[i]].size();p++){ed.push_back({q[i],(int)p});int b=K.a[q[i]][p].first;if(!seen[b]){seen[b]=1;q.push_back(b);}}}
  vector<int>used(T.n(),0);sg.assign(K.n(),-1);gg.assign(K.n(),0);
  function<bool(size_t)>rec=[&](size_t i)->bool{ if(i==ed.size())return true;auto[a,p]=ed[i];auto[b,h]=K.a[a][p];
    for(auto&e:T.a[sg[a]]){ // a->b sheet x->h(x). image: ga(x) -> e(ga(x)) = gb(h(x)) => gb = h^-1 ga e
      int gb=mul[mul[inv_[h]][gg[a]]][e.second]; if(sg[b]>=0){ if(sg[b]==e.first) return gg[b]==gb&&rec(i+1); continue; }
      if(used[e.first]||T.a[e.first].size()!=K.a[b].size())continue; sg[b]=e.first;gg[b]=gb;used[e.first]=1; if(rec(i+1))return true; sg[b]=-1;used[e.first]=0;}
    return false;};
  for(int v=0;v<T.n();v++)if(T.a[v].size()==K.a[0].size())for(int g=0;g<R;g++){sg[0]=v;gg[0]=g;used[v]=1;if(rec(0))return true;used[v]=0;sg.assign(K.n(),-1);fill(used.begin(),used.end(),0);}
  return false;}
vector<S> sv;vector<u> hv;vector<string> ct;vector<int> fins; long nodes=0;
struct Leaf{S s;};
// walk exploration: returns count of surviving leaves, optionally building cert with callback
bool over;size_t best;
string ex(const S&s,int d,int pr,int at,int sh,int z,int j,vector<S>*lv,function<string(const S&)>*cb){
  if(over)return ""; if(d==0){ if(at!=z||sh!=j)return ".stop"; if(cb)return (*cb)(s); lv->push_back(s); if(lv->size()>=best)over=true; return "";}
  vector<string>a,b; for(auto&e:s.a[at])if(e.first!=pr)a.push_back(ex(s,d-1,at,e.first,P[e.second][sh],z,j,lv,cb));
  string nw=".stop"; if(s.a[at].size()<3){
    for(int y=0;y<s.n();y++)if(y!=at&&s.a[y].size()<3&&!adj(s,at,y)){ if(over)return""; if(d==1&&y!=z){b.push_back("(.split "+lc(vector<string>(R,".stop"))+")");continue;}
      auto q=path(s,at,y,2*m-3); if(q.size()){b.push_back("(.near "+ls(q)+")");continue;}
      vector<string>c; for(int g=0;g<R;g++){ if(d==1&&P[g][sh]!=j){c.push_back(".stop");continue;} S t=add(s,at,y,g);string o; if(two(t,at,o))c.push_back("("+o+")"); else c.push_back(ex(t,d-1,at,y,P[g][sh],z,j,lv,cb));}
      b.push_back("(.split "+lc(c)+")"); }
    if(d>1){S t=addn(s,at); nw=ex(t,d-1,at,s.n(),sh,z,j,lv,cb);}
  }
  return "(.step "+lc(a)+" "+lc(b)+" "+nw+")"; }
int solve(const S&s);
string rff(const S&t){ int k=-1;u h=hsh(t);vector<int>sg,gg; for(size_t i=0;i<sv.size();i++)if(hv[i]==h&&sv[i].n()==t.n()&&emb(sv[i],t,sg,gg)){k=i;break;}
  if(k<0){k=solve(t); bool o=emb(sv[k],t,sg,gg);assert(o);} vector<string>g;for(int x:gg)g.push_back(ps(x)); return "(.go "+to_string(k)+" "+ls(sg)+" "+lc(g)+")";}
int solve(const S&s){ nodes++; if(nodes>3000){printf("too many\n");exit(1);}
  // choose walk
  size_t bb=1e9;WK bw;int bj=-1;int tried=0; bool any=false;
  for(int x=0;x<s.n()&&bb>0&&tried<300;x++){auto c=walks(s,x);for(auto&q:c){ vector<int>miss(r,1);for(auto&p:c)if(p.w[m]==q.w[m])miss[P[p.g][0]]=0; for(int j=0;j<r;j++)if(miss[j]){any=true;tried++;vector<S>lv;over=false;best=bb;ex(s,m,q.w[1],x,0,q.w[m],j,&lv,0);if(!over&&lv.size()<bb){bb=lv.size();bw=q;bj=j;}} if(bb<=1)break;} if(bb<=1)break;}
  over=false; string c;
  if(!any){ for(auto&v:s.a)assert(v.size()==3); c=".fin "+to_string(fins.size()); fins.push_back(sv.size()); }
  else { function<string(const S&)> cb=rff; best=1e9; auto w=bw; c=".walk "+ls(w.w)+" "+to_string(bj)+" "+ex(s,m,w.w[1],w.w[0],0,w.w[m],bj,0,&cb); }
  sv.push_back(s);hv.push_back(hsh(s));ct.push_back(c);return sv.size()-1; }
string grow(const S&s){ // fill to ball of radius m-1 in BFS order
  vector<int>D(s.n(),99);D[0]=0;vector<int>q{0};for(size_t i=0;i<q.size();i++)for(auto&e:s.a[q[i]])if(D[e.first]==99){D[e.first]=D[q[i]]+1;q.push_back(e.first);}
  int a=-1;for(int x:q)if(D[x]<m-1&&s.a[x].size()<3){a=x;break;} if(a<0)return rff(s);
  vector<string>b;for(int y=0;y<s.n();y++)if(y!=a&&s.a[y].size()<3&&!adj(s,a,y)){auto p=path(s,a,y,2*m-3);assert(p.size());b.push_back("(.near "+ls(p)+")");}
  return "(.grow "+to_string(a)+" "+lc(b)+" "+grow(addn(s,a))+")";}
int main(int c,char**v){m=atoi(v[1]);r=atoi(v[2]);init();S s;s.a.push_back({}); string g=grow(s); sv.push_back(s);ct.push_back(g);
  fprintf(stderr,"m%d r%d states %zu finals %zu\n",m,r,sv.size(),fins.size());
  for(size_t i=0;i<sv.size();i++){ vector<string>a;for(auto&x:sv[i].a){vector<string>b;for(auto&e:x)b.push_back("("+to_string(e.first)+","+ps(e.second)+")");a.push_back(lc(b));} printf("%s\n%s\n",lc(a).c_str(),ct[i].c_str()); } }

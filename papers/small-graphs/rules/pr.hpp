#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
struct Gr{int n;U a[20];string g6;};
struct St{int n;U a[64],no[64];};
struct Rule{Gr g;vector<array<int,2>> far;vector<int> ord;vector<vector<int>> prev;};
struct Cert{int kind;vector<int> d;vector<Cert> ch;};// kind 0 close(t,map) 1 rule(t,map) branches unknown far in order; 2 cn(x,y): branches old z list then new
#define pc __builtin_popcountll
#define cz __builtin_ctzll
inline Gr rd(const string&g){Gr r;r.g6=g;int n=r.n=g[0]-63;memset(r.a,0,sizeof r.a);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1)r.a[i]|=1ull<<j,r.a[j]|=1ull<<i;return r;}
inline bool nearb(const U*a,int x,int y){if(x==y||a[x]>>y&1||(a[x]&a[y]))return true;for(U c=a[x];c;c&=c-1)if(a[cz(c)]&a[y])return true;return false;}
inline bool edge(St&s,int x,int y){if(s.a[x]>>y&1)return true;if(s.no[x]>>y&1||nearb(s.a,x,y))return false;s.a[x]|=1ull<<y;s.a[y]|=1ull<<x;return true;}
inline void non(St&s,int x,int y){s.no[x]|=1ull<<y;s.no[y]|=1ull<<x;}
inline void order(Rule&r,int skip=-1){U done=0;int N=r.g.n-(skip>=0);for(int d=0;d<N;d++){int b=-1,bs=-1;for(int v=0;v<r.g.n;v++)if(v!=skip&&!(done>>v&1)){int c=pc(r.g.a[v]&done)*16+pc(r.g.a[v]);if(c>bs)bs=c,b=v;}vector<int>p;for(int u=0;u<r.g.n;u++)if((r.g.a[b]&done)>>u&1)p.push_back(u);r.ord.push_back(b);r.prev.push_back(p);done|=1ull<<b;}}
inline void order2(Rule&r,int v,int w){Rule q;q.g=r.g;U done=0;int N=r.g.n-2;for(int d=0;d<N;d++){int b=-1,bs=-1;for(int x=0;x<r.g.n;x++)if(x!=v&&x!=w&&!(done>>x&1)){int c=pc(r.g.a[x]&done)*16+pc(r.g.a[x]);if(c>bs)bs=c,b=x;}vector<int>p;for(int u=0;u<r.g.n;u++)if((r.g.a[b]&done)>>u&1)p.push_back(u);r.ord.push_back(b);r.prev.push_back(p);done|=1ull<<b;}}
inline Rule mk(const Gr&g){Rule r;r.g=g;for(int i=0;i<g.n;i++)for(int j=0;j<i;j++)if(!nearb(g.a,i,j))r.far.push_back({i,j});order(r);return r;}
struct Prover{
 vector<Rule>R;struct Sm{Rule r;int v,x,y;double wt=1;};vector<Sm> M; // T minus v
 long nodes=0,lim=2000;int width=3;bool lvl2=true;int maxu=4;
 void add(const Gr&g){R.push_back(mk(g));int t=R.size()-1;(void)t;for(int v=0;v<g.n;v++)if(pc(g.a[v])==2){Sm s;s.r.g=g;order(s.r,v);s.v=v;s.x=cz(g.a[v]);s.y=63-__builtin_clzll(g.a[v]);for(auto&f:mk(g).far)if(f[0]!=v&&f[1]!=v)s.r.far.push_back(f);M.push_back(s);
   if(lvl2)for(int w=0;w<g.n;w++)if(w!=v&&pc(g.a[w]&~(1ull<<v))==2){Sm q;q.r.g=g;for(int i=0;i<g.n;i++)q.r.g.a[i]&=~(1ull<<v);q.r.g.a[v]=0;U nb=q.r.g.a[w];order2(q.r,v,w);q.v=w;q.x=cz(nb);q.y=63-__builtin_clzll(nb);q.wt=.1;for(auto&f:s.r.far)if(f[0]!=w&&f[1]!=w)q.r.far.push_back(f);M.push_back(q);}}}
 int best,bt;int bm[20];int cap;
 void mat(const St&s,int t,int d,int*m,U used){const Rule&r=R[t];if(best==0)return;
  if(d==r.g.n){int u=0;for(auto&f:r.far){int x=m[f[0]],y=m[f[1]];if(s.a[x]>>y&1)return;if(!(s.no[x]>>y&1)&&!nearb(s.a,x,y))u++;}if(u<best){best=u;bt=t;memcpy(bm,m,sizeof(int)*r.g.n);}return;}
  U c=((1ull<<s.n)-1)&~used;for(int p:r.prev[d])c&=s.a[m[p]];for(;c;c&=c-1){int x=cz(c);m[r.ord[d]]=x;mat(s,t,d+1,m,used|1ull<<x);}}
 map<pair<int,int>,double> sc;
 void mat2(const St&s,const Sm&q,int d,int*m,U used){const Rule&r=q.r;
  if(d==(int)r.ord.size()){int x=m[q.x],y=m[q.y];if(x>y)swap(x,y);if(s.a[x]>>y&1||(s.a[x]&s.a[y]))return;int u=0;for(auto&f:r.far){int a=m[f[0]],b=m[f[1]];if(s.a[a]>>b&1)return;if(!(s.no[a]>>b&1)&&!nearb(s.a,a,b))u++;}bool un=!(s.no[x]>>y&1)&&!nearb(s.a,x,y);sc[{x,y}]+=q.wt/(1+u*4+un*8);return;}
  U c=((1ull<<s.n)-1)&~used;for(int p:r.prev[d])c&=s.a[m[p]];for(;c;c&=c-1){int x=cz(c);m[r.ord[d]]=x;mat2(s,q,d+1,m,used|1ull<<x);}}
 bool prove(const St&s,int depth,Cert&C){ if(++nodes>lim)return false;
  best=99;int m[20];for(size_t t=0;t<R.size();t++)mat(s,t,0,m,0);
  if(best==0){C.kind=0;C.d={bt};C.d.insert(C.d.end(),bm,bm+R[bt].g.n);C.ch.clear();return true;}
  if(best<=maxu){ // apply rule
   int t=bt;vector<int>mm(bm,bm+R[t].g.n);St q=s;C.kind=1;C.d={t};C.d.insert(C.d.end(),mm.begin(),mm.end());C.ch.clear();
   for(auto&f:R[t].far){int x=mm[f[0]],y=mm[f[1]];if((q.no[x]>>y&1)||nearb(s.a,x,y))continue;St z=q;if(edge(z,x,y)){Cert c;if(!prove(z,depth,c))return false;C.ch.push_back(c);}non(q,x,y);}
   return true;}
  if(depth==0)return false;
  sc.clear();for(auto&q:M)mat2(s,q,0,m,0);
  vector<pair<double,pair<int,int>>>v;for(auto&x:sc)v.push_back({-x.second,x.first});sort(v.begin(),v.end());if((int)v.size()>width)v.resize(width);
  for(auto&w:v){int x=w.second.first,y=w.second.second;C.kind=2;C.d={x,y};C.ch.clear();bool ok=true;St q=s;
   if(!(q.no[x]>>y&1)&&!nearb(q.a,x,y)){St z=q;edge(z,x,y);Cert c;if(!prove(z,depth-1,c)){if(nodes>lim)return false;continue;}C.kind=3;C.ch.push_back(c);non(q,x,y);}
   for(int z=0;z<s.n&&ok;z++)if(z!=x&&z!=y){St t=q;if(edge(t,z,x)&&edge(t,z,y)){Cert c;ok=prove(t,depth-1,c);C.ch.push_back(c);}}
   if(ok){St t=q;int z=t.n++;t.a[z]=t.no[z]=0;edge(t,z,x);edge(t,z,y);Cert c;ok=prove(t,depth-1,c);C.ch.push_back(c);}
   if(ok)return true;if(nodes>lim)return false;}
  return false;}
};
inline St seed(const Gr&g){St s;s.n=g.n;for(int i=0;i<g.n;i++){s.a[i]=g.a[i];s.no[i]=((1ull<<g.n)-1)&~g.a[i]&~(1ull<<i);}return s;}
inline int leaves(const Cert&c){if(c.ch.empty())return 1;int s=0;for(auto&x:c.ch)s+=leaves(x);return s;}

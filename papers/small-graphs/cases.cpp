// Used by check_cases.py. Checks, by plain case analysis and with no SAT solver, that a Moore graph containing
// the seed (induced) contains one of the rule graphs (induced).
// A state is a graph on distinct vertices; every other pair is "unknown" or "not adjacent".
// Adding an edge between vertices at distance <= 3 would make a cycle of length <= 4: not allowed.
// Term (a,b): a~b, or a not~ b; in the second case the common neighbour is an old vertex or a new one.
// Rule: for every copy of a rule graph, some pair at distance > 3 in the rule graph must be an edge.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <algorithm>
using namespace std; typedef unsigned long long U;
struct St{int n; U a[64], no[64];};
struct Rule{int n; U a[16]; vector<array<int,2>> far; vector<int> ord; vector<vector<int>> prev;};
vector<Rule> R; vector<array<int,2>> T; int ns; long leaves=0,nodes=0;
static bool near(const St&s,int x,int y){ // distance <= 3
  if(x==y||s.a[x]>>y&1||(s.a[x]&s.a[y]))return true; for(U c=s.a[x];c;c&=c-1)if(s.a[__builtin_ctzll(c)]&s.a[y])return true; return false;}
static bool edge(St&s,int x,int y){ if(s.a[x]>>y&1)return true; if(s.no[x]>>y&1||near(s,x,y))return false; s.a[x]|=1ull<<y;s.a[y]|=1ull<<x;return true;}
static void non(St&s,int x,int y){s.no[x]|=1ull<<y;s.no[y]|=1ull<<x;}
static int best; static vector<array<int,2>> bestv;
static void mat(const St&s,const Rule&r,int d,int*m,U used){ if(best==0)return;
  if(d==r.n){ vector<array<int,2>> u; for(auto&f:r.far){int x=m[f[0]],y=m[f[1]]; if(s.a[x]>>y&1)return; if(!(s.no[x]>>y&1)&&!near(s,x,y))u.push_back({x,y});} if((int)u.size()<best)best=u.size(),bestv=u; return;}
  U c=(s.n==64?~0ull:(1ull<<s.n)-1)&~used; for(int p:r.prev[d])c&=s.a[m[p]];
  for(;c;c&=c-1){int x=__builtin_ctzll(c);m[r.ord[d]]=x;mat(s,r,d+1,m,used|1ull<<x);} }
// name[i] = vertex carrying term i, or -1 when undefined
static bool solve(St s,vector<int> nm,bool dirty){ nodes++; if(nodes>200000000){puts("limit");exit(1);}
  if(dirty){ best=99; for(auto&r:R){int m[16];mat(s,r,0,m,0);} 
    if(best<99){ auto v=bestv; for(auto&f:v){ St t=s; if(edge(t,f[0],f[1])&&!solve(t,nm,true))return false; non(s,f[0],f[1]); } leaves++; return true; } }
  int i=nm.size(); if(i==ns+(int)T.size()){return false;}
  int x=nm[T[i-ns][0]],y=nm[T[i-ns][1]];
  if(x<0||y<0||x==y||s.a[x]>>y&1){nm.push_back(-1);return solve(s,nm,false);}
  if(U c=s.a[x]&s.a[y]){nm.push_back(__builtin_ctzll(c));return solve(s,nm,false);}
  if(!(s.no[x]>>y&1)&&!near(s,x,y)){ St t=s; if(edge(t,x,y)){auto q=nm;q.push_back(-1);if(!solve(t,q,true))return false;} non(s,x,y);}
  for(int z=0;z<s.n;z++)if(z!=x&&z!=y){ St t=s; if(edge(t,z,x)&&edge(t,z,y)){auto q=nm;q.push_back(z);if(!solve(t,q,true))return false;} }
  int z=s.n++; s.a[z]=s.no[z]=0; edge(s,z,x);edge(s,z,y); nm.push_back(z); return solve(s,nm,true);}
int main(){ // input: seed n + n masks; number of rules, each n + masks; number of terms + pairs
  St s;scanf("%d",&s.n);ns=s.n;for(int i=0;i<s.n;i++)scanf("%llu",&s.a[i]);
  for(int i=0;i<s.n;i++)s.no[i]=((1ull<<s.n)-1)&~s.a[i]&~(1ull<<i);
  int k;scanf("%d",&k);while(k--){Rule r;scanf("%d",&r.n);for(int i=0;i<r.n;i++)scanf("%llu",&r.a[i]);
    St q;q.n=r.n;for(int i=0;i<r.n;i++)q.a[i]=r.a[i],q.no[i]=0; for(int i=0;i<r.n;i++)for(int j=0;j<i;j++)if(!near(q,i,j))r.far.push_back({i,j});
    U done=0;for(int d=0;d<r.n;d++){int b=-1,bs=-1;for(int v=0;v<r.n;v++)if(!(done>>v&1)){int c=__builtin_popcountll(r.a[v]&done);if(c>bs)bs=c,b=v;} vector<int>p;for(int u=0;u<r.n;u++)if((r.a[b]&done)>>u&1)p.push_back(u);r.ord.push_back(b);r.prev.push_back(p);done|=1ull<<b;} R.push_back(r);}
  scanf("%d",&k);while(k--){int a,b;scanf("%d %d",&a,&b);T.push_back({a,b});}
  bool ok=solve(s,[&]{vector<int>v;for(int i=0;i<ns;i++)v.push_back(i);return v;}(),true);
  printf("%s states %ld closed cases %ld\n",ok?"PROVED":"NOT PROVED",nodes,leaves);}

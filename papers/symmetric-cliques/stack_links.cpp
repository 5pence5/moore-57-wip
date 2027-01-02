// Stacks K_s x P_m with prescribed links (any set of disjoint pairs of vertices). Is there a Hamilton cycle
// through all links? Usage: stack_links s m EXHAUSTIVE(0/1) SECONDS 0 FREE
// FREE = least number of unlinked vertices asked for in every clique. g++ -O2 -o stack_links stack_links.cpp
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int s,m,n; u64 adj[64]; int lk[64]; u64 full; int st0; long nodes; 
bool dfs(int v,u64 vis){ // v current, inner-step next; v's link (if any) already crossed
  if(++nodes>20000000) return false;
  if(vis==full) return adj[v]>>st0&1;
  // prune: unvisited (plus v, st0) connectivity via adj+links; degree
  u64 un=full&~vis; u64 seen=un&-un,fr=seen; u64 al=un;
  while(fr){int x=__builtin_ctzll(fr);fr&=fr-1;u64 a=adj[x];if(lk[x]>=0)a|=1ull<<lk[x];a&=al&~seen;seen|=a;fr|=a;}
  if(seen!=un) return false;
  for(u64 t=un;t;t&=t-1){int x=__builtin_ctzll(t);int d=__builtin_popcountll(adj[x]&(un|1ull<<v|1ull<<st0));if(d<(lk[x]>=0?1:2))return false;}
  vector<pair<int,int>>c; for(u64 t=adj[v]&un;t;t&=t-1){int x=__builtin_ctzll(t);c.push_back({__builtin_popcountll(adj[x]&un),x});}
  sort(c.begin(),c.end());
  for(auto&p:c){int x=p.second;u64 w=vis|1ull<<x; if(lk[x]>=0){int y=lk[x]; if(w>>y&1)continue; if(dfs(y,w|1ull<<y))return true;} else if(dfs(x,w))return true;}
  return false;}
int check(){ int a=-1;for(int i=0;i<n;i++)if(lk[i]>=0){a=i;break;} nodes=0; bool r;
  if(a<0){st0=0;r=dfs(0,1);} else {st0=a;int y=lk[a];r=dfs(y,1ull<<a|1ull<<y);} return r?1:nodes>20000000?2:0;}
long cnt=0,bad=0,und=0;
void show(){printf("FAIL s=%d m=%d:",s,m);for(int i=0;i<n;i++)if(lk[i]>i)printf(" (%d,%d)-(%d,%d)",i/s,i%s,lk[i]/s,lk[i]%s);puts("");}
int FR=0;int okf(){for(int b=0;b<m;b++){int f=0;for(int i=0;i<s;i++)f+=lk[b*s+i]<0;if(f<FR)return 0;}return 1;}
void t(){if(!okf())return;cnt++;int r=check();if(r==0){if(bad++<6)show();}if(r==2)und++;}
void all(int i){while(i<n&&lk[i]>=0)i++;if(i>=n){t();return;} all(i+1);
  for(int j=i+1;j<n;j++)if(lk[j]==-1){lk[i]=j;lk[j]=i;all(i+1);lk[i]=lk[j]=-1;}}
int main(int c,char**v){s=atoi(v[1]);m=atoi(v[2]);int ex=atoi(v[3]);double T=atof(v[4]);n=s*m;full=(n==64?~0ull:(1ull<<n)-1);
 int ring=c>5?atoi(v[5]):0;FR=c>6?atoi(v[6]):0;
 for(int i=0;i<n;i++){adj[i]=0;lk[i]=-1;for(int j=0;j<n;j++)if(i!=j&&(i/s==j/s||(i%s==j%s&&(abs(i/s-j/s)==1||(ring&&abs(i/s-j/s)==m-1)))))adj[i]|=1ull<<j;}
 if(ex)all(0);else{mt19937 R(7);clock_t b=clock();while((clock()-b)/1e6<T){fill(lk,lk+n,-1);int k=R()%3==0?n/2:R()%(n/2+1);int mode=R()%3;
   for(int q=0;q<k*3;q++){int i=R()%n,j;if(mode==0)j=R()%n;else if(mode==1)j=(i+(R()%2?s:R()%(2*s)))%n;else j=R()%4?(i/s)*s+R()%s:(i+s)%n;if(i!=j&&lk[i]<0&&lk[j]<0){lk[i]=j;lk[j]=i;}}
   t();if(bad>5)break;}}
 printf("s=%d m=%d ring=%d tested %ld fail %ld undecided %ld\n",s,m,ring,cnt,bad,und);}

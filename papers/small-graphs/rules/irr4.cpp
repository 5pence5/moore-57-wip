#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int n; U a[20]; int D[20][20]; int K=57,diam=99; static bool found; U bestS; int anc[20];
bool core(){U al=(1u<<n)-1;bool c=1;while(c){c=0;for(int v=0;v<n;v++)if(al>>v&1&&__builtin_popcount(a[v]&al)<3){al^=1u<<v;c=1;}}return al;}
bool final_(U S,int z){int s=__builtin_popcount(S);if(s*(n-s+z-1)>=K)return 0;
 // tree distances
 int e=0;for(U c=S;c;c&=c-1)e+=__builtin_popcount(a[__builtin_ctz(c)]&S);if(e/2!=s-1)return 0;
 for(U c=S;c;c&=c-1){int v=__builtin_ctz(c);U seen=1u<<v,f=seen;for(int d=0;f;d++){U nx=0;if(d>diam)return 0;for(U q=f;q;q&=q-1){int x=__builtin_ctz(q);if(d>=5&&anc[x]==anc[v]&&anc[x]>=0)return 0;if(D[v][x]>3)return 0;nx|=a[x]&S;}f=nx&~seen;seen|=f;}if(seen!=S)return 0;}
 return 1;}
void rec(U S,U Out,U todo,int z){if(found)return;if(!todo){if(final_(S,z))found=1,bestS=S;return;}
 int v=__builtin_ctz(todo);todo&=todo-1;for(U c=S;c;c&=c-1)if(D[v][__builtin_ctz(c)]>3)return;S|=1u<<v;U N=a[v]&~S&~todo,fo=N&Out,fr=N&~Out;int q=__builtin_popcount(fo);if(q>1)return;
 if(q==1){anc[v]=__builtin_ctz(fo);rec(S,Out,todo|fr,z);return;}
 anc[v]=-1;rec(S,Out,todo|fr,z+1);for(U c=fr;c;c&=c-1){anc[v]=__builtin_ctz(c);rec(S,Out|(c&-c),todo|(fr^(c&-c)),z);}}
int main(int c,char**v){if(c>1)diam=atoi(v[1]);string g;long tot=0,irr=0;while(cin>>g){n=g[0]-63;memset(a,0,sizeof a);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1)a[i]|=1u<<j,a[j]|=1u<<i;if(core())continue;tot++;
 for(int i=0;i<n;i++){for(int j=0;j<n;j++)D[i][j]=99;U s=1u<<i,f=s;for(int d=0;f;d++){U nx=0;for(U q=f;q;q&=q-1){int x=__builtin_ctz(q);D[i][x]=d;nx|=a[x];}f=nx&~s;s|=nx;}}
 found=0;for(int r=0;r<n;r++)if(__builtin_popcount(a[r])==2){bool o=1;for(int w=0;w<n;w++)o&=D[r][w]<=3;if(o)found=1;}
for(int r=0;r<n&&!found;r++)rec(0,0,1u<<r,0);if(!found){irr++;int e=0;for(int i=0;i<n;i++)e+=__builtin_popcount(a[i]);printf("%s n%d e%d\n",g.c_str(),n,e/2);}}
 fprintf(stderr,"2-deg %ld irreducible %ld\n",tot,irr);}

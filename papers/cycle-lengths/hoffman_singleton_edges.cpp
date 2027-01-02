// Hoffman-Singleton graph: is G-S Hamiltonian for every set S of at most 5 vertices? vertex-transitive, so vertex 0 is in S.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; U N[50]; mt19937 R(1);
bool ham(U V){int n=__builtin_popcountll(V);int p[50],pos[50];
 for(int tr=0;tr<4000;tr++){int s;do s=R()%50;while(!(V>>s&1));U used=1ull<<s;int L=1;p[0]=s;pos[s]=0;
  for(int it=0;it<1500;it++){int e=p[L-1];U f=N[e]&V&~used;
   if(f){int best=-1,bd=99;U g=f;while(g){int v=__builtin_ctzll(g);g&=g-1;int d=__builtin_popcountll(N[v]&V&~used)*4+R()%4;if(d<bd)bd=d,best=v;}
     p[L]=best;pos[best]=L;used|=1ull<<best;L++;continue;}
   if(L==n&&(N[e]>>p[0]&1)){ // verify
     U c=0;for(int i=0;i<n;i++){if(!(N[p[i]]>>p[(i+1)%n]&1))return false;c|=1ull<<p[i];}return c==V;}
   U g=N[e]&used;int k=R()%__builtin_popcountll(g);while(k--)g&=g-1;int i=pos[__builtin_ctzll(g)];
   reverse(p+i+1,p+L);for(int j=i+1;j<L;j++)pos[p[j]]=j;
   if(R()%8==0){reverse(p,p+L);for(int j=0;j<L;j++)pos[p[j]]=j;}
  }}
 return false;}
int main(int ac,char**av){auto P=[](int h,int j){return h*5+j;};auto Q=[](int i,int j){return 25+i*5+j;};
 auto add=[](int a,int b){N[a]|=1ull<<b;N[b]|=1ull<<a;};
 for(int h=0;h<5;h++)for(int j=0;j<5;j++){add(P(h,j),P(h,(j+1)%5));add(Q(h,j),Q(h,(j+2)%5));for(int i=0;i<5;i++)add(P(h,j),Q(i,(h*i+j)%5));}
 for(int a=0;a<50;a++){assert(__builtin_popcountll(N[a])==7);for(int b=0;b<a;b++)assert(__builtin_popcountll(N[a]&N[b])==!(N[a]>>b&1));}
 U A=(1ull<<50)-1;vector<pair<int,int>>E;for(int i=0;i<50;i++)for(int j=i+1;j<50;j++)if(N[i]>>j&1)E.push_back({i,j});
 int part=atoi(av[1]);long c[6]={},bad[6]={};
 auto fl=[&](int e){N[E[e].first]^=1ull<<E[e].second;N[E[e].second]^=1ull<<E[e].first;};
 function<void(int,int)>go=[&](int k,int from){if(k>1||part==0){c[k]++;if(!ham(A))bad[k]++;}if(k<5)for(int e=from;e<175;e++)if(k>1||e%4==part){fl(e);go(k+1,e+1);fl(e);}};
 fl(0);go(1,1);for(int k=1;k<6;k++)printf("part %d edges %d: %ld sets, %ld without a cycle found\n",part,k,c[k],bad[k]);}

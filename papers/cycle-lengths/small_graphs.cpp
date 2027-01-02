// argv: file name param; reads n, adjacency rows; tests G minus every S with vertex 0 in S, |S|<=t (t=k-2 default)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; U N[64];int n0; mt19937 R(1);
bool ham(U V,int T){int n=__builtin_popcountll(V);if(n<3)return false;int p[64],pos[64];
 for(U g=V;g;g&=g-1)if(__builtin_popcountll(N[__builtin_ctzll(g)]&V)<2)return false;
 for(int tr=0;tr<T;tr++){int s;do s=R()%n0;while(!(V>>s&1));U used=1ull<<s;int L=1;p[0]=s;pos[s]=0;
  for(int it=0;it<600;it++){int e=p[L-1];U f=N[e]&V&~used;
   if(f){int best=-1,bd=999;U g=f;while(g){int v=__builtin_ctzll(g);g&=g-1;int d=__builtin_popcountll(N[v]&V&~used)*4+R()%4;if(d<bd)bd=d,best=v;}
     p[L]=best;pos[best]=L;used|=1ull<<best;L++;continue;}
   if(L==n&&(N[e]>>p[0]&1))return true;
   U g=N[e]&used;int k=R()%__builtin_popcountll(g);while(k--)g&=g-1;int i=pos[__builtin_ctzll(g)];
   reverse(p+i+1,p+L);for(int j=i+1;j<L;j++)pos[p[j]]=j;
   if(R()%8==0){reverse(p,p+L);for(int j=0;j<L;j++)pos[p[j]]=j;}
  }}
 return false;}
int main(int c,char**a){ifstream f(a[1]);f>>n0;for(int i=0;i<n0;i++)for(int j=0;j<n0;j++){int x;f>>x;if(x)N[i]|=1ull<<j;}
 int k=__builtin_popcountll(N[0]),t=c>2?atoi(a[2]):k-2;U A=(1ull<<n0)-1;vector<long>C(64),B(64);C[0]=1;B[0]=!ham(A,3000);U ex=0;
 function<void(int,int,U)>go=[&](int z,int from,U S){C[z]++;if(!ham(A&~S,1500)){if(!B[z])ex=S;B[z]++;}if(z<t)for(int v=from;v<n0;v++)go(z+1,v+1,S|1ull<<v);};
 if(t>0)go(1,1,1);printf("%s n=%d k=%d t=%d:",a[1],n0,k,t);long tot=0;for(int z=0;z<=t;z++){tot+=C[z];if(B[z])printf(" [size %d: %ld of %ld undecided]",z,B[z],C[z]);}printf(" total %ld sets, last example %llx\n",tot,ex);}

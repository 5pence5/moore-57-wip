#include <vector>
#include <cstring>
#include <cstdint>
// all injective homs pattern(np, adj) -> graph (n<=128)
typedef unsigned __int128 B;
static int np,n,lim,cnt; static B A[128]; static int ord_[16],nb[16][16],nnb[16]; static int8_t m[16]; static int8_t*out; static B used;
static void rec(int d){ if(cnt>=lim)return; if(d==np){memcpy(out+16*cnt,m,16);cnt++;return;}
 int v=ord_[d]; B c=~(B)0; if(n<128)c=(((B)1)<<n)-1; c&=~used; for(int i=0;i<nnb[v];i++)c&=A[(int)m[nb[v][i]]];
 while(c){ int x=(uint64_t)c?__builtin_ctzll((uint64_t)c):64+__builtin_ctzll((uint64_t)(c>>64)); c&=c-1; m[v]=x; used|=((B)1)<<x; rec(d+1); used&=~(((B)1)<<x);} }
extern "C" int homs(int np_,const int*pa,int n_,const uint64_t*g,int8_t*o,int lim_){ np=np_;n=n_;lim=lim_;cnt=0;out=o;used=0;
 for(int i=0;i<n;i++)A[i]=(B)g[2*i]|((B)g[2*i+1]<<64);
 int done=0; for(int d=0;d<np;d++){int b=-1,bs=-1;for(int v=0;v<np;v++)if(!(done>>v&1)){int s=100*__builtin_popcount(pa[v]&done)+__builtin_popcount(pa[v]); if(s>bs)bs=s,b=v;} ord_[d]=b; nnb[b]=0; for(int u=0;u<np;u++)if((pa[b]&done)>>u&1)nb[b][nnb[b]++]=u; done|=1<<b;}
 memset(m,0,16);rec(0);return cnt;}

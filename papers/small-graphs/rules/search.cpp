// exact port of Search.lean: gen nmax ex b f K  -> leaves (not rule 1) to stdout, statistics to stderr
#include <bits/stdc++.h>
using namespace std;typedef unsigned U;
struct St{int m;U P,S;U a[16];};
int D0=2,N,EX,B_,F,K;long nodes,kids;vector<long>pk,lp;map<string,int>L;long leaves,r1;long fr;
#define pc __builtin_popcount
static U sp(const U*a,U r){U o=0;for(;r;r&=r-1)o|=a[__builtin_ctz(r)];return o;}
static bool one(U o){return !(o&(o-1));}
static bool okEnd(const U*a,U S,int s,int t){return one(a[s]&~(S|1u<<t));}
static bool okLine(U P,const U*a,U S,int s,int t){return (P>>t&1)&&okEnd(a,S,s,t)&&okEnd(a,S,t,s);}
static bool loose(U P,const U*a,U S,int u,bool b){for(U r=a[u];r;r&=r-1){int s=__builtin_ctz(r);if(!(P>>s&1))continue;if(okLine(P,a,S,u,s))return 1;if(b)for(U q=a[s];q;q&=q-1)if(okLine(P,a,S,s,__builtin_ctz(q)))return 1;}return 0;}
static int low(const St&s,int i){int c=max(0,pc(s.a[i])-2);if(s.P>>i&1)return c;if(c==0){for(U r=s.a[i];r;r&=r-1){int y=__builtin_ctz(r);if(s.P>>y&1){if(okEnd(s.a,s.S,y,i))return 1;U S2=s.S|1u<<i;for(U z=s.a[y];z;z&=z-1)if(okLine(s.P,s.a,S2,y,__builtin_ctz(z)))return 1;}}return 0;}return c;}
static unsigned long hmod(const St&s){unsigned long r=0;const unsigned long M=1000003;for(int i=15;i>=0;i--){r=(unsigned long)((((__int128)r<<64)+s.a[i])%M);}return r;}
int piece=-1;
static void go(const St&s,int d){
 if(d==F){fr++;piece=hmod(s)%K;}
 long k0=kids;nodes++;
 if(s.P==(1u<<s.m)-1){leaves++;if(s.m<10&&D0==2){fprintf(stderr,"SMALL\n");exit(1);}
  bool c=0;for(int v=0;v<s.m&&!c;v++)if(pc(s.a[v])==2){U r=s.a[v],q=sp(s.a,r),p=sp(s.a,q);c=((1u<<v)|r|q|p)==(1u<<s.m)-1;}
  if(c&&D0==2)r1++;else{string t=to_string(s.m);for(int i=0;i<s.m;i++)t+=" "+to_string(s.a[i]);L[t]++;}}
 else{int E=0;if(B_)for(int i=0;i<s.m;i++)E+=low(s,i);if(E>EX)goto end;
 {int u=-1,bs=-1;for(int i=0;i<s.m;i++)if(!(s.P>>i&1)){int c=pc(s.a[i]);if(c>=bs)bs=c,u=i;}
 // Lean folds from 0 up with ih first: later i wins on ties
 int e=E-(B_?low(s,u):0);U P2=s.P|1u<<u;U r=s.a[u],q=sp(s.a,r),p=sp(s.a,q);U C=((1u<<s.m)-1)&~P2&~r&~q&~p;
 function<void(int,St,U)> sub=[&](int n,St t,U C){while(n>0&&!(C>>(n-1)&1))n--;if(n==0){int c=pc(t.a[u]);for(int j=0;j<N+1-s.m;j++){int q=c+j;if(q<D0)continue;if(B_&&EX<e+q-2)continue;St z=t;for(int x=0;x<j;x++)z.a[u]|=1u<<(s.m+x),z.a[s.m+x]=1u<<u;z.m=s.m+j;z.P=P2;z.S=q==2?s.S|1u<<u:s.S;kids++;if(piece>=0)pk[piece]++;if(loose(z.P,z.a,z.S,u,q==2))continue;go(z,d+1);}return;}
  n--;sub(n,t,C);U C2=C&~t.a[0]*0;U rr=s.a[n];C2=C&~rr&~sp(s.a,rr);t.a[u]|=1u<<n;t.a[n]|=1u<<u;sub(n,t,C2);};
 sub(s.m,s,C);}}
 end:if(d==F)piece=-1;}
int main(int c,char**v){N=atoi(v[1]);EX=atoi(v[2]);B_=atoi(v[3]);F=atoi(v[4]);K=atoi(v[5]);pk.assign(K,0);St s;memset(&s,0,sizeof s);
 if(c>6){s.m=1;D0=3;} else {s.m=3;s.P=1;s.S=1;s.a[0]=6;s.a[1]=1;s.a[2]=1;}go(s,0);
 for(auto&x:L)printf("%s\n",x.first.c_str());long mx=*max_element(pk.begin(),pk.end()),tot=accumulate(pk.begin(),pk.end(),0L);
 if(getenv("KS")){}fprintf(stderr,"nodes %ld kids %ld leaves %ld rule1 %ld list %zu frontier %ld above %ld maxpiece %ld\n",nodes,kids,leaves,r1,L.size(),fr,kids-tot,mx);}

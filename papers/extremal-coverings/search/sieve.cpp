// even level 2s: for a<=Amax, a<=b<=Bmax keep (a,b) whose P_s has only factors of degree<=2 modulo each test prime (or is not squarefree there)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std; typedef vector<long> V; typedef uint64_t W;
long P; 
V tr(V a){while(a.size()&&a.back()==0)a.pop_back();return a;}
long inv(long x){long r=1,e=P-2;while(e){if(e&1)r=r*x%P;x=x*x%P;e>>=1;}return r;}
V mod(V a,const V&m){a=tr(a);long iv=inv(m.back());while(a.size()>=m.size()){long q=a.back()*iv%P;size_t o=a.size()-m.size();for(size_t i=0;i<m.size();i++)a[o+i]=((a[o+i]-q*m[i])%P+P)%P;a=tr(a);}return a;}
V mul(const V&a,const V&b,const V&m){if(a.empty()||b.empty())return V();V r(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)r[i+j]=(r[i+j]+a[i]*b[j])%P;return mod(r,m);}
V gcdp(V a,V b){a=tr(a);b=tr(b);while(b.size()){V r=mod(a,b);a=b;b=r;}return a;}
V poly(long a,long b,int s){V p0{1},p1{((a-1)%P+P)%P,1};for(int i=1;i<s;i++){long c=(i>1?a*b:a*(b+1))%P;V q(p1.size()+1,0);for(size_t j=0;j<p1.size();j++)q[j+1]=p1[j];for(size_t j=0;j<p0.size();j++)q[j]=((q[j]-c*p0[j])%P+P)%P;p0=p1;p1=q;}return p1;}
int main(int c,char**v){int s=atoi(v[1]);long A=atol(v[2]),B=atol(v[3]);
 vector<int> pr{5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113};
 size_t NW=B/64+2; vector<vector<vector<W>>> T(pr.size());
 for(size_t k=0;k<pr.size();k++){P=pr[k];T[k].resize(P);for(long a=0;a<P;a++){vector<char> ok(P);for(long b=0;b<P;b++){V f=poly(a,b,s);V d;for(size_t j=1;j<f.size();j++)d.push_back(f[j]*(long)j%P);d=tr(d);if(d.empty()||gcdp(f,d).size()>1){ok[b]=1;continue;}V r{1},x{0,1};x=mod(x,f);long e=P*P;V y=x;while(e){if(e&1)r=mul(r,y,f);y=mul(y,y,f);e>>=1;}ok[b]=(tr(r)==tr(x));}
   // period P words
   T[k][a].resize(P);for(long w=0;w<P;w++){W z=0;for(int t=0;t<64;t++)if(ok[(w*64+t)%P])z|=(W)1<<t;T[k][a][w]=z;}}}
 #pragma omp parallel for schedule(dynamic,16)
 for(long a=2;a<=A;a++){size_t K=pr.size();vector<const W*> q(K);for(size_t k=0;k<K;k++)q[k]=T[k][a%pr[k]].data();
  for(long w=a/64;w<=B/64;w++){W z=~(W)0;for(size_t k=0;k<K&&z;k++)z&=q[k][w%pr[k]];
   while(z){int t=__builtin_ctzll(z);z&=z-1;long b=w*64+t;if(b>=a&&b<=B)
    #pragma omp critical
    printf("%ld %ld\n",a,b);}}}
}

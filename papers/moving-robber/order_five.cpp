#include <bits/stdc++.h>
using namespace std; typedef uint32_t u;
int n=31;u A[31],cl1[31];vector<u> Ps;unordered_map<u,int> memo; // 1 good, else depth tried negative
bool classes(u Y,u P,vector<u>&cs){cs.clear();u r=Y&~P;if(r)cs.push_back(r);for(u t=P;t;t&=t-1){int p=__builtin_ctz(t);size_t k=cs.size();for(size_t i=0;i<k;i++){u a=cs[i]&A[p],b=cs[i]&~A[p];if(a&&b){cs[i]=a;cs.push_back(b);}}}return true;}
bool good(u S,int d);
bool step(u Y,int d){vector<u> cs;vector<pair<int,u>> hard;
 for(u P:Ps){classes(Y,P,cs);int big=0,cost=0;for(u c:cs){int z=__builtin_popcount(c);if(z>4){big++;cost+=z*z;}}if(!big)return true;hard.push_back({cost,P});}
 if(d==0)return false;int K=min<size_t>(hard.size(),d>=3?400:60);partial_sort(hard.begin(),hard.begin()+K,hard.end());
 for(int i=0;i<K;i++){classes(Y,hard[i].second,cs);bool ok=true;for(u c:cs)if(__builtin_popcount(c)>4&&!good(c,d-1)){ok=false;break;}if(ok)return true;}
 return false;}
bool good(u S,int d){auto it=memo.find(S);if(it!=memo.end()){if(it->second==1)return true;if(-it->second>=d+1)return false;}
 u Y=0;for(u t=S;t;t&=t-1)Y|=cl1[__builtin_ctz(t)];bool r=step(Y,d);memo[S]=r?1:-(d+1);return r;}
int main(){int D[]={1,5,11,24,25,27};for(int x=0;x<n;x++){for(int y=0;y<n;y++)for(int d:D)if((x+y)%n==d&&x!=y)A[x]|=1u<<y;cl1[x]=A[x]|1u<<x;}
 for(u p=15;p<(1u<<31);){Ps.push_back(p);u a=p&-p,b=p+a;if(b<p)break;p=(((b^p)>>2)/a)|b;}
 mt19937 R(3);for(int s=5;s<=9;s++){int g=0,N=60;for(int i=0;i<N;i++){u S=0;while(__builtin_popcount(S)<s)S|=1u<<(R()%31);g+=good(S,0);}printf("size %d: one-step good %d/60\n",s,g);fflush(stdout);}
 // best start
 vector<u>cs;int best=99;for(u P:Ps){classes((1u<<31)-1,P,cs);int z=0;for(u c:cs)z=max(z,__builtin_popcount(c));best=min(best,z);}printf("start: smallest largest class %d\n",best);fflush(stdout);
 for(int d=1;d<=3;d++){printf("depth %d: %s\n",d,step((1u<<31)-1,d)?"WIN":"no");fflush(stdout);}}

// exact probe game on a small graph: good sets up to size cap. args: q m cap  (cyclic plane, polarity x+y in D)
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
int main(int c,char**v){int q=atoi(v[1]),m=atoi(v[2]),cap=atoi(v[3]);int mul=c>4?atoi(v[4]):1;
 map<int,vector<int>> DD={{2,{1,2,4}},{3,{0,1,3,9}},{4,{7,9,14,15,18}},{5,{1,5,11,24,25,27}},{7,{0,1,3,13,32,36,43,52}}};
 auto D=DD[q];int n=q*q+q+1;vector<u>A(n),cl1(n);
 for(int x=0;x<n;x++)for(int d:D)for(int y=0;y<n;y++)if((x+mul*y)%n==d&&x!=y)A[x]|=1ull<<y;
 for(int x=0;x<n;x++){cl1[x]=A[x]|1ull<<x;for(int y=0;y<n;y++)if((A[x]>>y&1)!=(A[y]>>x&1)){puts("asym");return 1;}}
 vector<u> Ps;{u p=(1ull<<m)-1;while(p<(1ull<<n)){Ps.push_back(p);u a=p&-p,b=p+a;p=(((b^p)>>2)/a)|b;}}
 printf("n %d probes %zu\n",n,Ps.size());mt19937 R(1);shuffle(Ps.begin(),Ps.end(),R);
 vector<u> S;for(int s=2;s<=cap;s++){u p=(1ull<<s)-1;while(p<(1ull<<n)){S.push_back(p);u a=p&-p,b=p+a;p=(((b^p)>>2)/a)|b;}}
 unordered_set<u> good;good.reserve(S.size()*2);
 auto test=[&](u Y,u P){ // split Y into classes
  vector<u> cs;u r=Y&~P;if(r)cs.push_back(r);
  for(u t=P;t;t&=t-1){int p=__builtin_ctzll(t);size_t k=cs.size();for(size_t i=0;i<k;i++){u a=cs[i]&A[p],b=cs[i]&~A[p];if(a&&b){cs[i]=a;cs.push_back(b);}}}
  for(u x:cs){int z=__builtin_popcountll(x);if(z>1&&(z>cap||!good.count(x)))return false;}return true;};
 bool ch=true;int rd=0;vector<char> dn(S.size());
 while(ch){ch=false;rd++;vector<u> nw;
  #pragma omp parallel for schedule(dynamic,64)
  for(size_t i=0;i<S.size();i++)if(!dn[i]){u Y=0;for(u t=S[i];t;t&=t-1)Y|=cl1[__builtin_ctzll(t)];
   for(u P:Ps)if(test(Y,P)){
    #pragma omp critical
    {nw.push_back(S[i]);}
    dn[i]=1;break;}}
  for(u x:nw)good.insert(x);ch=!nw.empty();
  map<int,int> cnt;for(u x:good)cnt[__builtin_popcountll(x)]++;printf("round %d:",rd);for(auto&p:cnt)printf(" %d:%d",p.first,p.second);
  bool w=false;for(u P:Ps)if(test((1ull<<n)-1,P)){w=true;break;}puts(w?" WIN":"");fflush(stdout);if(w)return 0;}
 puts("cops do not win (within cap)");}

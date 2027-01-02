// Largest S in an abelian group A (given by cyclic factors) such that the sum graph x~y iff x+y in S has no 3- or 4-cycle.
// Conditions: ordered differences a-b distinct; no three distinct elements of S with sum in 2A. tri=0 drops the second.
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int tri=atoi(v[1]);double secs=atof(v[2]);vector<int>m;for(int i=3;i<c;i++)m.push_back(atoi(v[i]));int n=1;for(int x:m)n*=x;
 auto op=[&](int a,int b,int s){int r=0,p=1;for(int x:m){r+=((a%x+s*(b%x)+x)%x)*p;p*=x;a/=x;b/=x;}return r;};
 vector<vector<int>>P(n,vector<int>(n)),D=P;for(int a=0;a<n;a++)for(int b=0;b<n;b++){P[a][b]=op(a,b,1);D[a][b]=op(a,b,-1);}
 vector<char>two(n,0);for(int a=0;a<n;a++)two[P[a][a]]=1;int n2=accumulate(two.begin(),two.end(),0);
 vector<int>S,B;vector<char>used(n,0);long nodes=0;bool out=false;auto t0=chrono::steady_clock::now();
 auto fits=[&](int x){for(size_t i=0;i<S.size();i++){int d=D[x][S[i]],e=D[S[i]][x];if(d==e||used[d])return false;}
   for(size_t i=0;i<S.size();i++)for(size_t j=0;j<i;j++){if(tri&&two[P[x][P[S[i]][S[j]]]])return false;if(D[x][S[i]]==D[S[j]][x])return false;}return true;};
 // x+x = s_i+s_j is a repeated difference as well, tested above
 function<void(vector<int>&)>go=[&](vector<int>&C){if(!(++nodes&255)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs)out=true;if(S.size()>B.size())B=S;
  for(size_t i=0;i<C.size();i++){if(out||S.size()+C.size()-i<=B.size())return;int x=C[i];for(int s:S)used[D[x][s]]=used[D[s][x]]=1;S.push_back(x);vector<int>N;for(size_t j=i+1;j<C.size();j++)if(fits(C[j]))N.push_back(C[j]);go(N);S.pop_back();for(int s:S)used[D[x][s]]=used[D[s][x]]=0;}};
 vector<int>C;for(int i=0;i<n;i++)C.push_back(i);
 // translation by t moves S to S+2t.. so fix the first element only through its class mod 2A: no reduction used
 go(C);
 int mc=0,t3=0;vector<vector<char>>A(n,vector<char>(n,0));for(int x=0;x<n;x++)for(int s:B){int y=D[s][x];if(y!=x)A[x][y]=1;}
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){int k=0;for(int z=0;z<n;z++)k+=A[x][z]&&A[y][z];mc=max(mc,k);if(A[x][y]&&k)t3=1;}
 printf("A =");for(int x:m)printf(" %d",x);printf(" | n %d |A/2A| %d tri-free %d max |S| %s%zu  sqrt(n/2) %.2f  |S|/sqrt(n) %.3f | graph: max common nbrs %d, triangle %d\n",n,n/n2,tri,out?">=":"= ",B.size(),sqrt(n/2.),B.size()/sqrt(n),mc,t3);
}

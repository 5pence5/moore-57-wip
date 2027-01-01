// For each centre O: near-configurations (Desargues with one incidence left out) and how many close.
// Usage: ./count_closed plane.txt [O ...]   (default: all centres). Lines through O are taken unordered.
#include <bits/stdc++.h>
using namespace std;int v,N[128][128],J[128][128],M[128][128];vector<int> on[128],th[128];
int main(int c,char**a){ifstream f(a[1]);f>>v;for(int i=0;i<v;i++)for(int j=0;j<v;j++)f>>N[i][j];
 for(int l=0;l<v;l++)for(int i=0;i<v;i++)if(N[i][l]){on[l].push_back(i);th[i].push_back(l);for(int j=0;j<v;j++)if(j!=i&&N[j][l])J[i][j]=l;}
 for(int p=0;p<v;p++)for(int l:th[p])for(int m:th[p])if(l!=m)M[l][m]=p;
 vector<int> Os;for(int k=2;k<c;k++)Os.push_back(atoi(a[k]));if(Os.empty())for(int i=0;i<v;i++)Os.push_back(i);long long all=0;
 for(int O:Os){long long t=0,cl=0;
 for(int x:th[O])for(int y:th[O])if(y>x)for(int z:th[O])if(z>y)for(int A:on[x])if(A!=O)for(int A2:on[x])if(A2!=O&&A2!=A)for(int B:on[y])if(B!=O)for(int B2:on[y])if(B2!=O&&B2!=B)for(int C:on[z])if(C!=O&&!N[C][J[A][B]])for(int C2:on[z])if(C2!=O&&C2!=C&&!N[C2][J[A2][B2]]){
  int R=M[J[A][B]][J[A2][B2]],S=M[J[B][C]][J[B2][C2]],T=M[J[A][C]][J[A2][C2]];int pts[10]={O,A,A2,B,B2,C,C2,R,S,T};bool ok=true;for(int i=0;i<10&&ok;i++)for(int j=0;j<i;j++)if(pts[i]==pts[j]){ok=false;break;}
  if(!ok)continue;t++;if(N[T][J[R][S]])cl++;}
 printf("O=%d near %lld closed %lld\n",O,t,cl);fflush(stdout);all+=cl;}
 printf("total closed %lld\n",all);}

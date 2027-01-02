// all reduced Latin squares of order m (row0=id): U = rows as perms. least nonzero # noncommuting pairs; least max-noncommuting-degree among non-commuting squares
#include <bits/stdc++.h>
using namespace std; int m; int L[9][9]; int R[9],C[9]; long cnt=0; map<int,long> H; map<int,long> D; int exE[9][9],exD[9][9];
void leaf(){cnt++; int deg[9]={0},e=0; for(int i=1;i<m;i++)for(int j=i+1;j<m;j++){bool ok=true;for(int x=0;x<m&&ok;x++)ok=L[i][L[j][x]]==L[j][L[i][x]]; if(!ok){e++;deg[i]++;deg[j]++;}}
 int M=*max_element(deg,deg+m); H[e]++; D[M]++;}
void go(int i,int j){ if(i==m){leaf();return;} if(j==m){go(i+1,1);return;} int av=((1<<m)-1)&~R[i]&~C[j]; while(av){int b=av&-av;av^=b;int v=__builtin_ctz(b);L[i][j]=v;R[i]|=b;C[j]|=b;go(i,j+1);R[i]^=b;C[j]^=b;}}
int main(int c,char**v){m=atoi(v[1]);for(int j=0;j<m;j++){L[0][j]=j;C[j]=1<<j;}for(int i=1;i<m;i++){L[i][0]=i;R[i]=1<<i;}C[0]=(1<<m)-1;go(1,1);
 printf("m=%d squares=%ld\nedges:",m,cnt);int k=0;for(auto&p:H)if(k++<8)printf(" %d:%ld",p.first,p.second);printf("\nmaxdeg:");for(auto&p:D)printf(" %d:%ld",p.first,p.second);puts("");}

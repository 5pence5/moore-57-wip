#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int v,n,J[100][100],on[100][12],I[100][100];typedef long long ll;
static int pos[9]={0,1,2,3,7,8,5,4,6};
/* per position: pairs of earlier points forming a line with it */
static int L[9][3]={{0,3,6},{1,3,8},{0,4,5},{2,5,8},{0,1,2},{2,3,7},{1,4,7},{5,6,7},{4,6,8}};
int M[100][100];int im[9],dep[9],np[9],pr[9][3][2];ll tot,inj;int nw;
int w(){int f=1;return f;}
void go(int k){
 for(int j=0;j<k-1;j++)if(im[pos[j]]==im[pos[k-1]])return;
 if(k==9){ll f=1;for(int i=0;i<9;i++){int a=im[L[i][0]],b=im[L[i][1]],c=im[L[i][2]];if(a==b&&b==c)f*=n+1;}tot+=f;
  int ok=1;for(int i=0;i<9&&ok;i++)for(int j=0;j<i;j++)if(im[i]==im[j]){ok=0;break;}
  if(ok){for(int i=0;i<9&&ok;i++)for(int j=0;j<i;j++)if(J[im[L[i][0]]][im[L[i][1]]]==J[im[L[j][0]]][im[L[j][1]]]){ok=0;break;}inj+=ok;}return;}
 int c=pos[k],ls[3],m=0;
 for(int i=0;i<np[k];i++){int a=im[pr[k][i][0]],b=im[pr[k][i][1]];if(a!=b)ls[m++]=J[a][b];}
 if(!m){for(int x=0;x<v;x++){im[c]=x;go(k+1);}return;}
 for(int j=1;j<m;j++)if(ls[j]!=ls[0]){int x=M[ls[0]][ls[j]];for(int t=1;t<m;t++)if(!I[x][ls[t]])return;im[c]=x;go(k+1);return;}
 for(int i=0;i<=n;i++){int x=on[ls[0]][i];int ok=1;for(int j=1;j<m;j++)ok&=I[x][ls[j]];if(ok){im[c]=x;go(k+1);}}
}
int main(int c,char**a){FILE*f=fopen(a[1],"r");int part=atoi(a[2]),of=atoi(a[3]);fscanf(f,"%d %d",&v,&n);for(int l=0;l<v;l++)for(int i=0;i<=n;i++){fscanf(f,"%d",&on[l][i]);I[on[l][i]][l]=1;}
 for(int l=0;l<v;l++)for(int i=0;i<=n;i++)for(int j=0;j<=n;j++)if(i!=j)J[on[l][i]][on[l][j]]=l;
 for(int x=0;x<v;x++)for(int l=0;l<v;l++)for(int m=0;m<v;m++)if(l!=m&&I[x][l]&&I[x][m])M[l][m]=x;
 for(int k=0;k<9;k++){np[k]=0;for(int i=0;i<9;i++){int o[2],m=0,h=0;for(int t=0;t<3;t++)if(L[i][t]==pos[k])h=1;else for(int s=0;s<k;s++)if(pos[s]==L[i][t])o[m++]=L[i][t];if(h&&m==2){pr[k][np[k]][0]=o[0];pr[k][np[k]++][1]=o[1];}}}
 int lim=of>1000?1:v;for(int x=part;x<lim;x+=of){im[0]=x;go(1);}
 printf("%s %lld %lld\n",a[1],tot,inj);}

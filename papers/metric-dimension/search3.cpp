#include <bits/stdc++.h>
using namespace std; typedef long long L;
// diameter D (3 or 4): arrays with k2 the strict maximum; eigenvalues by bisection (Sturm), multiplicities, Krein
int RELAX;int main(int c,char**v){int D=atoi(v[1]),K0=atoi(v[2]),K1=atoi(v[3]);double R=atof(v[4]);RELAX=atoi(v[5]);
 long cnt=0;
 for(L k=K0;k<=K1;k++)for(L b1=(k+3)/3;b1<k;b1++){L a1=k-1-b1;if((k*a1)&1)continue;
  for(L c2=1;c2*c2<=4*k&&c2<=b1;c2++){if(k*b1%c2)continue;L k2=k*b1/c2;
   for(L b2=(D==4?c2:1);b2<=b1&&b2+c2<=k&&b2*b2*b2<=30*k*c2;b2++){
    for(L c3=max((L)(b2*R*pow(k2,1/3.)*0.98),max(c2,b2));c3<=(D==4?b1:k);c3++){if(k2*b2%c3)continue;L k3=k2*b2/c3; if(1.0*(k+k3)>pow(k2,2/3.)/R)continue;
     for(L b3=(D==4?1:0);b3<=(D==4?min(b2,k-c3):0);b3++)for(L c4=c3;c4<=(D==4?k:c3);c4++){L k4=0;if(D==4){if(k3*b3%c4)continue;k4=k3*b3/c4;}
      double rest=1+k+k3+k4,V=rest+k2;double rat=pow(V,2/3.)/rest;if(rat<R)continue;
      L b[5]={k,b1,b2,b3,0},C[6]={0,1,c2,c3,c4,0},n[5]={1,k,k2,k3,k4};
      if(D==3)b[3]=0; bool ok=1;L a[5];for(int i=0;i<=D;i++){a[i]=k-b[i]-C[i];if(a[i]<0||(n[i]*a[i])%2)ok=0;}
      if(!ok)continue;
      if(c2==1&&(k%(a1+1)||(L)V*k%((a1+1)*(a1+2))))continue;
      // antipodal skip
      bool anti=1;for(int i=0;i<=D;i++)if(i!=D/2&&b[i]!=C[D-i])anti=0;if(anti)continue;
      // eigenvalues of symmetric tridiagonal
      int N=D+1;double d[5],e[5];for(int i=0;i<N;i++)d[i]=a[i];for(int i=1;i<N;i++)e[i]=sqrt((double)b[i-1]*C[i]);
      auto count=[&](double x){int q=0;double p=d[0]-x;if(p<0)q++;for(int i=1;i<N;i++){if(fabs(p)<1e-13)p=1e-13;p=d[i]-x-e[i]*e[i]/p;if(p<0)q++;}return q;};
      double th[5],m[5],u[5][5];
      for(int j=0;j<N&&ok;j++){double lo=-k-1,hi=k+1;for(int t=0;t<70;t++){double x=(lo+hi)/2;if(count(x)>j)hi=x;else lo=x;}
       th[j]=(lo+hi)/2;if(j==N-1)th[j]=k;
       u[j][0]=1;u[j][1]=th[j]/k;for(int i=1;i<D;i++)u[j][i+1]=((th[j]-a[i])*u[j][i]-C[i]*u[j][i-1])/b[i];
       double s=0;for(int i=0;i<N;i++)s+=n[i]*u[j][i]*u[j][i];m[j]=V/s;
       double r=round(m[j]);if(RELAX==0&&(fabs(m[j]-r)>1e-4||r<1))ok=0;}
      if(!ok)continue;
      for(int x=0;x<N&&ok;x++)for(int y=x;y<N&&ok;y++)for(int z=0;z<N;z++){double s=0;for(int i=0;i<N;i++)s+=n[i]*u[x][i]*u[y][i]*u[z][i];if(RELAX<3&&s<-1e-5){ok=0;break;}}
      if(!ok)continue;
      // all p^h_ij nonneg integers
      vector<vector<vector<double>>>A(N,vector<vector<double>>(N,vector<double>(N)));
      for(int i=0;i<N&&ok;i++)for(int j=0;j<N&&ok;j++)for(int h=0;h<N;h++){double s=0;for(int x=0;x<N;x++)s+=m[x]*u[x][i]*u[x][j]*u[x][h];s*=(double)n[i]*n[j]/V;if(s<-1e-3||(RELAX<2&&fabs(s-round(s))>1e-3)){ok=0;break;}}
      if(!ok)continue;cnt++;
      printf("{%lld,%lld,%lld",k,b1,b2);if(D==4)printf(",%lld",b3);printf(";1,%lld,%lld",c2,c3);if(D==4)printf(",%lld",c4);printf("} k_i=%lld,%lld,%lld,%lld v=%.0f ratio=%.2f eig",k,k2,k3,k4,V,rat);for(int j=0;j<N;j++)printf(" %.3f^%.0f",th[j],m[j]);puts("");fflush(stdout);
     }}}}}
 fprintf(stderr,"%d %d-%d: %ld\n",D,K0,K1,cnt);}

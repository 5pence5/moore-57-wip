// for good t<=LIM: every prime q0<2t with ord_p(q0), ord_r(q0) both <= 2 log(n)/log(q0)+2
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef __uint128_t U;
u big(u n){u b=1;for(u d=2;d*d<=n;d++)while(n%d==0){b=d;n/=d;}return max(b,n);}
int main(int c,char**v){u lo=atoi(v[1]),hi=atoi(v[2]);vector<u>P;for(u i=2;i<2*hi;i++){bool k=1;for(u p:P){if(p*p>i)break;if(i%p==0){k=0;break;}}if(k)P.push_back(i);}
 u A=big(lo*lo-lo+2);long good=0,bad=0,badt=0;
 for(u t=lo;t<=hi;t++){u B=big(t*t+t+2),p=A,r=B;A=B;if(t%4==0||p<=2*t||r<=2*t)continue;good++;
  double n=((double)t*t-t+2)*((double)t*t+t+2)/2;bool any=0;
  for(u q:P){if(q>=2*t)break;int E=2*log(n)/log((double)q)+2;
   auto ord=[&](u m){u x=q%m;for(int e=1;e<=E;e++){if(x==1)return e;x=(U)x*q%m;}return 0;};
   int e=ord(p);if(!e)continue;int f=ord(r);if(!f)continue;any=1;bad++;printf("%llu p=%llu r=%llu q0=%llu e=%d,%d E=%d\n",t,p,r,q,e,f,E);}
  badt+=any;}
 fprintf(stderr,"%llu-%llu good %ld with candidates %ld lines %ld\n",lo,hi,good,badt,bad);}

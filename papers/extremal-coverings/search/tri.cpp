// connected cubic signed graphs S with S^3 = a S^2 + b S + c: exhaustive growth
#include <bits/stdc++.h>
using namespace std; int a,b,c,cap; long nodes,LIM=20000000; int SIG; 
struct S{int n;int nb[64][3],sg[64][3],d[64];};
set<string> out; 
bool sig(const S&s,int x){ int w[64]={0}; if(s.d[x]<3)return true; for(int i=0;i<3;i++)if(s.d[s.nb[x][i]]<3)return true;
  int k[6],g[6],m=0;for(int i=0;i<3;i++){int y=s.nb[x][i];for(int j=0;j<3;j++){int z=s.nb[y][j];if(z!=x)w[z]+=s.sg[x][i]*s.sg[y][j];}}
  int t=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++){int z=s.nb[s.nb[x][i]][j];t+=w[z]*w[z];w[z]=0;} return t==SIG;}
bool rowok(const S&s,int x){ if(!sig(s,x))return false; // all vertices within distance 2 of x complete
  int w1[64]={0},w2[64]={0},w3[64]={0}; if(s.d[x]<3)return true;
  for(int i=0;i<3;i++){int y=s.nb[x][i]; if(s.d[y]<3)return true; w1[y]=s.sg[x][i];}
  for(int i=0;i<3;i++){int y=s.nb[x][i];for(int j=0;j<3;j++){int z=s.nb[y][j]; if(s.d[z]<3)return true; w2[z]+=s.sg[x][i]*s.sg[y][j];}}
  if(1){}
  for(int z=0;z<s.n;z++)if(w2[z])for(int j=0;j<3;j++)w3[s.nb[z][j]]+=w2[z]*s.sg[z][j];
  for(int y=0;y<s.n;y++)if(w3[y]!=a*w2[y]+b*w1[y]+(y==x?c:0))return false; return true;}
// careful: vertices z with w2[z]==0 but reached are still required complete above
bool hit;
void add(S&s,int u,int v,int g){s.nb[u][s.d[u]]=v;s.sg[u][s.d[u]++]=g;s.nb[v][s.d[v]]=u;s.sg[v][s.d[v]++]=g;}
void rec(const S&s){ nodes++; if(nodes>LIM){hit=true;return;}
  int u=0;while(u<s.n&&s.d[u]==3)u++;
  if(u==s.n){ // complete: homogeneous?
    vector<int>p(s.n,0);p[0]=1;vector<int>q{0};for(size_t i=0;i<q.size();i++)for(int j=0;j<3;j++){int v=s.nb[q[i]][j];if(!p[v]){p[v]=p[q[i]]*s.sg[q[i]][j];q.push_back(v);}}
    bool P=1;for(int x=0;x<s.n;x++)for(int j=0;j<3;j++)if(p[x]*p[s.nb[x][j]]!=s.sg[x][j])P=0;
    fill(p.begin(),p.end(),0);p[0]=1;q={0};for(size_t i=0;i<q.size();i++)for(int j=0;j<3;j++){int v=s.nb[q[i]][j];if(!p[v]){p[v]=-p[q[i]]*s.sg[q[i]][j];q.push_back(v);}}
    bool N=1;for(int x=0;x<s.n;x++)for(int j=0;j<3;j++)if(-p[x]*p[s.nb[x][j]]!=s.sg[x][j])N=0;
    string k=to_string(a)+" "+to_string(b)+" "+to_string(c)+" n="+to_string(s.n)+(P?" +G":"")+(N?" -G":"");
    if(out.insert(k).second){ printf("%s :",k.c_str()); if(!P&&!N)for(int x=0;x<s.n;x++)for(int j=0;j<3;j++)if(s.nb[x][j]>x)printf(" %d,%d,%d",x,s.nb[x][j],s.sg[x][j]); puts("");} return;}
  auto go=[&](int v,int g){S t=s; if(v==t.n){t.d[v]=0;t.n++;} add(t,u,v,g); 
    // check rows near
    for(int x=0;x<t.n;x++)if(!rowok(t,x))return; rec(t);};
  for(int v=u+1;v<s.n;v++)if(s.d[v]<3){bool ad=0;for(int j=0;j<s.d[u];j++)ad|=s.nb[u][j]==v; if(!ad){go(v,1);go(v,-1);}}
  if(s.n<cap)go(s.n,1);else hit=true;
}
int main(int ac,char**av){cap=atoi(av[1]);int cnt=0;
  for(a=-8;a<=8;a++)for(b=-27;b<=27;b++)for(c=-27;c<=27;c++){ int t=3*a+c; if(abs(t)>6||t%2)continue;
    // three distinct real roots in [-3,3] of x^3-ax^2-bx-c
    auto f=[&](double x){return x*x*x-a*x*x-b*x-c;}; double D=a*a+3.0*b; if(D<=0)continue; double r1=(a-sqrt(D))/3,r2=(a+sqrt(D))/3;
    if(r1<=-3||r2>=3)continue; if(!(f(r1)>1e-9&&f(r2)<-1e-9&&f(-3)<=1e-9&&f(3)>=-1e-9))continue; 
    SIG=a*(3*a+c)+3*b-9; if(SIG<0||SIG%2||SIG>18)continue;
    // roots and weights
    double R[3],lo[3]={-3.0000001,r1,r2},hi[3]={r1,r2,3.0000001};for(int i=0;i<3;i++){double l=lo[i],h=hi[i],fl=f(l);for(int k=0;k<80;k++){double M=(l+h)/2;if((f(M)>0)==(fl>0))l=M;else h=M;}R[i]=(l+h)/2;}
    bool ok=1;double w[3];for(int i=0;i<3;i++){double m=R[(i+1)%3],n=R[(i+2)%3];w[i]=(3+m*n)/((R[i]-m)*(R[i]-n));if(w[i]<1e-9)ok=0;}
    auto I=[&](double x){return fabs(x-round(x))<1e-7;};
    int ni=0;for(int i=0;i<3;i++)ni+=I(R[i]); if(ni==0&&(fabs(w[0]-w[1])>1e-7||fabs(w[1]-w[2])>1e-7))ok=0;
    if(ni==1)for(int i=0;i<3;i++)if(I(R[i])&&fabs(w[(i+1)%3]-w[(i+2)%3])>1e-7)ok=0;
    if(!ok)continue; cnt++; printf("== %d %d %d roots %.3f %.3f %.3f weights %.3f %.3f %.3f sig %d\n",a,b,c,R[0],R[1],R[2],w[0],w[1],w[2],SIG);
    nodes=0;hit=false;S s;memset(&s,0,sizeof s);s.n=1;rec(s); if(hit)if(1)printf("  cap/limit reached at %d %d %d nodes %ld\n",a,b,c,nodes); else printf("   finished, nodes %ld\n",nodes); fflush(stdout);}
  printf("parameter sets %d\n",cnt);}

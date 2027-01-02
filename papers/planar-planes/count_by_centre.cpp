// Counts Desargues configurations in a projective plane by centre, and splits the total by axis.
// Input: one line of the plane per row, as a list of its points.
// g++ -O3 -fopenmp count_by_centre.cpp -o centre && ./centre planefile
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int main(int c,char**v){ ifstream f(v[1]); string s; vector<vector<int>> L; while(getline(f,s)){ for(char&ch:s) if(!isdigit(ch)) ch=' '; stringstream t(s); vector<int>a; int x; while(t>>x)a.push_back(x); if(a.size()>1)L.push_back(a);}
 int N=L.size(), n=L[0].size()-1; int mn=1e9; for(auto&l:L)for(int x:l)mn=min(mn,x); for(auto&l:L){for(int&x:l)x-=mn; sort(l.begin(),l.end());}
 if(N!=n*n+n+1){printf("bad size %d %d\n",N,n);return 1;}
 vector<vector<int>> J(N,vector<int>(N,-1)), M(N,vector<int>(N,-1)), P(N);
 for(int l=0;l<N;l++)for(int x:L[l]){P[x].push_back(l);for(int y:L[l])if(x!=y){if(J[x][y]>=0){puts("not a plane");return 1;}J[x][y]=l;}}
 for(int l=0;l<N;l++)for(int m=0;m<N;m++)if(l!=m){for(int x:L[l])if(binary_search(L[m].begin(),L[m].end(),x)){M[l][m]=x;}}
 vector<u> cen(N),ax(N); vector<int> roots; for(int i=2;i<c;i++)roots.push_back(atoi(v[i])); if(roots.empty())for(int i=0;i<N;i++)roots.push_back(i);
 #pragma omp parallel for schedule(dynamic)
 for(int ri=0;ri<(int)roots.size();ri++){int O=roots[ri]; vector<u> la(N); u tot=0;
  for(int i=0;i<=n;i++)for(int j=i+1;j<=n;j++)for(int k=j+1;k<=n;k++){int m1=P[O][i],m2=P[O][j],m3=P[O][k];
   int pos[3000];
   for(int a=0;a<N;a++){ if(a==m1||a==m2||a==m3)continue;
    int p1=M[a][m1],p2=M[a][m2],p3=M[a][m3]; u sum=0;
    // points A on m1, not O, not p1
    int A[40],na=0; for(int x:L[m1]) if(x!=O&&x!=p1)A[na++]=x;
    for(int C3:L[a]) if(C3!=p1&&C3!=p2){ int B[40]; for(int q=0;q<na;q++)B[q]=M[J[C3][A[q]]][m2];
      for(int C1:L[a]) if(C1!=p2&&C1!=p3&&C1!=C3){ unsigned char cnt[300]={0}; 
        for(int q=0;q<na;q++){int D=M[J[C1][B[q]]][m3]; int C2=M[a][J[A[q]][D]]; 
          if(C2!=p1&&C2!=p3&&C2!=C3&&C2!=C1) sum+=cnt[C2]++; } } }
    la[a]+=sum; tot+=sum; } }
  cen[O]=tot;
  #pragma omp critical
  for(int a=0;a<N;a++)ax[a]+=la[a]; }
 auto pr=[&](const char*t,vector<u>&w){map<u,int>m; u S=0; for(u x:w){m[x]++;S+=x;} printf("%s total %llu :",t,S); for(auto&p:m)printf(" %llu^%d",p.first,p.second); puts("");};
 vector<u> cc; for(int r:roots)cc.push_back(cen[r]); pr("centre",cc); if((int)roots.size()==N)pr("axis",ax);
}

/* Counts Desargues configurations in a projective plane by axis. Written separately from count_by_centre.cpp.
   Fix a line a, three points C1, C2, C3 on it and a centre O. Count pairs of triangles whose sides pass through
   C1, C2, C3 and whose vertices lie on the same three lines through O.
   Input: one line of the plane per row, as a list of its points.
   gcc -O3 -fopenmp count_by_axis.c -o axis && ./axis planefile */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define V 700
static short join[V][V], meet[V][V], pen[V][40]; static int ln[V][40]; static char on[V][V];
int main(int c, char **v) {
  FILE *f = fopen(v[1], "r"); char buf[4096]; int N = 0, k = 0, lo = 1 << 30;
  while (fgets(buf, sizeof buf, f)) { int i = 0; for (char *t = strtok(buf, " ,[]\t\r\n"); t; t = strtok(0, " ,[]\t\r\n")) { ln[N][i] = atoi(t); if (ln[N][i] < lo) lo = ln[N][i]; i++; } if (i) { k = i; N++; } }
  int n = k - 1; if (N != n * n + n + 1) return puts("wrong size"), 1;
  memset(join, -1, sizeof join); memset(meet, -1, sizeof meet); int deg[V] = {0};
  for (int l = 0; l < N; l++) for (int i = 0; i < k; i++) { int p = ln[l][i] -= lo; on[p][l] = 1; pen[p][deg[p]++] = l; }
  for (int l = 0; l < N; l++) for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) if (i != j) { if (join[ln[l][i]][ln[l][j]] >= 0) return puts("not a plane"), 1; join[ln[l][i]][ln[l][j]] = l; }
  for (int p = 0; p < N; p++) for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) if (i != j) meet[pen[p][i]][pen[p][j]] = p;
  unsigned long long ax[V] = {0}, tot = 0;
  #pragma omp parallel for schedule(dynamic)
  for (int a = 0; a < N; a++) { unsigned long long s = 0;
    for (int x = 0; x < k; x++) for (int y = x + 1; y < k; y++) for (int z = y + 1; z < k; z++) { int C1 = ln[a][x], C2 = ln[a][y], C3 = ln[a][z];
      for (int O = 0; O < N; O++) for (int i = 0; i < k; i++) { int m1 = pen[O][i]; if (m1 == a) continue;
        unsigned char cnt[40][V]; memset(cnt, 0, sizeof cnt);
        for (int q = 0; q < k; q++) { int A1 = ln[m1][q]; if (A1 == O || on[A1][a]) continue;
          int a2 = join[A1][C2], a3 = join[A1][C3];
          if (a3 == m1 || a2 == m1) continue;
          for (int j = 0; j < k; j++) if (j != i) { int A2 = meet[a3][pen[O][j]]; if (A2 == C3 || A2 == O) continue;
            int A3 = meet[join[A2][C1]][a2]; if (A3 == O || on[A3][a]) continue;
            int m3 = join[O][A3]; if (m3 == m1 || m3 == pen[O][j]) continue;
            s += cnt[j][m3]++; } } } }
    ax[a] = s; }
  for (int a = 0; a < N; a++) tot += ax[a];
  /* C1, C2, C3 unordered with the vertices labelled accordingly: each configuration is counted once */
  printf("%s total %llu :", v[1], tot);
  for (int a = 0; a < N; a++) { int m = 0; for (int b = 0; b < a; b++) m |= ax[b] == ax[a]; if (m) continue; for (int b = a; b < N; b++) m += ax[b] == ax[a]; printf(" %llu^%d", ax[a], m); }
  puts(""); return 0; }

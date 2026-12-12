
#include <stdio.h>
#include <stdlib.h>
static const int DX[4] = {0, 1, 0, -1};
static const int DY[4] = {1, 0, -1, 0};
#define LEFT(d)  (((d)+3)&3)
#define RIGHT(d) (((d)+1)&3)
static int m, P, RAD, SZ, gapMax = 1;
static size_t LVL;
#define IDX(x,y,d) (((size_t)(d)*SZ+((size_t)(x)+RAD))*SZ + ((size_t)(y)+RAD))
static unsigned char *S;
static long long leaves = 0, checked = 0, consistent = 0;
static long long minGap = 1000000000, maxGap = -1000000000, dumped = 0;
static int curPos[1024][2], curBit[1024];
static FILE *out = NULL;
static long long pshift(long long px, long long py, long long qx, long long qy,
                        long long vx, long long vy){
    if (vx == 0){ if (vy == 0) return 0; return (py - qy) / vy; }
    return (px - qx) / vx;
}
static int is_consistent(void){
    long long vx = m, vy = -m;
    for (int i = 0; i < P; i++){
        long long cnt = 0;
        for (int j = 0; j < P; j++){
            if (j < i && curPos[j][0] == curPos[i][0] && curPos[j][1] == curPos[i][1]){
                cnt++; continue;
            }
            long long t = pshift(curPos[j][0], curPos[j][1],
                                 curPos[i][0], curPos[i][1], vx, vy);
            if (t > 0 && curPos[j][0] == curPos[i][0] + t*vx &&
                         curPos[j][1] == curPos[i][1] + t*vy) cnt++;
        }
        if (curBit[i] != ((cnt % 2) == 1)) return 0;
    }
    return 1;
}
static void dump(int k, int N){
    if (!out) return;
    dumped++;
    fprintf(out, "{\"m\":%d,\"P\":%d,\"k\":%d,\"N\":%d,\"word\":\"", m, P, k, N);
    for (int i = 0; i < P; i++) fputc(curBit[i] ? '1' : '0', out);
    fprintf(out, "\",\"x\":[");
    for (int i = 0; i <= P; i++) fprintf(out, "%d%s", curPos[i][0], i < P ? "," : "");
    fprintf(out, "],\"y\":[");
    for (int i = 0; i <= P; i++) fprintf(out, "%d%s", curPos[i][1], i < P ? "," : "");
    fprintf(out, "]}\n");
}
static void rec(int t, int x, int y, int d, int k, int N){
    if (t == P){
        leaves++;
        int gap = N - k;
        if (gap < minGap) minGap = gap;
        if (gap > maxGap) maxGap = gap;
        if (gap <= gapMax){ checked++; if (is_consistent()) consistent++; dump(k, N); }
        return;
    }
    const unsigned char *nxt = S + (size_t)(P - t - 1) * LVL;
    for (int b = 0; b < 2; b++){
        int nd = b ? LEFT(d) : RIGHT(d);
        int nx = x + DX[nd], ny = y + DY[nd];
        if (nx <= -RAD || nx >= RAD || ny <= -RAD || ny >= RAD) continue;
        if (!nxt[IDX(nx, ny, nd)]) continue;
        curPos[t + 1][0] = nx; curPos[t + 1][1] = ny; curBit[t] = b;
        int nk = k, nN = N;
        if (d == 0 && nd == 1) nk++;
        if (d == 1 && nd == 0) nk--;
        if (nd == 0) nN++;
        rec(t + 1, nx, ny, nd, nk, nN);
    }
}
int main(int argc, char **argv){
    m = atoi(argv[1]); P = atoi(argv[2]);
    if (argc > 3) gapMax = atoi(argv[3]);
    if (argc > 4 && argv[4][0] != '-'){ out = fopen(argv[4], "w"); if (!out) return 1; }
    RAD = m + P + 3; SZ = 2*RAD + 1; LVL = 4 * (size_t)SZ * SZ;
    S = calloc((size_t)(P + 1) * LVL, 1);
    if (!S){ fprintf(stderr, "oom\n"); return 1; }
    S[IDX(m, -m, 0)] = 1;
    for (int t = 1; t <= P; t++){
        unsigned char *prv = S + (size_t)(t - 1) * LVL, *crt = S + (size_t)t * LVL;
        for (int x = -RAD; x < RAD; x++) for (int y = -RAD; y < RAD; y++)
        for (int nd = 0; nd < 4; nd++){
            if (!prv[IDX(x, y, nd)]) continue;
            int px = x - DX[nd], py = y - DY[nd];
            if (px > -RAD && px < RAD && py > -RAD && py < RAD){
                crt[IDX(px, py, RIGHT(nd))] = 1;
                crt[IDX(px, py, LEFT(nd))] = 1;
            }
        }
    }
    if (!S[(size_t)P * LVL + IDX(0, 0, 0)]){
        printf("{\"m\":%d,\"P\":%d,\"feasible\":0}\n", m, P);
        return 0;
    }
    curPos[0][0] = 0; curPos[0][1] = 0;
    rec(0, 0, 0, 0, 0, 0);
    printf("{\"m\":%d,\"P\":%d,\"feasible\":1,\"words\":%lld,\"minGap\":%lld,"
           "\"maxGap\":%lld,\"checked\":%lld,\"consistent\":%lld}\n",
           m, P, leaves, minGap, maxGap, checked, consistent);
    if (out) fclose(out);
    return 0;
}

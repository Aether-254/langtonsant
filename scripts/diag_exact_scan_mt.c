/*
 * diag_exact_scan_mt.c — Multi-threaded (pthreads) exact, zero-false-negative
 * C backtracking scanner for ConsistentWord P w with positive diagonal drift
 * diagDrift m = (m, -m), incorporating kernel-proved BP156 + BP157 bounds.
 *
 * All online prunings are 100% mathematically sound (proved in Lean 4 kernel):
 *   1. Canonicalization by cyclic shift to nextPhase(iB):
 *      botLayer = -1, phase 0 at (0,0) facing NORTH, phase P-1 at (m, -m-1)
 *      arriving WEST, reading WHITE (0), departing NORTH to (m, -m, NORTH).
 *   2. Exact backward reachability DP S[rem][x][y][dir].
 *   3. Exact same-cell forced revisit color (bit[t] = 1 - lastColor(x,y)).
 *   4. BP73 + BP156: k >= ceil(m/2) and k + 4 <= N (for m >= 2).
 *   5. Extremal lane uniqueness on botLayer = -1 and (if exactSpan > 0) topLayer.
 *   6. BP157 kernel-proved layer-flow upper bounds (for every layer L = -1 + j):
 *        U_L <= flowCap[j],  D_L = U_{L-1} <= flowCap[j-1],
 *        Even L: W_L <= 2*min(U_{L-1}, U_L), B_L <= W_L,
 *        Odd  L: B_L <= 2*min(U_{L-1}, U_L), W_L <= B_L + m.
 *   7. Full exact priorPhases parity check matching PeriodicWordCore.lean at leaves.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

static const int DX[4] = {0, 1, 0, -1};
static const int DY[4] = {1, 0, -1, 0};
static const int PHI_OFF[4] = {0, -1, 0, 1};
#define RIGHT(d) (((d) + 1) & 3)
#define LEFT(d)  (((d) + 3) & 3)
#define MAX_LAY 64
#define MAX_P   256

static int g_m, g_P, g_N;
static int g_minL, g_maxL;
static int g_exactSpan;
static int g_useGap4;
static int g_minBlack, g_maxBlack;
static int g_RAD, g_SZ;
static size_t g_LVL;
static unsigned char *g_DP = NULL;
static const char *g_verifyWord = NULL;

/* BP157 kernel-proved layer caps (indexed by j = lay - (-1) = lay + 1 in [0..MAX_LAY-1]) */
static int g_upCap[MAX_LAY];
static int g_dnCap[MAX_LAY];
static int g_bCap[MAX_LAY];
static int g_wCap[MAX_LAY];

static int flow_coeff(int k) {
    if (k <= 0) return 1;
    int f = 1;
    for (int i = 0; i < k; i++) {
        if ((i & 1) == 0) f = 3 * f;
        else f = 3 * f + 1;
        if (f > 1000000) return 1000000;
    }
    return f;
}

static void init_bp157_caps(void) {
    int nL = g_maxL - g_minL + 1; /* j in [0 .. nL-1] */
    for (int j = 0; j < MAX_LAY; j++) {
        g_upCap[j] = g_P;
        g_dnCap[j] = g_P;
        g_bCap[j] = g_P;
        g_wCap[j] = g_P;
    }
    for (int j = 0; j < nL; j++) {
        int fc = flow_coeff(j);
        int cap = (fc > g_P / g_m + 2) ? g_P : fc * g_m;
        if (g_exactSpan > 0) {
            int rj = g_exactSpan - 1 - j;
            if (rj < 0) cap = 0; /* topLayer has U_T = 0 */
            else {
                int rfc = flow_coeff(rj);
                int rcap = (rfc > g_P / g_m + 2) ? g_P : rfc * g_m;
                if (rcap < cap) cap = rcap;
            }
        }
        g_upCap[j] = cap;
    }
    for (int j = 0; j < nL; j++) {
        g_dnCap[j] = (j == 0) ? 0 : g_upCap[j - 1];
        int minU = g_upCap[j];
        if (g_dnCap[j] < minU) minU = g_dnCap[j];
        int lay = g_minL + j; /* botLayer = -1 (odd), so j even => odd lay, j odd => even lay */
        if ((lay & 1) == 0) {
            /* Even layer (j odd): W_L <= 2*min(U_{L-1}, U_L), B_L <= W_L */
            int wmax = 2 * minU;
            if (wmax > g_P) wmax = g_P;
            g_wCap[j] = wmax;
            g_bCap[j] = wmax;
        } else {
            /* Odd layer (j even): B_L <= 2*min(U_{L-1}, U_L), W_L <= B_L + m */
            int bmax = 2 * minU;
            if (bmax > g_P) bmax = g_P;
            int wmax = bmax + g_m;
            if (wmax > g_P) wmax = g_P;
            g_bCap[j] = bmax;
            g_wCap[j] = wmax;
        }
    }
}

static inline int mod_pos(int a, int m) {
    int r = a % m;
    return r < 0 ? r + m : r;
}

static inline size_t dp_idx(int x, int y, int d) {
    return ((size_t)d * (size_t)g_SZ + (size_t)(x + g_RAD)) * (size_t)g_SZ + (size_t)(y + g_RAD);
}

static inline size_t cell_idx(int x, int y) {
    return (size_t)(x + g_RAD) * (size_t)g_SZ + (size_t)(y + g_RAD);
}

static inline int phi_ok(int x, int y, int d) {
    int lay = x + y;
    if (lay < g_minL || lay > g_maxL) return 0;
    if (lay == g_minL && d != 3) return 0;
    if (g_exactSpan > 0 && lay == g_maxL && d != 1) return 0;
    if (g_exactSpan > 0) {
        int phi = lay + PHI_OFF[d];
        if (phi < 0 || phi > g_exactSpan - 2 || (phi & 1) != 0) return 0;
    }
    return 1;
}

static int check_consistent_exact(int P, int m, const int *xs, const int *ys, const int *bits) {
    for (int i = 0; i < P; i++) {
        int xi = xs[i], yi = ys[i];
        int cnt = 0;
        for (int j = 0; j < P; j++) {
            int xj = xs[j], yj = ys[j];
            if (j < i && xj == xi && yj == yi) {
                cnt++;
                continue;
            }
            int dx = xj - xi;
            int dy = yj - yi;
            if (dx > 0 && dx % m == 0 && dy == -dx) {
                cnt++;
            }
        }
        if (bits[i] != (cnt & 1)) return 0;
    }
    return 1;
}

static void build_dp(void) {
    g_RAD = g_m + g_P / 2 + 4;
    g_SZ = 2 * g_RAD + 1;
    g_LVL = 4 * (size_t)g_SZ * (size_t)g_SZ;
    g_DP = (unsigned char *)calloc((size_t)g_P * g_LVL, 1);
    if (!g_DP) {
        fprintf(stderr, "OOM allocating DP (%.1f MB)\n",
                (double)((size_t)g_P * g_LVL) / (1024.0 * 1024.0));
        exit(2);
    }

    int tx = g_m, ty = -g_m - 1;
    g_DP[dp_idx(tx, ty, 3)] = 1;

    for (int rem = 1; rem < g_P; rem++) {
        unsigned char *cur = g_DP + (size_t)rem * g_LVL;
        const unsigned char *prv = g_DP + (size_t)(rem - 1) * g_LVL;
        for (int x = -g_RAD + 1; x < g_RAD; x++) {
            for (int y = -g_RAD + 1; y < g_RAD; y++) {
                int lay = x + y;
                if (lay < g_minL || lay > g_maxL) continue;
                for (int d = 0; d < 4; d++) {
                    if (!phi_ok(x, y, d)) continue;
                    int ok = 0;
                    {
                        int nd = RIGHT(d);
                        int nx = x + DX[nd], ny = y + DY[nd];
                        if (nx > -g_RAD && nx < g_RAD && ny > -g_RAD && ny < g_RAD &&
                            prv[dp_idx(nx, ny, nd)]) {
                            ok = 1;
                        }
                    }
                    if (!ok && lay != g_minL && !(g_exactSpan > 0 && lay == g_maxL)) {
                        int nd = LEFT(d);
                        int nx = x + DX[nd], ny = y + DY[nd];
                        if (nx > -g_RAD && nx < g_RAD && ny > -g_RAD && ny < g_RAD &&
                            prv[dp_idx(nx, ny, nd)]) {
                            ok = 1;
                        }
                    }
                    if (ok) cur[dp_idx(x, y, d)] = 1;
                }
            }
        }
    }
}

typedef struct {
    int t, x, y, d, blackCnt, curTop, northCnt;
    int curX[MAX_P], curY[MAX_P], curBit[MAX_P];
    int botLaneUsed[64], topLaneUsed[64];
    int upCnt[MAX_LAY], dnCnt[MAX_LAY], bCnt[MAX_LAY], wCnt[MAX_LAY];
} PrefixTask;

static PrefixTask *g_tasks = NULL;
static size_t g_ntasks = 0, g_tasks_cap = 0;
static size_t g_next_task = 0;
static int g_split_depth = 10;

typedef struct {
    int *visitCount;
    int *lastColor;
    int curX[MAX_P], curY[MAX_P], curBit[MAX_P];
    int botLaneUsed[64], topLaneUsed[64];
    int upCnt[MAX_LAY], dnCnt[MAX_LAY], bCnt[MAX_LAY], wCnt[MAX_LAY];
    uint64_t nodes, leaves, hits;
} WorkerCtx;

static pthread_mutex_t g_print_mu = PTHREAD_MUTEX_INITIALIZER;

static void dfs_worker(WorkerCtx *ctx, int t, int x, int y, int d,
                       int blackCnt, int curTop, int northCnt, int collect_mode) {
    ctx->nodes++;
    int rem = g_P - 1 - t;

    if (t == g_P - 1) {
        if (x != g_m || y != -g_m - 1 || d != 3) return;
        if (g_verifyWord && g_verifyWord[t] != '0') return;
        size_t ci = cell_idx(x, y);
        if (ctx->visitCount[ci] > 0 && ctx->lastColor[ci] == 0) return;
        int bl = mod_pos(x, g_m);
        if (ctx->botLaneUsed[bl]) return;
        if (northCnt + 1 != g_N) return;
        if (blackCnt < g_minBlack || blackCnt > g_maxBlack) return;
        if (g_exactSpan > 0 && curTop - g_minL != g_exactSpan) return;
        if (ctx->upCnt[0] + 1 > g_upCap[0]) return;
        if (ctx->wCnt[0] + 1 > g_wCap[0]) return;

        ctx->curX[t] = x; ctx->curY[t] = y; ctx->curBit[t] = 0;
        ctx->leaves++;
        if (check_consistent_exact(g_P, g_m, ctx->curX, ctx->curY, ctx->curBit)) {
            ctx->hits++;
            pthread_mutex_lock(&g_print_mu);
            printf("HIT! m=%d P=%d span=%d black=%d word=", g_m, g_P, curTop - g_minL, blackCnt);
            for (int i = 0; i < g_P; i++) putchar('0' + ctx->curBit[i]);
            putchar('\n');
            fflush(stdout);
            pthread_mutex_unlock(&g_print_mu);
        }
        return;
    }

    if (blackCnt > g_maxBlack) return;
    if (blackCnt + rem < g_minBlack) return;
    if (northCnt > g_N - 1) return;
    if (northCnt + 1 + (rem + 1) / 2 < g_N) return;

    if (collect_mode && t == g_split_depth) {
        if (g_ntasks == g_tasks_cap) {
            g_tasks_cap = g_tasks_cap ? g_tasks_cap * 2 : 1024;
            g_tasks = (PrefixTask *)realloc(g_tasks, g_tasks_cap * sizeof(PrefixTask));
        }
        PrefixTask *pt = &g_tasks[g_ntasks++];
        pt->t = t; pt->x = x; pt->y = y; pt->d = d;
        pt->blackCnt = blackCnt; pt->curTop = curTop; pt->northCnt = northCnt;
        memcpy(pt->curX, ctx->curX, (size_t)t * sizeof(int));
        memcpy(pt->curY, ctx->curY, (size_t)t * sizeof(int));
        memcpy(pt->curBit, ctx->curBit, (size_t)t * sizeof(int));
        memcpy(pt->botLaneUsed, ctx->botLaneUsed, sizeof(pt->botLaneUsed));
        memcpy(pt->topLaneUsed, ctx->topLaneUsed, sizeof(pt->topLaneUsed));
        memcpy(pt->upCnt, ctx->upCnt, sizeof(pt->upCnt));
        memcpy(pt->dnCnt, ctx->dnCnt, sizeof(pt->dnCnt));
        memcpy(pt->bCnt, ctx->bCnt, sizeof(pt->bCnt));
        memcpy(pt->wCnt, ctx->wCnt, sizeof(pt->wCnt));
        return;
    }

    ctx->curX[t] = x; ctx->curY[t] = y;
    size_t ci = cell_idx(x, y);
    int prevCnt = ctx->visitCount[ci];
    int prevCol = ctx->lastColor[ci];
    int lay = x + y;
    int j = lay - g_minL;
    int newTop = (lay > curTop) ? lay : curTop;

    int bl = -1, tl = -1;
    if (lay == g_minL) {
        bl = mod_pos(x, g_m);
        if (ctx->botLaneUsed[bl]) return;
    }
    if (g_exactSpan > 0 && lay == g_maxL) {
        tl = mod_pos(x, g_m);
        if (ctx->topLaneUsed[tl]) return;
    }

    const unsigned char *nxtDP = g_DP + (size_t)(rem - 1) * g_LVL;

    int b_lo = 0, b_hi = 1;
    if (prevCnt > 0) b_lo = b_hi = 1 - prevCol;
    if (lay == g_minL) { if (b_lo > 0) return; b_hi = 0; }
    if (g_exactSpan > 0 && lay == g_maxL) { if (b_lo > 0) return; b_hi = 0; }
    if (g_verifyWord) {
        int wb = g_verifyWord[t] - '0';
        if (wb < b_lo || wb > b_hi) return;
        b_lo = b_hi = wb;
    }

    ctx->visitCount[ci] = prevCnt + 1;
    if (bl >= 0) ctx->botLaneUsed[bl] = 1;
    if (tl >= 0) ctx->topLaneUsed[tl] = 1;

    for (int b = b_lo; b <= b_hi; b++) {
        if (b) {
            if (ctx->bCnt[j] + 1 > g_bCap[j]) continue;
        } else {
            if (ctx->wCnt[j] + 1 > g_wCap[j]) continue;
        }
        int nd = b ? LEFT(d) : RIGHT(d);
        int isUp = (nd == 0 || nd == 1);
        if (isUp) {
            if (ctx->upCnt[j] + 1 > g_upCap[j]) continue;
        } else {
            if (ctx->dnCnt[j] + 1 > g_dnCap[j]) continue;
        }
        int nx = x + DX[nd], ny = y + DY[nd];
        if (!nxtDP[dp_idx(nx, ny, nd)]) continue;

        ctx->curBit[t] = b;
        ctx->lastColor[ci] = b;
        if (b) ctx->bCnt[j]++; else ctx->wCnt[j]++;
        if (isUp) ctx->upCnt[j]++; else ctx->dnCnt[j]++;

        dfs_worker(ctx, t + 1, nx, ny, nd, blackCnt + b, newTop,
                   northCnt + (nd == 0 ? 1 : 0), collect_mode);

        if (isUp) ctx->upCnt[j]--; else ctx->dnCnt[j]--;
        if (b) ctx->bCnt[j]--; else ctx->wCnt[j]--;
    }

    if (bl >= 0) ctx->botLaneUsed[bl] = 0;
    if (tl >= 0) ctx->topLaneUsed[tl] = 0;
    ctx->visitCount[ci] = prevCnt;
    ctx->lastColor[ci] = prevCol;
}

static void *worker_thread(void *arg) {
    WorkerCtx *ctx = (WorkerCtx *)arg;
    size_t grid_sz = (size_t)g_SZ * (size_t)g_SZ;
    ctx->visitCount = (int *)calloc(grid_sz, sizeof(int));
    ctx->lastColor = (int *)calloc(grid_sz, sizeof(int));
    ctx->nodes = 0; ctx->leaves = 0; ctx->hits = 0;

    for (;;) {
        size_t idx = __sync_fetch_and_add(&g_next_task, 1);
        if (idx >= g_ntasks) break;
        const PrefixTask *pt = &g_tasks[idx];
        memcpy(ctx->curX, pt->curX, (size_t)pt->t * sizeof(int));
        memcpy(ctx->curY, pt->curY, (size_t)pt->t * sizeof(int));
        memcpy(ctx->curBit, pt->curBit, (size_t)pt->t * sizeof(int));
        memcpy(ctx->botLaneUsed, pt->botLaneUsed, sizeof(pt->botLaneUsed));
        memcpy(ctx->topLaneUsed, pt->topLaneUsed, sizeof(pt->topLaneUsed));
        memcpy(ctx->upCnt, pt->upCnt, sizeof(pt->upCnt));
        memcpy(ctx->dnCnt, pt->dnCnt, sizeof(pt->dnCnt));
        memcpy(ctx->bCnt, pt->bCnt, sizeof(pt->bCnt));
        memcpy(ctx->wCnt, pt->wCnt, sizeof(pt->wCnt));

        /* Populate visitCount & lastColor for prefix steps 0..pt->t-1 */
        for (int i = 0; i < pt->t; i++) {
            size_t ci = cell_idx(pt->curX[i], pt->curY[i]);
            ctx->visitCount[ci]++;
            ctx->lastColor[ci] = pt->curBit[i];
        }

        dfs_worker(ctx, pt->t, pt->x, pt->y, pt->d, pt->blackCnt, pt->curTop, pt->northCnt, 0);

        /* Clean up visitCount & lastColor for prefix steps */
        for (int i = 0; i < pt->t; i++) {
            size_t ci = cell_idx(pt->curX[i], pt->curY[i]);
            ctx->visitCount[ci] = 0;
            ctx->lastColor[ci] = 0;
        }
    }

    free(ctx->visitCount);
    free(ctx->lastColor);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <m> <P> <exactSpan:0|4|6|8|10> [threads=4] [maxSpan=0] [useGap4=1] [verifyWord]\n", argv[0]);
        return 1;
    }
    g_m = atoi(argv[1]);
    g_P = atoi(argv[2]);
    g_exactSpan = atoi(argv[3]);
    int nthreads = (argc >= 5) ? atoi(argv[4]) : 4;
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 16) nthreads = 16;
    int maxSpan = (argc >= 6) ? atoi(argv[5]) : 0;
    g_useGap4 = (argc >= 7) ? atoi(argv[6]) : 1;
    if (argc >= 8 && strlen(argv[7]) == (size_t)g_P) g_verifyWord = argv[7];

    if ((g_P - 2 * g_m) <= 0 || (g_P - 2 * g_m) % 4 != 0) {
        printf("INFEASIBLE m=%d P=%d (P != 4N + 2m)\n", g_m, g_P);
        return 0;
    }
    g_N = (g_P - 2 * g_m) / 4;
    int k_min = (g_m + 1) / 2;
    int k_max = g_useGap4 ? (g_N - 4) : (g_N - 1);
    if (k_max < k_min) {
        printf("EXCLUDED_BY_KERNEL m=%d P=%d N=%d k_min=%d k_max=%d\n",
               g_m, g_P, g_N, k_min, k_max);
        return 0;
    }
    g_minBlack = 2 * g_N + g_m - 2 * k_max;
    g_maxBlack = 2 * g_N + g_m - 2 * k_min;

    int spanCap = 2 * (g_N - k_min);
    if (g_exactSpan > 0) spanCap = g_exactSpan;
    else if (maxSpan > 0 && maxSpan < spanCap) spanCap = maxSpan;
    if (spanCap >= MAX_LAY - 1) spanCap = MAX_LAY - 2;
    g_minL = -1;
    g_maxL = g_minL + spanCap;

    init_bp157_caps();

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    build_dp();

    if (!g_DP[(size_t)(g_P - 1) * g_LVL + dp_idx(0, 0, 0)]) {
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
        printf("DONE m=%d P=%d exactSpan=%d spanCap=%d N=%d L=[%d,%d] threads=%d nodes=0 leaves=0 hits=0 time=%.3fs (DP_EMPTY)\n",
               g_m, g_P, g_exactSpan, spanCap, g_N, g_minBlack, g_maxBlack, nthreads, dt);
        free(g_DP);
        return 0;
    }

    g_split_depth = (g_P > 24 && !g_verifyWord && nthreads > 1) ? 12 : 0;

    WorkerCtx rootCtx;
    memset(&rootCtx, 0, sizeof(rootCtx));
    size_t grid_sz = (size_t)g_SZ * (size_t)g_SZ;
    rootCtx.visitCount = (int *)calloc(grid_sz, sizeof(int));
    rootCtx.lastColor = (int *)calloc(grid_sz, sizeof(int));

    if (g_split_depth == 0) {
        dfs_worker(&rootCtx, 0, 0, 0, 0, 0, 0, 0, 0);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
        printf("DONE m=%d P=%d exactSpan=%d spanCap=%d N=%d L=[%d,%d] threads=1 nodes=%llu leaves=%llu hits=%llu time=%.3fs\n",
               g_m, g_P, g_exactSpan, spanCap, g_N, g_minBlack, g_maxBlack,
               (unsigned long long)rootCtx.nodes, (unsigned long long)rootCtx.leaves,
               (unsigned long long)rootCtx.hits, dt);
        free(rootCtx.visitCount);
        free(rootCtx.lastColor);
        free(g_DP);
        return 0;
    }

    /* Collect frontier tasks at g_split_depth */
    dfs_worker(&rootCtx, 0, 0, 0, 0, 0, 0, 0, 1);
    free(rootCtx.visitCount);
    free(rootCtx.lastColor);

    pthread_t threads[16];
    WorkerCtx wctxs[16];
    for (int i = 0; i < nthreads; i++) {
        memset(&wctxs[i], 0, sizeof(wctxs[i]));
        pthread_create(&threads[i], NULL, worker_thread, &wctxs[i]);
    }
    uint64_t tot_nodes = rootCtx.nodes, tot_leaves = rootCtx.leaves, tot_hits = rootCtx.hits;
    for (int i = 0; i < nthreads; i++) {
        pthread_join(threads[i], NULL);
        tot_nodes += wctxs[i].nodes;
        tot_leaves += wctxs[i].leaves;
        tot_hits += wctxs[i].hits;
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("DONE m=%d P=%d exactSpan=%d spanCap=%d N=%d L=[%d,%d] threads=%d tasks=%zu nodes=%llu leaves=%llu hits=%llu time=%.3fs\n",
           g_m, g_P, g_exactSpan, spanCap, g_N, g_minBlack, g_maxBlack,
           nthreads, g_ntasks,
           (unsigned long long)tot_nodes, (unsigned long long)tot_leaves,
           (unsigned long long)tot_hits, dt);
    free(g_tasks);
    free(g_DP);
    return 0;
}

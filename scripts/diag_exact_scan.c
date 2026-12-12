/*
 * diag_exact_scan.c — Exact, zero-false-negative C backtracking scanner for
 * ConsistentWord P w with positive diagonal drift diagDrift m = (m, -m).
 *
 * Canonicalization (100% exact by cyclic rotation of repeatWord P w):
 *   Every consistent diagonal word has at least one phase iB on botLayer B.
 *   By extremal layer rigidity (botLayer_phase_rigid_of_layer_zero), iB arrives
 *   WEST, reads WHITE (0), and departs NORTH. Rotating the periodic word so that
 *   nextPhase iB becomes phase 0 (anchored at (0,0) facing NORTH) yields an
 *   equivalent ConsistentWord P w' with:
 *     - identical P, identical diagDrift m = (m, -m), identical layer span,
 *       identical windingNumber k, identical northCount N = (P - 2m) / 4;
 *     - botLayer = -1 (so EVERY phase t in [0, P) satisfies x_t + y_t >= -1);
 *     - phase P - 1 sits at (m, -m - 1) on layer -1, arrives WEST, reads 0 (W->N),
 *       and steps NORTH to (m, -m) facing NORTH at t = P;
 *     - every visit to layer -1 arrives WEST and reads 0 (W->N);
 *     - if maxSpan is given (so topLayer <= maxSpan - 1), every visit to
 *       exact topLayer = maxSpan - 1 (when exactSpan=1) arrives EAST and reads 0 (E->S).
 *
 * Exact online prunings (all 100% mathematically sound):
 *   1. Backward reachability DP S[rem][x][y][dir] restricted to -1 <= x+y <= maxL
 *      ending at (m, -m - 1, WEST) at step P - 1 (since step P-1 is forced W->N to (m,-m,N)).
 *   2. Exact same-cell forced revisit color: if step t returns to a cell (x,y)
 *      already visited at an earlier step t' < t in [0, P), then bit[t] MUST equal
 *      1 - lastBit(x,y), because any visit in another period shift k*(m,-m) (k != 0)
 *      shifts both stableRank(t') and stableRank(t) by the same amount!
 *   3. Exact kernel-proved bounds (BP73, BP156, S68):
 *        N = (P - 2m) / 4,  k >= ceil(m / 2),  k + 4 <= N  (for m >= 2, BP156!),
 *        so totalLeft L = 2N + m - 2k <= 2N + m - 2*ceil(m/2),
 *        and totalLeft L >= 2N + m - 2*(N - 4) = m + 8!
 *        Also for every step t, remaining steps >= needed black/white turns.
 *   4. In span=4 mode (exactSpan=4): Phi = (x+y) + offset(dir) in {0, 2} ALWAYS!
 *      (offset: N=0, E=-1, S=0, W=+1; with botLayer=-1, B+1=0, B+3=2).
 *   5. In span=6 mode (exactSpan=6): Phi in {0, 2, 4} ALWAYS!
 *   6. Full exact ConsistentWord check at every leaf (checking exact priorPhases
 *      parity for every i < P, plus span and drift).
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/* Directions: 0=N, 1=E, 2=S, 3=W */
static const int DX[4] = {0, 1, 0, -1};
static const int DY[4] = {1, 0, -1, 0};
static const int PHI_OFF[4] = {0, -1, 0, 1};
#define RIGHT(d) (((d) + 1) & 3)
#define LEFT(d)  (((d) + 3) & 3)

static int g_m, g_P, g_N;
static int g_minL, g_maxL;      /* layer bounds: botLayer = -1, topLayer <= g_maxL */
static int g_exactSpan;         /* 0 = all spans (<= maxSpan), 4 or 6 = exact span */
static int g_useGap4;           /* 1 = use BP156 k + 4 <= N */
static int g_minBlack, g_maxBlack;
static int g_RAD, g_SZ;
static size_t g_LVL;
static unsigned char *g_DP = NULL;

/* Grid state for online forced-revisit color */
static int *g_visitCount = NULL;
static int *g_lastColor = NULL;
static int g_botLaneUsed[64];
static int g_topLaneUsed[64];
static const char *g_verifyWord = NULL;

static inline int mod_pos(int a, int m) {
    int r = a % m;
    return r < 0 ? r + m : r;
}

static int curX[512], curY[512], curBit[512];
static uint64_t g_nodes = 0, g_leaves = 0, g_hits = 0;

static inline size_t dp_idx(int x, int y, int d) {
    return ((size_t)d * (size_t)g_SZ + (size_t)(x + g_RAD)) * (size_t)g_SZ + (size_t)(y + g_RAD);
}

static inline size_t cell_idx(int x, int y) {
    return (size_t)(x + g_RAD) * (size_t)g_SZ + (size_t)(y + g_RAD);
}

static inline int phi_ok(int x, int y, int d) {
    int lay = x + y;
    if (lay < g_minL || lay > g_maxL) return 0;
    if (lay == g_minL && d != 3) return 0; /* botLayer only arrives WEST */
    if (g_exactSpan > 0 && lay == g_maxL && d != 1) return 0; /* topLayer only arrives EAST */
    if (g_exactSpan == 4) {
        int phi = lay + PHI_OFF[d];
        if (phi != 0 && phi != 2) return 0;
    } else if (g_exactSpan == 6) {
        int phi = lay + PHI_OFF[d];
        if (phi != 0 && phi != 2 && phi != 4) return 0;
    }
    return 1;
}

/* Exact priorPhases consistency check matching PeriodicWordCore.lean literally */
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

/* Build backward reachability DP from step P-1 at (m, -m-1, WEST) */
static void build_dp(void) {
    g_RAD = g_m + g_P / 2 + 4;
    g_SZ = 2 * g_RAD + 1;
    g_LVL = 4 * (size_t)g_SZ * (size_t)g_SZ;
    g_DP = (unsigned char *)calloc((size_t)g_P * g_LVL, 1);
    g_visitCount = (int *)calloc((size_t)g_SZ * (size_t)g_SZ, sizeof(int));
    g_lastColor = (int *)calloc((size_t)g_SZ * (size_t)g_SZ, sizeof(int));
    if (!g_DP || !g_visitCount || !g_lastColor) {
        fprintf(stderr, "OOM allocating DP (%.1f MB)\n",
                (double)((size_t)g_P * g_LVL) / (1024.0 * 1024.0));
        exit(2);
    }

    /* At rem = 0 (step t = P - 1), ant must be at (m, -m - 1) arriving WEST */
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
                    /* Try b = 0 (white -> RIGHT) and b = 1 (black -> LEFT) */
                    int ok = 0;
                    /* b = 0 */
                    {
                        int nd = RIGHT(d);
                        int nx = x + DX[nd], ny = y + DY[nd];
                        if (nx > -g_RAD && nx < g_RAD && ny > -g_RAD && ny < g_RAD &&
                            prv[dp_idx(nx, ny, nd)]) {
                            ok = 1;
                        }
                    }
                    /* b = 1 (forbidden on botLayer, and on exact topLayer) */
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

static void dfs(int t, int x, int y, int d, int blackCnt, int curTop, int northCnt) {
    g_nodes++;
    int rem = g_P - 1 - t; /* steps left to reach t = P - 1 */

    if (t == g_P - 1) {
        /* Step P - 1 is at (m, -m - 1) arriving WEST, forced b = 0 (W->N) */
        if (x != g_m || y != -g_m - 1 || d != 3) return;
        if (g_verifyWord && g_verifyWord[t] != '0') return;
        size_t ci = cell_idx(x, y);
        if (g_visitCount[ci] > 0 && g_lastColor[ci] == 0) return; /* forced color mismatch */
        int bl = mod_pos(x, g_m);
        if (g_botLaneUsed[bl]) return; /* botLayer lane can be visited at most once */
        /* Note: step P-1 turns W->N, so northCnt + 1 must equal g_N */
        if (northCnt + 1 != g_N) return;
        if (blackCnt < g_minBlack || blackCnt > g_maxBlack) return;
        if (g_exactSpan > 0 && curTop - g_minL != g_exactSpan) return;

        curX[t] = x; curY[t] = y; curBit[t] = 0;
        g_leaves++;
        if (check_consistent_exact(g_P, g_m, curX, curY, curBit)) {
            g_hits++;
            printf("HIT! m=%d P=%d span=%d black=%d word=", g_m, g_P, curTop - g_minL, blackCnt);
            for (int i = 0; i < g_P; i++) putchar('0' + curBit[i]);
            putchar('\n');
            fflush(stdout);
        }
        return;
    }

    /* Remaining budget bounds */
    if (blackCnt > g_maxBlack) return;
    if (blackCnt + rem < g_minBlack) return;
    if (northCnt > g_N - 1) return; /* step P-1 adds 1 north departure */
    if (northCnt + 1 + (rem + 1) / 2 < g_N) return;

    curX[t] = x; curY[t] = y;
    size_t ci = cell_idx(x, y);
    int prevCnt = g_visitCount[ci];
    int prevCol = g_lastColor[ci];
    int lay = x + y;
    int newTop = (lay > curTop) ? lay : curTop;

    int bl = -1, tl = -1;
    if (lay == g_minL) {
        bl = mod_pos(x, g_m);
        if (g_botLaneUsed[bl]) return;
    }
    if (g_exactSpan > 0 && lay == g_maxL) {
        tl = mod_pos(x, g_m);
        if (g_topLaneUsed[tl]) return;
    }

    const unsigned char *nxtDP = g_DP + (size_t)(rem - 1) * g_LVL;

    int b_lo = 0, b_hi = 1;
    if (prevCnt > 0) {
        /* 100% forced color on revisit */
        b_lo = b_hi = 1 - prevCol;
    }
    if (lay == g_minL) {
        if (b_lo > 0) return;
        b_hi = 0;
    }
    if (g_exactSpan > 0 && lay == g_maxL) {
        if (b_lo > 0) return;
        b_hi = 0;
    }
    if (g_verifyWord) {
        int wb = g_verifyWord[t] - '0';
        if (wb < b_lo || wb > b_hi) return;
        b_lo = b_hi = wb;
    }

    g_visitCount[ci] = prevCnt + 1;
    if (bl >= 0) g_botLaneUsed[bl] = 1;
    if (tl >= 0) g_topLaneUsed[tl] = 1;
    for (int b = b_lo; b <= b_hi; b++) {
        int nd = b ? LEFT(d) : RIGHT(d);
        int nx = x + DX[nd], ny = y + DY[nd];
        if (!nxtDP[dp_idx(nx, ny, nd)]) continue;
        curBit[t] = b;
        g_lastColor[ci] = b;
        dfs(t + 1, nx, ny, nd, blackCnt + b, newTop, northCnt + (nd == 0 ? 1 : 0));
    }
    if (bl >= 0) g_botLaneUsed[bl] = 0;
    if (tl >= 0) g_topLaneUsed[tl] = 0;
    g_visitCount[ci] = prevCnt;
    g_lastColor[ci] = prevCol;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <m> <P> <exactSpan:0|4|6> [maxSpan] [useGap4:1|0] [verifyWord]\n", argv[0]);
        return 1;
    }
    g_m = atoi(argv[1]);
    g_P = atoi(argv[2]);
    g_exactSpan = atoi(argv[3]);
    int maxSpan = (argc >= 5) ? atoi(argv[4]) : 0;
    g_useGap4 = (argc >= 6) ? atoi(argv[5]) : 1;
    if (argc >= 7 && strlen(argv[6]) == (size_t)g_P) g_verifyWord = argv[6];

    if ((g_P - 2 * g_m) <= 0 || (g_P - 2 * g_m) % 4 != 0) {
        printf("INFEASIBLE m=%d P=%d (P != 4N + 2m)\n", g_m, g_P);
        return 0;
    }
    g_N = (g_P - 2 * g_m) / 4;
    int k_min = (g_m + 1) / 2; /* BP73: 2m <= 4k */
    int k_max = g_useGap4 ? (g_N - 4) : (g_N - 1);
    if (k_max < k_min) {
        printf("EXCLUDED_BY_KERNEL m=%d P=%d N=%d k_min=%d k_max=%d\n",
               g_m, g_P, g_N, k_min, k_max);
        return 0;
    }
    /* L = 2N + m - 2k */
    g_minBlack = 2 * g_N + g_m - 2 * k_max;
    g_maxBlack = 2 * g_N + g_m - 2 * k_min;

    /* Span upper bound from S68: span <= 2*(N - k) <= 2*(N - k_min) */
    int spanCap = 2 * (g_N - k_min);
    if (g_exactSpan > 0) {
        spanCap = g_exactSpan;
    } else if (maxSpan > 0 && maxSpan < spanCap) {
        spanCap = maxSpan;
    }
    g_minL = -1;
    g_maxL = g_minL + spanCap;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    build_dp();

    if (!g_DP[(size_t)(g_P - 1) * g_LVL + dp_idx(0, 0, 0)]) {
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
        printf("DONE m=%d P=%d exactSpan=%d spanCap=%d N=%d L=[%d,%d] nodes=0 leaves=0 hits=0 time=%.3fs (DP_EMPTY)\n",
               g_m, g_P, g_exactSpan, spanCap, g_N, g_minBlack, g_maxBlack, dt);
        return 0;
    }

    dfs(0, 0, 0, 0, 0, 0, 0);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("DONE m=%d P=%d exactSpan=%d spanCap=%d N=%d L=[%d,%d] nodes=%llu leaves=%llu hits=%llu time=%.3fs\n",
           g_m, g_P, g_exactSpan, spanCap, g_N, g_minBlack, g_maxBlack,
           (unsigned long long)g_nodes, (unsigned long long)g_leaves,
           (unsigned long long)g_hits, dt);
    free(g_DP);
    free(g_visitCount);
    free(g_lastColor);
    return 0;
}

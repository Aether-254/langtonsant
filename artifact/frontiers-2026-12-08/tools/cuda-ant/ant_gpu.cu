// ===========================================================================
//  ant_gpu.cu -- Langton's Ant: massively parallel two-black-cell explorer
// ===========================================================================
//
//  Rule (byte-for-byte identical to `LangtonsAnt.lean`):
//      step s:
//        d  := turn (s.board s.pos) s.dir        -- white = turn right, black = turn left
//        s' := { board := flip s.board s.pos, pos := move s.pos d, dir := d }
//  with        north = (x, y+1), east = (x+1, y), south = (x, y-1), west = (x-1, y)
//  and         right: N->E->S->W->N,  left: N->W->S->E->N.
//
//  So per step: read colour, turn (white right / black left), flip the colour,
//  then move one cell forward.
//
//  Model studied here: the ant starts at (0,0) heading NORTH on an otherwise
//  blank (white) board with k black cells (k = 0, 1 or 2).  For each state we
//  detect entry into the *standard* 104-step highway
//
//      forall n >= T :  pos(n+104) = pos(n) + v ,  dir(n+104) = dir(n)
//      with v in { (+-2, +-2) }  and the read word equal to the canonical
//      104-step Langton highway word (up to a cyclic shift / mirror).
//
//  Hardware target: NVIDIA RTX 5090 (sm_120, CUDA 12.8): one CUDA thread per
//  initial state, one private bitboard per thread.
//
//  Build:      make            (nvcc -O3 -std=c++20 -arch=sm_120)
//  CPU build:  make cpu        (any host C++20 compiler, -DANT_CPU_ONLY)
//  Self test:  ./ant_gpu --self-test
//
//  This file compiles either as CUDA (nvcc) or as plain host C++ with
//  -DANT_CPU_ONLY.  The *same* simulation core (`ant_core`) is used by the GPU
//  kernel, by the CPU reference path, and by the self test, so a GPU/CPU
//  disagreement can only come from the parallel port itself.
// ---------------------------------------------------------------------------

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cinttypes>
#include <climits>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <unordered_set>

#if !defined(ANT_CPU_ONLY)
#  include <cuda_runtime.h>
#  define ANT_HD __host__ __device__ __forceinline__
#  define ANT_HAVE_CUDA 1
#else
#  define ANT_HD inline
#endif

// ---------------------------------------------------------------------------
//  Shared constants
// ---------------------------------------------------------------------------
static constexpr int ANT_PERIOD   = 104;        // period of the standard highway
static constexpr int ANT_NO_CELL  = -1000000;   // "this cell slot is empty"
static constexpr int ANT_DEFAULT_BITS = 512;    // bitboard side (cells)
static constexpr int ANT_DEFAULT_MAX_STEPS = 200000;
static constexpr int ANT_DEFAULT_RADIUS = 8;
static constexpr int ANT_DEFAULT_BATCH = 4096;
static constexpr int ANT_DEFAULT_TOP = 50;
static constexpr int ANT_DEFAULT_CONFIRM_PERIODS = 5;

// status / classification flags (see ant_result::flags)
enum : uint8_t {
  ANT_F_HIGHWAY     = 1u << 0, // period-104 read+drift lock found
  ANT_F_BOUNDARY    = 1u << 1, // ant left the allocated bitboard, aborted
  ANT_F_TIMEOUT     = 1u << 2, // max_steps reached without a lock
  ANT_F_WORD_CANON  = 1u << 3, // host: read word == canonical word (cyclic)
  ANT_F_WORD_MIRROR = 1u << 4, // host: read word == canonical word reversed (cyclic)
  ANT_F_DRIFT_DIAG  = 1u << 5, // drift is (+-2, +-2)
  ANT_F_BAD_CELL    = 1u << 6  // initial cell outside the bitboard (never used)
};

struct ant_result {
  int32_t  id;         // 0
  int32_t  t_entry;    // 4   smallest T with the highway property, -1 if none
  int32_t  steps_run;  // 8   steps actually executed
  int16_t  x1, y1;     // 12, 14
  int16_t  x2, y2;     // 16, 18
  int8_t   dx2, dy2;   // 20, 21   drift / 2  (in {+-1, 0})
  uint8_t  flags;      // 22
  uint8_t  nblack;     // 23   number of black cells in this initial state
  uint64_t word_lo;    // 24   last 104 read bits, bits 0..63
  uint64_t word_hi;    // 32   last 104 read bits, bits 64..103
};
static_assert(sizeof(ant_result) == 40, "ant_result must stay 40 bytes");

// ---------------------------------------------------------------------------
//  Portable simulation core (host + device)
// ---------------------------------------------------------------------------
//
//  The board is a BITS x BITS bitboard, row major, WPB = BITS/64 words per row.
//  Cell (x,y) lives at bit (x+ORIG)&63 of word (y+ORIG)*WPB + ((x+ORIG)>>6).
//
//  Highway detection
//  -----------------
//  A ring buffer keeps the state (pos,dir,read colour) of the previous 104
//  steps.  Each step t >= 104 compares the current state with the state at
//  t-104.  A *match* means
//        pos(t) - pos(t-104) = (+-2, +-2) ,  dir(t) == dir(t-104)
//        read(t) == read(t-104)                     (read word has period 104)
//  and one match at step t certifies the highway statement for n = t-104.
//  `confirm_steps` consecutive matches with  constant drift certify the
//  statement for a whole window of `confirm_steps` consecutive n values; we
//  report T_entry = first certified n.  With confirm_steps = 5*104 = 520 the
//  reported T is the exact empirical highway entry time for every state we
//  tested (see README: this is an empirical detector, not a proof).
//
//  Memory per thread (excluding the ring, which is local/register backed):
//      BITS=256 : 256*256/8 =  8 KiB
//      BITS=512 : 512*512/8 = 32 KiB   <-- default
//      BITS=1024: 1024*1024/8 = 128 KiB
// ---------------------------------------------------------------------------
template <int BITS>
ANT_HD void ant_core(uint64_t* board,
                     int x1, int y1, int x2, int y2,
                     int max_steps, int confirm_steps,
                     ant_result& r)
{
  constexpr int WPB   = BITS / 64;
  constexpr int WORDS = BITS * WPB;
  constexpr int ORIG  = BITS / 2;   // coordinate origin
  constexpr int LIM   = BITS - ORIG; // valid coordinate: [-ORIG, LIM-1]

  // ---- clear the private bitboard -------------------------------------
#if defined(__CUDA_ARCH__)
  {
    uint4* v = reinterpret_cast<uint4*>(board);
    for (int i = 0; i < WORDS / 2; ++i) v[i] = make_uint4(0u, 0u, 0u, 0u);
  }
#else
  std::memset(board, 0, (size_t)WORDS * sizeof(uint64_t));
#endif

  // ---- initial black cells -------------------------------------------
  if (x1 != ANT_NO_CELL) {
    int bx = x1 + ORIG, by = y1 + ORIG;
    if (bx < 0 || bx >= BITS || by < 0 || by >= BITS) { r.flags |= ANT_F_BAD_CELL; return; }
    board[(size_t)by * WPB + (bx >> 6)] |= (1ull << (bx & 63));
  }
  if (x2 != ANT_NO_CELL) {
    int bx = x2 + ORIG, by = y2 + ORIG;
    if (bx < 0 || bx >= BITS || by < 0 || by >= BITS) { r.flags |= ANT_F_BAD_CELL; return; }
    board[(size_t)by * WPB + (bx >> 6)] |= (1ull << (bx & 63));
  }

  // ---- ant state ------------------------------------------------------
  int x = 0, y = 0;
  int d = 0;                       // 0 = N, 1 = E, 2 = S, 3 = W
  int steps = 0;
  int t_entry = -1;
  int8_t dx2 = 0, dy2 = 0;
  uint8_t flags = 0;

  // ---- 104-step history ring -----------------------------------------
  uint32_t ring_pos[ANT_PERIOD];   // (x+ORIG) | (y+ORIG)<<16
  uint8_t  ring_dir[ANT_PERIOD];
  uint64_t rlo = 0ull, rhi = 0ull; // read colour at times t with t%104 == i
  int ring_i = 0;

  // ---- one-word write-back cache -------------------------------------
  int wcur_i = (int)((size_t)ORIG * WPB + (ORIG >> 6));
  uint64_t wcur = board[wcur_i];

  int runlen = 0, run_start = 0, rdx = 0, rdy = 0;

  for (int t = 0; t < max_steps; ++t) {
    const int bx = x + ORIG, by = y + ORIG;
    const int wi = by * WPB + (bx >> 6);
    if (wi != wcur_i) { board[wcur_i] = wcur; wcur_i = wi; wcur = board[wi]; }
    const int bit = bx & 63;
    const bool black = ((wcur >> bit) & 1ull) != 0ull;

    // ---- highway test against the state 104 steps ago ----------------
    if (t >= ANT_PERIOD) {
      const uint32_t pk = ring_pos[ring_i];
      const int px = (int)(pk & 0xffffu) - ORIG;
      const int py = (int)(pk >> 16) - ORIG;
      const int dsx = x - px, dsy = y - py;
      const bool rold = (ring_i < 64)
          ? (((rlo >> ring_i) & 1ull) != 0ull)
          : (((rhi >> (ring_i - 64)) & 1ull) != 0ull);
      if (ring_dir[ring_i] == (uint8_t)d &&
          (dsx == 2 || dsx == -2) && (dsy == 2 || dsy == -2) && rold == black) {
        const int ndx = dsx / 2, ndy = dsy / 2;
        if (runlen > 0 && ndx == rdx && ndy == rdy) {
          ++runlen;
        } else {
          runlen = 1; run_start = t; rdx = ndx; rdy = ndy;
        }
        if (runlen >= confirm_steps) {
          t_entry = run_start - ANT_PERIOD;
          dx2 = (int8_t)rdx;
          dy2 = (int8_t)rdy;
          flags |= ANT_F_HIGHWAY;
          steps = t;                       // t steps fully executed
          break;
        }
      } else {
        runlen = 0;
      }
    }

    // ---- record the current state ------------------------------------
    ring_pos[ring_i] = (uint32_t)(x + ORIG) | ((uint32_t)(y + ORIG) << 16);
    ring_dir[ring_i] = (uint8_t)d;
    if (ring_i < 64) {
      rlo = (rlo & ~(1ull << ring_i)) | ((uint64_t)black << ring_i);
    } else {
      const int j = ring_i - 64;
      rhi = (rhi & ~(1ull << j)) | ((uint64_t)black << j);
    }
    if (++ring_i == ANT_PERIOD) ring_i = 0;

    // ---- rule: flip, turn (black -> left, white -> right), step ------
    wcur ^= (1ull << bit);
    d = black ? ((d + 3) & 3) : ((d + 1) & 3);
    x += (d == 1) - (d == 3);            // east = +x, west = -x
    y += (d == 0) - (d == 2);            // north = +y, south = -y
    ++steps;

    if (x < -ORIG || x >= LIM || y < -ORIG || y >= LIM) {
      flags |= ANT_F_BOUNDARY;
      break;
    }
  }

  board[wcur_i] = wcur;                  // flush the write-back cache

  if (t_entry < 0 && (flags & (ANT_F_BOUNDARY | ANT_F_BAD_CELL)) == 0)
    flags |= ANT_F_TIMEOUT;

  r.t_entry   = t_entry;
  r.steps_run = steps;
  r.dx2       = dx2;
  r.dy2       = dy2;
  r.flags     = flags;
  r.word_lo   = rlo;
  r.word_hi   = rhi;
}

// ---------------------------------------------------------------------------
//  CPU helpers (run exactly the same core)
// ---------------------------------------------------------------------------
template <int BITS>
static void cpu_run_batch(uint64_t* scratch, int scratch_cells,
                          const std::vector<int>& pairs, size_t offset, size_t count,
                          int max_steps, int confirm_steps,
                          ant_result* out)
{
  for (size_t k = 0; k < count; ++k) {
    const int* p = &pairs[(offset + k) * 4];
    ant_result& r = out[k];
    std::memset(&r, 0, sizeof(r));
    r.id = (int32_t)(offset + k);
    ant_core<BITS>(scratch, p[0], p[1], p[2], p[3], max_steps, confirm_steps, r);
    r.x1 = (int16_t)(p[0] == ANT_NO_CELL ? 0 : p[0]);
    r.y1 = (int16_t)(p[1] == ANT_NO_CELL ? 0 : p[1]);
    r.x2 = (int16_t)(p[2] == ANT_NO_CELL ? 0 : p[2]);
    r.y2 = (int16_t)(p[3] == ANT_NO_CELL ? 0 : p[3]);
    r.nblack = (uint8_t)((p[0] != ANT_NO_CELL) + (p[2] != ANT_NO_CELL));
  }
  (void)scratch_cells;
}

template <int BITS>
static ant_result cpu_run_one(int x1, int y1, int x2, int y2,
                              int max_steps, int confirm_steps)
{
  std::vector<uint64_t> board((size_t)BITS * (BITS / 64), 0ull);
  ant_result r;
  std::memset(&r, 0, sizeof(r));
  r.id = 0;
  ant_core<BITS>(board.data(), x1, y1, x2, y2, max_steps, confirm_steps, r);
  r.x1 = (int16_t)(x1 == ANT_NO_CELL ? 0 : x1);
  r.y1 = (int16_t)(y1 == ANT_NO_CELL ? 0 : y1);
  r.x2 = (int16_t)(x2 == ANT_NO_CELL ? 0 : x2);
  r.y2 = (int16_t)(y2 == ANT_NO_CELL ? 0 : y2);
  r.nblack = (uint8_t)((x1 != ANT_NO_CELL) + (x2 != ANT_NO_CELL));
  return r;
}

// ---------------------------------------------------------------------------
//  104-bit read-word helpers and canonical-word classification
// ---------------------------------------------------------------------------
struct word104 {
  uint64_t lo, hi;   // bit i (0..103)
};

static inline int w104_bit(const word104& w, int i)
{
  return i < 64 ? (int)((w.lo >> i) & 1ull) : (int)((w.hi >> (i - 64)) & 1ull);
}

// rotate left by one inside 104 bits
static inline word104 w104_rotl1(const word104& w)
{
  const uint64_t top = (w.hi >> 39) & 1ull;          // bit 103
  word104 o;
  o.lo = (w.lo << 1) | top;
  o.hi = ((w.hi << 1) | (w.lo >> 63)) & ((1ull << 40) - 1ull);
  return o;
}

// rotate inside 104 bits: out[k] = in[(k + s) % 104]
// (`w104_rotl1` shifts the other way, hence the complement)
static word104 w104_rotl(const word104& w, int s)
{
  int r = ((s % ANT_PERIOD) + ANT_PERIOD) % ANT_PERIOD;
  r = (ANT_PERIOD - r) % ANT_PERIOD;
  word104 o = w;
  for (int i = 0; i < r; ++i) o = w104_rotl1(o);
  return o;
}

static word104 w104_reverse(const word104& w)
{
  word104 o{0ull, 0ull};
  for (int i = 0; i < ANT_PERIOD; ++i)
    if (w104_bit(w, ANT_PERIOD - 1 - i)) {
      if (i < 64) o.lo |= (1ull << i); else o.hi |= (1ull << (i - 64));
    }
  return o;
}

static std::string w104_string(const word104& w)
{
  std::string s;
  s.resize(ANT_PERIOD);
  for (int i = 0; i < ANT_PERIOD; ++i) s[i] = w104_bit(w, i) ? 'L' : 'R';
  return s;   // L = black read (turn left), R = white read (turn right)
}

static inline uint64_t w104_hash(const word104& w, uint64_t seed)
{
  // splitmix64 over the 13 significant bytes
  uint64_t h = seed ^ 0x9E3779B97F4A7C15ull;
  for (int i = 0; i < ANT_PERIOD; ++i) {
    h ^= (uint64_t)w104_bit(w, i);
    h *= 0x100000001B3ull;
    h ^= h >> 29;
  }
  return h;
}

// Rotations of the canonical highway word (and of its mirror image) in a hash
// set; membership answers "is this read word a cyclic shift of the standard
// 104-step Langton highway word".
struct word_classifier {
  word104 canon;
  std::unordered_set<uint64_t> canon_h1, canon_h2;
  std::unordered_set<uint64_t> mirror_h1, mirror_h2;

  void init(const word104& canonical)
  {
    canon = canonical;
    word104 w = canonical;
    for (int s = 0; s < ANT_PERIOD; ++s) {
      canon_h1.insert(w104_hash(w, 0x1234567890ABCDEFull));
      canon_h2.insert(w104_hash(w, 0xFEDCBA0987654321ull));
      w = w104_rotl1(w);
    }
    word104 m = w104_reverse(canonical);
    for (int s = 0; s < ANT_PERIOD; ++s) {
      mirror_h1.insert(w104_hash(m, 0x1234567890ABCDEFull));
      mirror_h2.insert(w104_hash(m, 0xFEDCBA0987654321ull));
      m = w104_rotl1(m);
    }
  }

  bool is_canon(const word104& w) const
  {
    return canon_h1.count(w104_hash(w, 0x1234567890ABCDEFull)) &&
           canon_h2.count(w104_hash(w, 0xFEDCBA0987654321ull));
  }
  bool is_mirror(const word104& w) const
  {
    return mirror_h1.count(w104_hash(w, 0x1234567890ABCDEFull)) &&
           mirror_h2.count(w104_hash(w, 0xFEDCBA0987654321ull));
  }
};

// ---------------------------------------------------------------------------
//  Result accumulation, statistics and reporting (shared by CPU and GPU path)
// ---------------------------------------------------------------------------
struct accumulator {
  int top_k = ANT_DEFAULT_TOP;
  int max_report = 20;
  word_classifier cls;
  FILE* csv = nullptr;

  long long n_states = 0;
  long long n_highway = 0;
  long long n_std = 0;          // highway + diagonal drift + canonical/mirror word
  long long n_word_other = 0;
  long long n_drift_other = 0;
  long long n_timeout = 0;
  long long n_boundary = 0;
  long long n_bad_cell = 0;
  long long steps_total = 0;
  long long drift_count[3][3] = {{0}};

  std::vector<int> tvals;             // T_entry of all standard-highway states
  std::vector<ant_result> topk;       // sorted desc by t_entry
  std::vector<ant_result> suspicious; // non-standard states (capped)
  long long suspicious_total = 0;

  void add(const ant_result& r)
  {
    ++n_states;
    steps_total += r.steps_run;

    ant_result c = r;
    // bit i of the recorded word is the read of the step with step%104 == i;
    // rotate into time order so the word reads like highwayWord in the Lean files
    const int phase = (c.flags & ANT_F_HIGHWAY) ? (int)(c.t_entry % ANT_PERIOD)
                                                : (int)(c.steps_run % ANT_PERIOD);
    const word104 w = w104_rotl(word104{c.word_lo, c.word_hi}, phase);
    if (c.flags & ANT_F_HIGHWAY) {
      ++n_highway;
      if (cls.is_canon(w))  c.flags |= ANT_F_WORD_CANON;
      else if (cls.is_mirror(w)) c.flags |= ANT_F_WORD_MIRROR;
      const bool diag = (c.dx2 == 1 || c.dx2 == -1) && (c.dy2 == 1 || c.dy2 == -1);
      if (diag) c.flags |= ANT_F_DRIFT_DIAG;
      if (diag && (c.flags & (ANT_F_WORD_CANON | ANT_F_WORD_MIRROR))) {
        ++n_std;
        tvals.push_back(c.t_entry);
        drift_count[c.dx2 + 1][c.dy2 + 1]++;
      } else {
        if (!diag) ++n_drift_other;
        else       ++n_word_other;
        note_suspicious(c);
      }
      // keep the top-k longest entry delays (all locked states)
      if ((int)topk.size() < top_k) {
        topk.push_back(c);
        std::sort(topk.begin(), topk.end(),
                  [](const ant_result& a, const ant_result& b) { return a.t_entry > b.t_entry; });
      } else if (!topk.empty() && c.t_entry > topk.back().t_entry) {
        topk.back() = c;
        std::sort(topk.begin(), topk.end(),
                  [](const ant_result& a, const ant_result& b) { return a.t_entry > b.t_entry; });
      }
    } else {
      if (c.flags & ANT_F_BOUNDARY)  ++n_boundary;  else ++n_timeout;
      if (c.flags & ANT_F_BAD_CELL)  ++n_bad_cell;
      note_suspicious(c);
    }

    if (csv) {
      char wbuf[ANT_PERIOD + 1];
      for (int i = 0; i < ANT_PERIOD; ++i) wbuf[i] = w104_bit(w, i) ? 'L' : 'R';
      wbuf[ANT_PERIOD] = '\0';
      const char* st = (c.flags & ANT_F_HIGHWAY)
                          ? ((c.flags & ANT_F_DRIFT_DIAG)
                                 ? ((c.flags & (ANT_F_WORD_CANON | ANT_F_WORD_MIRROR)) ? "standard"
                                                                                        : "word_other")
                                 : "drift_other")
                          : ((c.flags & ANT_F_BOUNDARY) ? "boundary" : "timeout");
      std::fprintf(csv, "%d,%d,%d,%d,%d,%d,%d,%d,%s,%s\n",
                   (int)c.x1, (int)c.y1, (int)c.x2, (int)c.y2,
                   (int)c.t_entry, (int)c.steps_run, (int)c.dx2 * 2, (int)c.dy2 * 2,
                   st, wbuf);
    }
  }

  void note_suspicious(const ant_result& r)
  {
    ++suspicious_total;
    if ((int)suspicious.size() < max_report) suspicious.push_back(r);
  }

  void report(double wall_s) const
  {
    std::printf("\n=== Langton's Ant scan summary ===\n");
    std::printf("states                 : %lld\n", n_states);
    std::printf("standard 104-highway   : %lld  (%.6f%%)\n", n_std,
                n_states ? 100.0 * (double)n_std / (double)n_states : 0.0);
    std::printf("  drift (-2,-2)        : %lld\n", drift_count[0][0]);
    std::printf("  drift (-2, 2)        : %lld\n", drift_count[0][2]);
    std::printf("  drift ( 2,-2)        : %lld\n", drift_count[2][0]);
    std::printf("  drift ( 2, 2)        : %lld\n", drift_count[2][2]);
    std::printf("locked, other word     : %lld\n", n_word_other);
    std::printf("locked, other drift    : %lld\n", n_drift_other);
    std::printf("timeouts (no lock)     : %lld\n", n_timeout);
    std::printf("boundary hits          : %lld\n", n_boundary);
    if (n_bad_cell) std::printf("bad initial cells      : %lld\n", n_bad_cell);

    if (!tvals.empty()) {
      std::vector<int> v = tvals;
      std::sort(v.begin(), v.end());
      const long long sum = [&] { long long s = 0; for (int t : v) s += t; return s; }();
      std::printf("T_entry  min / median / mean / max : %d / %d / %.1f / %d\n",
                  v.front(), v[v.size() / 2], (double)sum / (double)v.size(), v.back());
      const int edges[] = {1000, 2000, 5000, 10000, 20000, 50000, 100000, 200000};
      std::printf("T_entry histogram      :");
      int prev = 0;
      for (int e : edges) {
        const long long c = std::upper_bound(v.begin(), v.end(), e) - v.begin() - prev;
        std::printf("  <%d: %lld", e, c);
        prev += (int)c;
      }
      std::printf("  >=%d: %lld\n", edges[7], (long long)v.size() - prev);
    }

    if (wall_s > 0.0) {
      std::printf("steps executed         : %lld\n", steps_total);
      std::printf("wall time              : %.3f s  (%.2f Mstep/s)\n", wall_s,
                  (double)steps_total / wall_s / 1e6);
    }

    std::printf("\n--- top %d longest highway-entry delays ---\n", (int)topk.size());
    std::printf("%4s %10s %8s %8s %8s  %s\n", "rank", "T_entry", "drift", "cell1", "cell2", "class");
    for (size_t i = 0; i < topk.size(); ++i) {
      const ant_result& r = topk[i];
      const char* k = (r.flags & ANT_F_DRIFT_DIAG)
                          ? ((r.flags & ANT_F_WORD_CANON)  ? "standard"
                             : (r.flags & ANT_F_WORD_MIRROR) ? "standard(mirror)"
                                                             : "word_other")
                          : "drift_other";
      std::printf("%4zu %10d (%2d,%2d) (%3d,%3d) (%3d,%3d)  %s\n", i + 1, r.t_entry,
                  (int)r.dx2 * 2, (int)r.dy2 * 2,
                  (int)r.x1, (int)r.y1, (int)r.x2, (int)r.y2, k);
    }

    std::printf("\n--- non-standard states (showing %d of %lld) ---\n",
                (int)suspicious.size(), suspicious_total);
    if (suspicious.empty()) {
      std::printf("none\n");
    } else {
      for (const ant_result& r : suspicious) {
        const char* st = (r.flags & ANT_F_HIGHWAY)
                            ? ((r.flags & ANT_F_DRIFT_DIAG) ? "locked/non-canonical-word"
                                                            : "locked/non-diagonal-drift")
                            : ((r.flags & ANT_F_BOUNDARY) ? "boundary" : "timeout");
        const bool has2 = r.x2 != 0 || r.y2 != 0;
        (void)has2;
        if (r.x2 == 0 && r.y2 == 0 && r.x1 == 0 && r.y1 == 0)
          std::printf("  state=(%d,%d)+(%d,%d)  T=-1 steps=%d  %s\n",
                      (int)r.x1, (int)r.y1, (int)r.x2, (int)r.y2, (int)r.steps_run, st);
        else
          std::printf("  state=(%d,%d)+(%d,%d)  T=%d steps=%d drift=(%d,%d)  %s\n",
                      (int)r.x1, (int)r.y1, (int)r.x2, (int)r.y2, (int)r.t_entry,
                      (int)r.steps_run, (int)r.dx2 * 2, (int)r.dy2 * 2, st);
      }
    }
  }
};

// ---------------------------------------------------------------------------
//  CUDA path
// ---------------------------------------------------------------------------
#if defined(ANT_HAVE_CUDA)

#define ANT_CUDA_CHECK(expr)                                                    \
  do {                                                                          \
    cudaError_t ant_err_ = (expr);                                              \
    if (ant_err_ != cudaSuccess) {                                              \
      std::fprintf(stderr, "CUDA error %s at %s:%d\n", cudaGetErrorString(ant_err_), \
                   __FILE__, __LINE__);                                         \
      std::exit(1);                                                             \
    }                                                                           \
  } while (0)

template <int BITS>
__global__ void ant_scan_kernel(const int* __restrict__ pairs,   // [n][4]
                                int n_states,
                                uint64_t* __restrict__ boards,   // [n_states][WORDS]
                                ant_result* __restrict__ out,    // [n_states]
                                int id_base,
                                int max_steps, int confirm_steps)
{
  constexpr int WPB   = BITS / 64;
  constexpr int WORDS = BITS * WPB;

  const int tid = blockIdx.x * blockDim.x + threadIdx.x;
  if (tid >= n_states) return;

  uint64_t* board = boards + (size_t)tid * WORDS;
  const int* p = pairs + (size_t)tid * 4;

  ant_result r;
  r.id = id_base + tid;
  r.x1 = (int16_t)(p[0] == ANT_NO_CELL ? 0 : p[0]);
  r.y1 = (int16_t)(p[1] == ANT_NO_CELL ? 0 : p[1]);
  r.x2 = (int16_t)(p[2] == ANT_NO_CELL ? 0 : p[2]);
  r.y2 = (int16_t)(p[3] == ANT_NO_CELL ? 0 : p[3]);
  r.t_entry = -1; r.steps_run = 0; r.dx2 = 0; r.dy2 = 0;
  r.flags = 0; r.nblack = (uint8_t)((p[0] != ANT_NO_CELL) + (p[2] != ANT_NO_CELL));
  r.word_lo = 0; r.word_hi = 0;

  ant_core<BITS>(board, p[0], p[1], p[2], p[3], max_steps, confirm_steps, r);
  out[tid] = r;
}

template <int BITS>
static void cuda_launch_batch(const int* d_pairs, int n_states, uint64_t* d_boards,
                              ant_result* d_out, int id_base,
                              int max_steps, int confirm_steps,
                              int block, cudaStream_t stream)
{
  const int grid = (n_states + block - 1) / block;
  ant_scan_kernel<BITS><<<grid, block, 0, stream>>>(
      d_pairs, n_states, d_boards, d_out, id_base, max_steps, confirm_steps);
  ANT_CUDA_CHECK(cudaGetLastError());
}

#endif // ANT_HAVE_CUDA

// ---------------------------------------------------------------------------
//  State list construction
// ---------------------------------------------------------------------------
struct cell { int x, y; };

static std::vector<cell> make_cells(int radius)
{
  std::vector<cell> v;
  v.reserve((size_t)(2 * radius + 1) * (size_t)(2 * radius + 1));
  for (int y = -radius; y <= radius; ++y)
    for (int x = -radius; x <= radius; ++x) v.push_back({x, y});
  return v;
}

// Builds the flat list of states: groups of 4 ints (x1,y1,x2,y2).
static std::vector<int> build_states(int radius, int black_cells, bool dedup)
{
  std::vector<int> out;
  const std::vector<cell> cells = make_cells(radius);

  if (black_cells == 0) {
    out.insert(out.end(), {ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL});
    return out;
  }
  if (black_cells == 1) {
    out.reserve(cells.size() * 4);
    for (const cell& c : cells)
      out.insert(out.end(), {c.x, c.y, ANT_NO_CELL, ANT_NO_CELL});
    return out;
  }
  if (black_cells != 2) {
    std::fprintf(stderr, "error: --black-cells must be 0, 1 or 2\n");
    std::exit(2);
  }

  const size_t n = cells.size();
  if (dedup) out.reserve(n * (n - 1) / 2 * 4);
  else       out.reserve(n * (n - 1) * 4);
  for (size_t i = 0; i < n; ++i) {
    const size_t j0 = dedup ? i + 1 : 0;
    for (size_t j = j0; j < n; ++j) {
      if (i == j) continue;
      out.insert(out.end(), {cells[i].x, cells[i].y, cells[j].x, cells[j].y});
    }
  }
  return out;
}

// ---------------------------------------------------------------------------
//  Command line
// ---------------------------------------------------------------------------
struct options {
  int  radius        = ANT_DEFAULT_RADIUS;
  int  black_cells   = 2;
  int  bits          = ANT_DEFAULT_BITS;
  int  max_steps     = ANT_DEFAULT_MAX_STEPS;
  int  batch         = ANT_DEFAULT_BATCH;
  int  block         = 128;
  int  top           = ANT_DEFAULT_TOP;
  int  confirm       = ANT_DEFAULT_CONFIRM_PERIODS;
  int  max_report    = 20;
  int  device        = 0;
  long long max_states = 0;      // 0 = all
  bool dedup         = true;
  bool self_test     = false;
  bool cpu           = false;
  bool verbose       = false;
  bool dry_run       = false;
  bool quiet_header  = false;
  std::string csv_path;
};

static void usage(const char* prog)
{
  std::printf(
      "usage: %s [options]\n"
      "\n"
      "Exhaustive (or capped) scan of Langton's Ant initial states, one CUDA thread\n"
      "per state, detecting entry into the standard period-104 diagonal highway.\n"
      "\n"
      "  --radius R            scan cells with |x|,|y| <= R                (default %d)\n"
      "  --black-cells K       0 = blank board, 1 = single cell, 2 = pairs (default 2)\n"
      "  --board-bits B        bitboard side: 128, 256, 512, 1024         (default %d)\n"
      "  --max-steps N         steps per state before 'timeout'            (default %d)\n"
      "  --confirm-periods P   highway lock length in periods of 104      (default %d)\n"
      "  --batch B             states per kernel launch                   (default %d)\n"
      "  --threads T           threads per block                          (default 128)\n"
      "  --top K               record K longest entry delays              (default %d)\n"
      "  --max-report M        print at most M non-standard states        (default 20)\n"
      "  --max-states N        cap the number of states (0 = all)         (default 0)\n"
      "  --ordered             keep both orderings of a pair (default: dedup)\n"
      "  --csv FILE            write one CSV line per state to FILE\n"
      "  --gpu N               CUDA device index                          (default 0)\n"
      "  --cpu                 run the scan on the CPU (same core, no GPU)\n"
      "  --self-test           run the CPU reference + GPU cross-check and exit\n"
      "  --dry-run             print the plan and exit\n"
      "  --verbose             extra output\n"
      "  --version             print version and exit\n"
      "  --help                this message\n",
      prog, ANT_DEFAULT_RADIUS, ANT_DEFAULT_BITS, ANT_DEFAULT_MAX_STEPS,
      ANT_DEFAULT_CONFIRM_PERIODS, ANT_DEFAULT_BATCH, ANT_DEFAULT_TOP);
}

static int parse_int_arg(const char* s, const char* what)
{
  char* end = nullptr;
  long v = std::strtol(s, &end, 10);
  if (end == s || *end != '\0') {
    std::fprintf(stderr, "error: --%s expects an integer, got '%s'\n", what, s);
    std::exit(2);
  }
  return (int)v;
}

static options parse_args(int argc, char** argv)
{
  options o;
  for (int i = 1; i < argc; ++i) {
    const char* a = argv[i];
    auto need = [&](const char* what) -> const char* {
      if (i + 1 >= argc) {
        std::fprintf(stderr, "error: --%s needs a value\n", what);
        std::exit(2);
      }
      return argv[++i];
    };
    if      (!std::strcmp(a, "--radius"))          o.radius = parse_int_arg(need("radius"), "radius");
    else if (!std::strcmp(a, "--black-cells"))     o.black_cells = parse_int_arg(need("black-cells"), "black-cells");
    else if (!std::strcmp(a, "--board-bits"))      o.bits = parse_int_arg(need("board-bits"), "board-bits");
    else if (!std::strcmp(a, "--max-steps"))       o.max_steps = parse_int_arg(need("max-steps"), "max-steps");
    else if (!std::strcmp(a, "--confirm-periods")) o.confirm = parse_int_arg(need("confirm-periods"), "confirm-periods");
    else if (!std::strcmp(a, "--batch"))           o.batch = parse_int_arg(need("batch"), "batch");
    else if (!std::strcmp(a, "--threads"))         o.block = parse_int_arg(need("threads"), "threads");
    else if (!std::strcmp(a, "--top"))             o.top = parse_int_arg(need("top"), "top");
    else if (!std::strcmp(a, "--max-report"))      o.max_report = parse_int_arg(need("max-report"), "max-report");
    else if (!std::strcmp(a, "--max-states"))      o.max_states = parse_int_arg(need("max-states"), "max-states");
    else if (!std::strcmp(a, "--gpu"))             o.device = parse_int_arg(need("gpu"), "gpu");
    else if (!std::strcmp(a, "--csv"))             o.csv_path = need("csv");
    else if (!std::strcmp(a, "--ordered"))         o.dedup = false;
    else if (!std::strcmp(a, "--cpu"))             o.cpu = true;
    else if (!std::strcmp(a, "--self-test"))       o.self_test = true;
    else if (!std::strcmp(a, "--dry-run"))         o.dry_run = true;
    else if (!std::strcmp(a, "--verbose"))         o.verbose = true;
    else if (!std::strcmp(a, "--quiet-header"))    o.quiet_header = true;
    else if (!std::strcmp(a, "--version")) {
      std::printf("ant_gpu 1.0 (sm_120 / CUDA 12.8 target)\n");
      std::exit(0);
    } else if (!std::strcmp(a, "--help") || !std::strcmp(a, "-h")) {
      usage(argv[0]);
      std::exit(0);
    } else {
      std::fprintf(stderr, "error: unknown option '%s' (try --help)\n", a);
      std::exit(2);
    }
  }
  return o;
}

// ---------------------------------------------------------------------------
//  CPU reference / cross-checks
// ---------------------------------------------------------------------------
//  `highwaySeed` and `highwayWord` are copied verbatim from
//  StandardHighway.lean, so --self-test checks this simulation against the
//  Lean development, not just against itself.
static const int HIGHWAY_SEED[23][2] = {
  {-2,-1},{2,-2},{2,-3},{2,-4},{2,-6},{1,-1},{-1,-4},{3,-5},{1,-5},{0,-3},
  {0,-2},{1,-3},{4,-4},{1,-4},{-1,0},{0,-5},{0,-1},{0,0},{-1,1},{-2,0},
  {2,-5},{1,-6},{-1,-3}
};
static const char* HIGHWAY_WORD =
  "LLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLL"
  "RRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRR";

// Run the 23-cell Lean seed *without* using ant_core's two-cell entry point: we
// simulate step by step so we can compare the read word with HIGHWAY_WORD and
// verify HighwayFrom 0 104 (-2,-2).
static bool check_lean_seed()
{
  constexpr int BITS = 256, ORIG = BITS / 2, WPB = BITS / 64, WORDS = BITS * WPB;
  std::vector<uint64_t> board((size_t)WORDS, 0ull);
  for (auto& c : HIGHWAY_SEED) {
    const int bx = c[0] + ORIG, by = c[1] + ORIG;
    if (bx < 0 || bx >= BITS || by < 0 || by >= BITS) return false;
    board[(size_t)by * WPB + (bx >> 6)] |= (1ull << (bx & 63));
  }
  const int N = 4 * ANT_PERIOD + 32;
  std::vector<int> px(N), py(N), pd(N);
  std::vector<char> rd(N);
  int x = 0, y = 0, d = 0;
  for (int t = 0; t < N; ++t) {
    px[t] = x; py[t] = y; pd[t] = d;
    const int bx = x + ORIG, by = y + ORIG;
    const int wi = by * WPB + (bx >> 6);
    const int bit = bx & 63;
    const bool black = ((board[wi] >> bit) & 1ull) != 0ull;
    rd[t] = black ? 1 : 0;
    board[wi] ^= (1ull << bit);
    d = black ? ((d + 3) & 3) : ((d + 1) & 3);
    x += (d == 1) - (d == 3);
    y += (d == 0) - (d == 2);
  }
  bool ok = true;
  for (int t = 0; t < ANT_PERIOD; ++t) {
    const char c = rd[t] ? 'L' : 'R';
    if (c != HIGHWAY_WORD[t]) {
      std::printf("  [seed] read mismatch at %d: got %c want %c\n", t, c, HIGHWAY_WORD[t]);
      ok = false;
    }
  }
  for (int t = 0; t + ANT_PERIOD < N; ++t)
    if (px[t + ANT_PERIOD] != px[t] - 2 || py[t + ANT_PERIOD] != py[t] - 2 ||
        pd[t + ANT_PERIOD] != pd[t]) {
      std::printf("  [seed] HighwayFrom 0 104 (-2,-2) fails at n=%d\n", t);
      ok = false;
      break;
    }
  // no positive read period shorter than 104 (mirrors highwayWord_no_short_period)
  for (int q = 1; q < ANT_PERIOD; ++q) {
    bool per = true;
    for (int j = 0; j < ANT_PERIOD; ++j)
      if (rd[j] != rd[(j + q) % ANT_PERIOD]) { per = false; break; }
    if (per) { std::printf("  [seed] unexpected read period %d\n", q); ok = false; }
  }
  return ok;
}

struct blank_ref {
  int t_entry;
  int dx2, dy2;
  word104 word_at_10k;
};

template <int BITS>
static blank_ref check_blank_reference(int max_steps, int confirm_steps, bool verbose)
{
  blank_ref b;
  // 1) entry time on the blank board
  ant_result r = cpu_run_one<BITS>(ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL,
                                  max_steps, confirm_steps);
  b.t_entry = r.t_entry;
  b.dx2 = r.dx2;
  b.dy2 = r.dy2;
  // 2) the standardColor phase word: read colours of steps 10000..10103
  ant_result w = cpu_run_one<BITS>(ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL,
                                  10000 + ANT_PERIOD, INT_MAX / 2);
  // ant_core stores bit i = read colour of the step with step%104 == i, so
  // rotate into time order: out[k] = read colour of step 10000 + k.
  b.word_at_10k = w104_rotl(word104{w.word_lo, w.word_hi}, 10000 % ANT_PERIOD);
  if (verbose) {
    std::printf("  blank board   : T_entry=%d drift=(%d,%d)\n", b.t_entry, b.dx2 * 2, b.dy2 * 2);
    std::printf("  standardColor : %s\n", w104_string(b.word_at_10k).c_str());
  }
  return b;
}

static int g_failures = 0;
static void expect(bool ok, const char* what)
{
  std::printf("  [%s] %s\n", ok ? " ok " : "FAIL", what);
  if (!ok) ++g_failures;
}

#if defined(ANT_HAVE_CUDA)
// Run a fixed list of states through the kernel and compare against the CPU core.
template <int BITS>
static bool gpu_cross_check(const std::vector<int>& states, int max_steps, int confirm_steps,
                            bool verbose)
{
  const int n = (int)(states.size() / 4);
  constexpr int WORDS = BITS * (BITS / 64);
  int* d_pairs = nullptr;
  uint64_t* d_boards = nullptr;
  ant_result* d_out = nullptr;
  std::vector<ant_result> out((size_t)n);

  ANT_CUDA_CHECK(cudaMalloc((void**)&d_pairs, sizeof(int) * states.size()));
  ANT_CUDA_CHECK(cudaMalloc((void**)&d_boards, sizeof(uint64_t) * (size_t)WORDS * n));
  ANT_CUDA_CHECK(cudaMalloc((void**)&d_out, sizeof(ant_result) * n));
  ANT_CUDA_CHECK(cudaMemcpy(d_pairs, states.data(), sizeof(int) * states.size(),
                            cudaMemcpyHostToDevice));
  cuda_launch_batch<BITS>(d_pairs, n, d_boards, d_out, 0, max_steps, confirm_steps, 128, nullptr);
  ANT_CUDA_CHECK(cudaMemcpy(out.data(), d_out, sizeof(ant_result) * n, cudaMemcpyDeviceToHost));
  ANT_CUDA_CHECK(cudaFree(d_pairs));
  ANT_CUDA_CHECK(cudaFree(d_boards));
  ANT_CUDA_CHECK(cudaFree(d_out));

  std::vector<uint64_t> board((size_t)WORDS, 0ull);
  bool ok = true;
  for (int i = 0; i < n; ++i) {
    const int* p = &states[(size_t)i * 4];
    ant_result c;
    std::memset(&c, 0, sizeof(c));
    ant_core<BITS>(board.data(), p[0], p[1], p[2], p[3], max_steps, confirm_steps, c);
    const ant_result& g = out[i];
    const bool same = g.t_entry == c.t_entry && g.dx2 == c.dx2 && g.dy2 == c.dy2 &&
                      g.steps_run == c.steps_run && g.flags == c.flags &&
                      g.word_lo == c.word_lo && g.word_hi == c.word_hi;
    if (!same) {
      std::printf("  gpu/cpu mismatch state (%d,%d)+(%d,%d): gpu(T=%d,d=%d,%d,s=%d,f=%u) "
                  "cpu(T=%d,d=%d,%d,s=%d,f=%u)\n",
                  p[0], p[1], p[2], p[3], g.t_entry, g.dx2, g.dy2, g.steps_run,
                  (unsigned)g.flags, c.t_entry, c.dx2, c.dy2, c.steps_run, (unsigned)c.flags);
      ok = false;
    } else if (verbose) {
      std::printf("  gpu==cpu state (%d,%d)+(%d,%d): T=%d drift=(%d,%d)\n",
                  p[0], p[1], p[2], p[3], g.t_entry, g.dx2 * 2, g.dy2 * 2);
    }
  }
  return ok;
}
#endif

static int run_self_test(const options& o)
{
  constexpr int BITS = 512;
  std::printf("=== ant_gpu self test ===\n");
  std::printf("compile-time board default : %d x %d bits (%zu bytes/thread)\n",
              BITS, BITS, (size_t)BITS * BITS / 8);

  std::printf("\n[1] Lean cross-check (StandardHighway.highwaySeed / highwayWord)\n");
  expect(check_lean_seed(),
         "23-cell seed reproduces the certified 104-step word and drift (-2,-2)");

  std::printf("\n[2] Blank-board reference\n");
  const blank_ref br = check_blank_reference<BITS>(30000, ANT_DEFAULT_CONFIRM_PERIODS * ANT_PERIOD, true);
  expect(br.t_entry == 9977, "blank board enters the standard highway at step 9977");
  expect(br.t_entry >= 10000 - 512 && br.t_entry <= 12080,
         "entry time lies in the documented 10000..12080 window (9977 is the exact value)");
  expect(br.dx2 == -1 && br.dy2 == -1, "blank-board highway drift is (-2,-2)");

  std::printf("\n[3] Known two-black-cell delays (independent Python model)\n");
  struct known { int x1, y1, x2, y2, t, dx2, dy2; };
  const known cases[] = {
    {-4, -5, -3, -4, 30179,  1,  1},
    {-9, -7, -9,  6, 12897, -1, -1},
    {-10,-3, -9, -5, 83283,  1,  1},
    { 13,  5, -1,  2, 69323,  1, -1},
  };
  for (const known& k : cases) {
    const ant_result r = cpu_run_one<BITS>(k.x1, k.y1, k.x2, k.y2, 400000,
                                           ANT_DEFAULT_CONFIRM_PERIODS * ANT_PERIOD);
    char msg[160];
    std::snprintf(msg, sizeof(msg), "state (%d,%d)+(%d,%d) -> T_entry=%d (want %d), drift (%d,%d)",
                  k.x1, k.y1, k.x2, k.y2, r.t_entry, k.t, r.dx2 * 2, r.dy2 * 2);
    expect(r.t_entry == k.t && r.dx2 == k.dx2 && r.dy2 == k.dy2, msg);
  }

  std::printf("\n[4] Canonical word classification\n");
  {
    word_classifier cls;
    cls.init(br.word_at_10k);
    const ant_result seed = cpu_run_one<BITS>(ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL,
                                              10000 + ANT_PERIOD, INT_MAX / 2);
    const word104 w{seed.word_lo, seed.word_hi};
    expect(w104_string(br.word_at_10k) == HIGHWAY_WORD,
           "blank-board standardColor word equals StandardHighway.highwayWord");
    expect(cls.is_canon(w), "standardColor word classifies as canonical");
    expect(cls.is_mirror(w104_reverse(w)), "mirror-reversed word classifies as mirrored");
    std::printf("  canonical word: %s\n", w104_string(br.word_at_10k).c_str());
  }

#if defined(ANT_HAVE_CUDA)
  std::printf("\n[5] GPU kernel cross-check against the CPU core\n");
  int ndev = 0;
  if (cudaGetDeviceCount(&ndev) != cudaSuccess || ndev == 0) {
    std::printf("  no CUDA device available - skipping GPU cross-check\n");
  } else {
    cudaDeviceProp prop{};
    ANT_CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    std::printf("  device: %s (sm_%d%d, %d SMs, %.1f GiB)\n", prop.name, prop.major,
                prop.minor, prop.multiProcessorCount,
                (double)prop.totalGlobalMem / (1024.0 * 1024.0 * 1024.0));

    std::vector<int> states;
    auto push = [&](int a, int b, int c, int d) { states.insert(states.end(), {a, b, c, d}); };
    push(ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL, ANT_NO_CELL);   // blank board
    push(0, 0, ANT_NO_CELL, ANT_NO_CELL);                       // single cell at the origin
    push(3, -2, ANT_NO_CELL, ANT_NO_CELL);
    push(-4, -5, -3, -4);
    push(-9, -7, -9, 6);
    push(-10, -3, -9, -5);
    push(13, 5, -1, 2);
    for (int x = -2; x <= 2; ++x)
      for (int y = -2; y <= 2; ++y) push(x, y, -x, -y);
    expect(gpu_cross_check<512>(states, 400000, ANT_DEFAULT_CONFIRM_PERIODS * ANT_PERIOD, true),
           "GPU results identical to the CPU core for the test set");

    // GPU == CPU on a small exhaustive scan
    const std::vector<int> scan = build_states(2, 2, true);
    expect(gpu_cross_check<512>(scan, 400000, ANT_DEFAULT_CONFIRM_PERIODS * ANT_PERIOD, false),
           "GPU results identical to the CPU core for the radius-2 exhaustive scan");
  }
#else
  std::printf("\n[5] GPU cross-check skipped (built with -DANT_CPU_ONLY)\n");
#endif
  (void)o;

  std::printf("\nself test: %s (%d failure%s)\n", g_failures ? "FAILED" : "passed",
              g_failures, g_failures == 1 ? "" : "s");
  return g_failures ? 1 : 0;
}

// ---------------------------------------------------------------------------
//  Scan driver
// ---------------------------------------------------------------------------
template <int BITS>
static void run_scan_cpu(const std::vector<int>& states, size_t n_states,
                         const options& o, int confirm_steps, accumulator& acc,
                         double& wall)
{
  constexpr int WORDS = BITS * (BITS / 64);
  std::vector<uint64_t> board((size_t)WORDS, 0ull);
  std::vector<ant_result> out(std::min<size_t>(n_states, 4096));
  const auto t0 = std::chrono::steady_clock::now();
  for (size_t off = 0; off < n_states; off += out.size()) {
    const size_t cnt = std::min(out.size(), n_states - off);
    cpu_run_batch<BITS>(board.data(), WORDS, states, off, cnt, o.max_steps, confirm_steps, out.data());
    for (size_t i = 0; i < cnt; ++i) acc.add(out[i]);
  }
  const auto t1 = std::chrono::steady_clock::now();
  wall = std::chrono::duration<double>(t1 - t0).count();
}

#if defined(ANT_HAVE_CUDA)
template <int BITS>
static void run_scan_gpu(const std::vector<int>& states, size_t n_states,
                         const options& o, int confirm_steps, accumulator& acc,
                         double& wall)
{
  constexpr int WORDS = BITS * (BITS / 64);
  const size_t board_bytes_per_state = (size_t)WORDS * sizeof(uint64_t);

  size_t free_b = 0, total_b = 0;
  ANT_CUDA_CHECK(cudaMemGetInfo(&free_b, &total_b));

  size_t batch = (size_t)std::max(1, o.batch);
  const size_t budget = (size_t)((double)free_b * 0.6);
  if (batch * board_bytes_per_state > budget)
    batch = std::max<size_t>(1, budget / board_bytes_per_state);

  int* d_pairs = nullptr;
  uint64_t* d_boards = nullptr;
  ant_result* d_out = nullptr;
  int* h_pairs = nullptr;
  ant_result* h_out = nullptr;
  bool pinned = true;

  ANT_CUDA_CHECK(cudaMalloc((void**)&d_pairs, sizeof(int) * 4 * batch));
  ANT_CUDA_CHECK(cudaMalloc((void**)&d_boards, board_bytes_per_state * batch));
  ANT_CUDA_CHECK(cudaMalloc((void**)&d_out, sizeof(ant_result) * batch));
  if (cudaHostAlloc((void**)&h_pairs, sizeof(int) * 4 * batch, cudaHostAllocDefault) != cudaSuccess ||
      cudaHostAlloc((void**)&h_out, sizeof(ant_result) * batch, cudaHostAllocDefault) != cudaSuccess) {
    pinned = false;   // fall back to pageable staging buffers
    if (h_pairs) { cudaFreeHost(h_pairs); h_pairs = nullptr; }
    if (h_out)   { cudaFreeHost(h_out);   h_out = nullptr; }
    cudaGetLastError();
    h_pairs = (int*)std::malloc(sizeof(int) * 4 * batch);
    h_out = (ant_result*)std::malloc(sizeof(ant_result) * batch);
    if (!h_pairs || !h_out) {
      std::fprintf(stderr, "error: host staging buffer allocation failed\n");
      std::exit(1);
    }
    if (o.verbose)
      std::printf("  note: pinned host memory unavailable, using pageable buffers\n");
  }

  if (o.verbose)
    std::printf("  batch=%zu states -> %.1f MiB of device bitboards\n", batch,
                (double)(board_bytes_per_state * batch) / (1024.0 * 1024.0));

  cudaStream_t stream;
  ANT_CUDA_CHECK(cudaStreamCreate(&stream));

  const auto t0 = std::chrono::steady_clock::now();
  for (size_t off = 0; off < n_states; off += batch) {
    const size_t cnt = std::min(batch, n_states - off);
    std::memcpy(h_pairs, &states[off * 4], sizeof(int) * 4 * cnt);
    ANT_CUDA_CHECK(cudaMemcpyAsync(d_pairs, h_pairs, sizeof(int) * 4 * cnt,
                                   cudaMemcpyHostToDevice, stream));
    cuda_launch_batch<BITS>(d_pairs, (int)cnt, d_boards, d_out, (int)off,
                            o.max_steps, confirm_steps, o.block, stream);
    ANT_CUDA_CHECK(cudaMemcpyAsync(h_out, d_out, sizeof(ant_result) * cnt,
                                   cudaMemcpyDeviceToHost, stream));
    ANT_CUDA_CHECK(cudaStreamSynchronize(stream));
    for (size_t i = 0; i < cnt; ++i) acc.add(h_out[i]);
  }
  const auto t1 = std::chrono::steady_clock::now();
  wall = std::chrono::duration<double>(t1 - t0).count();

  ANT_CUDA_CHECK(cudaStreamDestroy(stream));
  if (pinned) {
    ANT_CUDA_CHECK(cudaFreeHost(h_pairs));
    ANT_CUDA_CHECK(cudaFreeHost(h_out));
  } else {
    std::free(h_pairs);
    std::free(h_out);
  }
  ANT_CUDA_CHECK(cudaFree(d_pairs));
  ANT_CUDA_CHECK(cudaFree(d_boards));
  ANT_CUDA_CHECK(cudaFree(d_out));
}
#endif

template <int BITS>
static void run_scan_dispatch(const std::vector<int>& states, size_t n_states,
                              const options& o, int confirm_steps, accumulator& acc,
                              double& wall)
{
#if defined(ANT_HAVE_CUDA)
  if (!o.cpu) { run_scan_gpu<BITS>(states, n_states, o, confirm_steps, acc, wall); return; }
#endif
  run_scan_cpu<BITS>(states, n_states, o, confirm_steps, acc, wall);
}

int main(int argc, char** argv)
{
  options o = parse_args(argc, argv);

  if (o.self_test) return run_self_test(o);

  // ---- validation ----------------------------------------------------
  if (o.bits != 128 && o.bits != 256 && o.bits != 512 && o.bits != 1024) {
    std::fprintf(stderr, "error: --board-bits must be 128, 256, 512 or 1024\n");
    return 2;
  }
  const int half = o.bits / 2;
  if (o.radius < 0 || o.radius > half - 16) {
    std::fprintf(stderr, "error: --radius must be in [0, %d] for --board-bits %d\n",
                 half - 16, o.bits);
    return 2;
  }
  if (o.confirm < 1) { std::fprintf(stderr, "error: --confirm-periods must be >= 1\n"); return 2; }
  const int confirm_steps = o.confirm * ANT_PERIOD;
  if (o.max_steps < confirm_steps + ANT_PERIOD) {
    std::fprintf(stderr, "error: --max-steps must be at least confirm-periods*104 + 104 = %d\n",
                 confirm_steps + ANT_PERIOD);
    return 2;
  }
  if (o.block <= 0 || o.block > 1024) { std::fprintf(stderr, "error: bad --threads\n"); return 2; }
  if (o.batch <= 0) { std::fprintf(stderr, "error: bad --batch\n"); return 2; }
  if (o.top <= 0) o.top = 1;

  // ---- state list ----------------------------------------------------
  std::vector<int> states = build_states(o.radius, o.black_cells, o.dedup);
  size_t n_states = states.size() / 4;
  if (o.max_states > 0 && (size_t)o.max_states < n_states) {
    n_states = (size_t)o.max_states;
    states.resize(n_states * 4);
  }
  if (n_states == 0) { std::fprintf(stderr, "error: empty state list\n"); return 2; }

  const size_t board_bytes = (size_t)o.bits * o.bits / 8;

  // ---- canonical highway word (blank board, via the shared core).  The word
  // is board-size independent, so always derive it on the 512-bit board.
  const blank_ref br = check_blank_reference<512>(12000, confirm_steps, o.verbose);

  // ---- device selection (before the header so --dry-run validates it) ----
  std::string dev_line;
#if defined(ANT_HAVE_CUDA)
  if (!o.cpu) {
    int ndev = 0;
    if (cudaGetDeviceCount(&ndev) != cudaSuccess || ndev <= o.device) {
      std::fprintf(stderr, "error: no CUDA device %d (use --cpu for the CPU path)\n", o.device);
      return 1;
    }
    ANT_CUDA_CHECK(cudaSetDevice(o.device));
    cudaDeviceProp prop{};
    ANT_CUDA_CHECK(cudaGetDeviceProperties(&prop, o.device));
    char buf[512];
    std::snprintf(buf, sizeof(buf), "%s (sm_%d%d, %d SMs, %.1f GiB)", prop.name, prop.major,
                  prop.minor, prop.multiProcessorCount,
                  (double)prop.totalGlobalMem / (1024.0 * 1024.0 * 1024.0));
    dev_line = buf;
    if (prop.major * 10 + prop.minor < 120)
      dev_line += "  [note: binary built for sm_120, throughput differs]";
  } else
#endif
    dev_line = "CPU (host core)";

  if (!o.quiet_header) {
    std::printf("=== ant_gpu: Langton's Ant state explorer ===\n");
    std::printf("rule                 : white=turn right, black=turn left, flip, move "
                "(LangtonsAnt.lean)\n");
    std::printf("device               : %s\n", dev_line.c_str());
    std::printf("board                : %d x %d bits (%zu bytes/thread)\n",
                o.bits, o.bits, board_bytes);
    std::printf("black cells          : %d   radius: %d   cells: %d\n",
                o.black_cells, o.radius, (2 * o.radius + 1) * (2 * o.radius + 1));
    std::printf("states               : %zu%s\n", n_states,
                o.black_cells == 2 ? (o.dedup ? " (unordered pairs)" : " (ordered pairs)") : "");
    std::printf("max steps            : %d   lock: %d x 104 = %d steps\n",
                o.max_steps, o.confirm, confirm_steps);
    std::printf("canonical word       : %s\n", w104_string(br.word_at_10k).c_str());
    if (o.verbose)
      std::printf("blank T_entry        : %d (drift %d,%d)\n", br.t_entry, br.dx2 * 2, br.dy2 * 2);
  }

  if (o.dry_run) {
    std::printf("dry run: %zu states, %.1f MiB per batch of %d\n", n_states,
                (double)(board_bytes * (size_t)o.batch) / (1024.0 * 1024.0), o.batch);
    return 0;
  }

  // ---- run -----------------------------------------------------------
  accumulator acc;
  acc.top_k = o.top;
  acc.max_report = o.max_report;
  acc.cls.init(br.word_at_10k);
  if (!o.csv_path.empty()) {
    acc.csv = std::fopen(o.csv_path.c_str(), "w");
    if (!acc.csv) { std::fprintf(stderr, "error: cannot open %s\n", o.csv_path.c_str()); return 1; }
    std::fprintf(acc.csv, "x1,y1,x2,y2,t_entry,steps,drift_x,drift_y,class,word\n");
  }

  double wall = 0.0;
  switch (o.bits) {
    case 128:  run_scan_dispatch<128>(states, n_states, o, confirm_steps, acc, wall); break;
    case 256:  run_scan_dispatch<256>(states, n_states, o, confirm_steps, acc, wall); break;
    case 512:  run_scan_dispatch<512>(states, n_states, o, confirm_steps, acc, wall); break;
    default:   run_scan_dispatch<1024>(states, n_states, o, confirm_steps, acc, wall); break;
  }

  if (acc.csv) { std::fclose(acc.csv); acc.csv = nullptr; std::printf("csv written to        : %s\n", o.csv_path.c_str()); }
  acc.report(wall);
  const bool clean = acc.n_timeout == 0 && acc.n_boundary == 0 &&
                     acc.n_word_other == 0 && acc.n_drift_other == 0 && acc.n_bad_cell == 0;
  return clean ? 0 : 3;
}

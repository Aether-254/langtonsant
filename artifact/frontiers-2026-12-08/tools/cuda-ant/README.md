# `ant_gpu` — RTX 5090 CUDA Langton's Ant two-black-cell explorer

Standalone CUDA C++20 program (target: **RTX 5090 / `sm_120` / CUDA 12.8**, one CUDA
thread per initial state) that exhaustively scans **Langton's Ant initial states with
two black cells**, detects entry into the **standard period‑104 diagonal highway**,
reports the top‑50 longest entry delays, and flags every state that does *not* reach
the standard highway inside `--max-steps` steps or that walks off the board.

Files in this directory:

| file | purpose |
| :--- | :--- |
| `ant_gpu.cu` | the whole program (CUDA + host). Also compiles as plain host C++ with `-DANT_CPU_ONLY`. |
| `Makefile` | `make` (GPU, `sm_120`), `make cpu`, `make self-test`, `make run` |
| `README.md` | this file |

No files outside this directory are touched.

---

## 1. Semantics — identical to `LangtonsAnt.lean`

`LangtonsAnt.lean` defines

```lean
def turn (black : Bool) (d : Direction) : Direction :=
  if black then d.left else d.right          -- black = turn left, white = turn right

def step (s : State) : State :=
  let d := turn (s.board s.pos) s.dir
  { board := flip s.board s.pos, pos := move s.pos d, dir := d }
```

with `move north = (x, y+1)`, `east = (x+1, y)`, `south = (x, y-1)`, `west = (x-1, y)`.

`ant_core()` in `ant_gpu.cu` performs exactly

```
read colour -> turn (black left / white right) -> flip the colour -> step forward
```

The ant starts at `(0,0)` heading **north**; all other cells are white. The
`--self-test` mode proves this is right, not just asserts it (section 6).

Highway target (same shape as `LangtonsAnt.HighwayFrom`):

```
exists T v, v ∈ {(±2,±2)} :
    forall n >= T :  pos(n+104) = pos(n) + v  and  dir(n+104) = dir(n)
    and the 104-step read word is the standard Langton highway word
```

`readColor s n = (run s n).board (run s n).pos` (the colour *under* the ant before it
flips it) is the "read word" this program records, so it can be compared directly
with `LangtonsAnt.standardColor` / `StandardHighway.highwayWord`.

---

## 2. Build

```bash
cd scratch-codex/cuda-ant

make                      # nvcc -O3 -std=c++20 -arch=sm_120 ant_gpu.cu -o ant_gpu
make ARCH=sm_90           # Hopper (older toolkits); the kernel is arch-agnostic
make cpu                  # host-only build, no CUDA toolkit needed (--cpu scans)
make self-test            # build + run all checks (needs a GPU for the GPU part)
make run                  # small exhaustive scan, radius 4
```

`make` expands to

```
nvcc -O3 -std=c++20 -arch=sm_120 -lineinfo -Xptxas -O3 ant_gpu.cu -o ant_gpu
```

Minimal invocation form (exactly what the Makefile does):

```bash
nvcc -O3 -arch=sm_120 ant_gpu.cu -o ant_gpu
./ant_gpu --self-test
./ant_gpu --radius 16 --max-steps 200000
```

---

## 3. CLI

```
./ant_gpu [options]

  --radius R            scan cells with |x|,|y| <= R                 (default 8)
  --black-cells K       0 = blank board, 1 = single cell, 2 = pairs  (default 2)
  --board-bits B        bitboard side: 128, 256, 512, 1024           (default 512)
  --max-steps N         steps per state before 'timeout'             (default 200000)
  --confirm-periods P   highway lock length in periods of 104        (default 5)
  --batch B             states per kernel launch                     (default 4096)
  --threads T           threads per block                            (default 128)
  --top K               record K longest entry delays                (default 50)
  --max-report M        print at most M non-standard states          (default 20)
  --max-states N        cap the number of states (0 = all)           (default 0)
  --ordered             keep both orderings of a pair (default: deduplicated)
  --csv FILE            one CSV line per state (state, T_entry, drift, class, word)
  --gpu N               CUDA device index                            (default 0)
  --cpu                 run the scan on the CPU (same core, no GPU)
  --self-test           CPU reference + GPU cross-check, then exit
  --dry-run             print the plan and exit
  --verbose  --quiet-header  --version  --help
```

Exit status: `0` all states reached the standard highway, `3` at least one timeout /
boundary / non-standard lock (still a successful run), `1`/`2` runtime or usage error.

### Examples

```bash
# 1. Exhaustive scan, cells in [-8,8]^2: 289 cells -> 41,616 unordered pairs
./ant_gpu --radius 8 --max-steps 200000 --top 50

# 2. Wider campaign: 1089 cells -> 592,296 states, 200k step budget
./ant_gpu --radius 16 --max-steps 200000 --batch 8192 --csv r16.csv

# 3. Long-delay hunt (states beyond the default budget become 'timeout' flags)
./ant_gpu --radius 16 --max-steps 5000000 --top 100

# 4. Cross-check any run against the CPU core (slow but bit-identical)
./ant_gpu --radius 3 --cpu

# 5. Single-cell / blank reference scans (match the `SingleBlack*` Lean modules)
./ant_gpu --black-cells 1 --radius 12 --max-steps 200000
./ant_gpu --black-cells 0
```

---

## 4. Design

### 4.1 One thread per initial state

```
grid  = ceil(n_states / block)
block = --threads (128)
thread tid  ->  state tids,  private bitboard boards + tid*WORDS
```

Each thread runs the whole simulation of its own state in registers/local memory and
writes one 40-byte `ant_result`. States are produced in batches (`--batch`) so the
device bitboard pool is bounded; the host streams `pairs -> kernel -> results` per
batch and folds each batch into the running statistics (so an 8.9M-state `--radius 32`
campaign needs no more device memory than a single batch).

Nothing is shared between threads: no atomics, no inter-thread communication, no
reduction in the kernel — the top‑50 / failure bookkeeping happens on the host while
the next batch is in flight.

### 4.2 Bitboard layout

```
BITS x BITS bits, row major, WPB = BITS/64 words per row
cell (x,y)  ->  bit (x+ORIG)&63  of  word  (y+ORIG)*WPB + ((x+ORIG)>>6)
ORIG = BITS/2, so the ant starts in the middle and the transient has room
```

* 512 bits/row = 8 words = exactly **one 64-byte cache line per row**: a vertical move
  touches one line, a horizontal move hits the same line for up to 64 steps.
* A one-word **write-back cache** (`wcur`, `wcur_i`) keeps the current word in a
  register, so runs of steps inside one word cost zero memory traffic.
* Rows outside the ant's neighbourhood are never touched (they are only cleared once).

### 4.3 Highway detector (no board dumps, one pass)

Per thread, a 104-entry ring keeps `(pos, dir, read colour)` of the last 104 steps:

```c
ring_pos[104]  // (x+ORIG) | (y+ORIG)<<16     4 B
ring_dir[104]  // direction                   1 B
rlo, rhi       // 104 read bits, kept in registers as two uint64
```

At every step `t >= 104` the current state is compared with the state at `t-104`:

```
match  <=>  pos(t) - pos(t-104) ∈ {(±2,±2)}
            dir(t) == dir(t-104)
            read(t) == read(t-104)          // read word really has period 104
```

One match at step `t` certifies the highway statement for `n = t-104`;
`confirm` consecutive matches with a constant drift certify `confirm` consecutive
`n` values, and the reported entry time is the first certified `n`:

```
T_entry = (first matching step) - 104
```

with `confirm-periods = 5` (520 steps ≈ 5 highway periods) by default. Because a real
highway never breaks, the *first* certified `n` equals the true entry time; this was
checked against an independent brute-force model on sampled states (section 6).

`--confirm-periods 1` is available for speed, `--confirm-periods 10+` for paranoia.

### 4.4 Word classification (standard vs. something else)

The kernel reports the last 104 read bits. The host rotates them into time order and
asks whether they are a cyclic shift of the canonical 104-bit highway word taken from
the **blank board** (`LangtonsAnt.standardColor (10000 + phase)`), or of its mirror
image. Classification:

| flags | meaning |
| :--- | :--- |
| `locked, diagonal drift, canonical/mirror word` | **standard 104-step highway** |
| `locked, other word` | 104-periodic diagonal drift but a non-standard read word |
| `locked, other drift` | period-104 lock with a non-diagonal drift (e.g. axial) |
| `timeout` | no lock within `--max-steps` |
| `boundary` | ant left the allocated bitboard |

Only the first class is counted as "standard"; the others are printed as
non-standard states, which is exactly the "flag anything unusual" requirement.

### 4.5 Duplicate reduction

Two-black-cell states are enumerated as **unordered** pairs (`C(n,2)` states, the
`--ordered` flag keeps both orders). No further symmetry folding is applied, and that
is deliberate: with the initial heading fixed to north, a 90°/180° rotation or a
reflection maps a north-heading state to a state with a *different* initial heading
(or to a colour-complemented board, which is not a two-black-cell state), so those
images are genuinely different states of this scan, not duplicates. `C(n,2)` therefore
is the correct exhaustive count.

### 4.6 Memory footprint per thread

| `--board-bits` | bitboard | ring | result | valid coordinate range |
| ---: | ---: | ---: | ---: | :--- |
| 128 | 2 KiB | 520 B | 40 B | ±64 |
| 256 | 8 KiB | 520 B | 40 B | ±128 |
| **512** (default) | **32 KiB** | **520 B** | **40 B** | **±256** |
| 1024 | 128 KiB | 520 B | 40 B | ±512 |

Device pool per batch = `batch × bitboard`; the default `--batch 4096` with
`--board-bits 512` is **128 MiB** of private bitboards (plus ~160 KiB of results and
pair staging). The batch size is automatically clamped to 60 % of the free device
memory, so the tool always starts.

Empirically the largest pre-highway transient observed over sampled two-black-cell
states with cells in `[-16,16]^2` stayed inside `|x|,|y| < 80`, so the default 512-bit
board (±256) has a wide safety margin; `--board-bits 256` halves the memory traffic,
`1024` is available for pathological delays. A state that ever needs more room is
*reported* (`boundary`), never silently truncated.

---

## 5. Output

Illustrative shape of the output (numbers are placeholders, *not* a promised run):

```
=== ant_gpu: Langton's Ant state explorer ===
device               : <GPU name> (sm_120, <N> SMs, <G> GiB)
board                : 512 x 512 bits (32768 bytes/thread)
black cells          : 2   radius: 8   cells: 289
states               : 41616 (unordered pairs)
max steps            : 200000   lock: 5 x 104 = 520 steps
canonical word       : LLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRR...LLRRRR

=== Langton's Ant scan summary ===
states                 : <n>
standard 104-highway   : <n_std>  (<percent>%)
  drift (-2,-2)        : <n1>
  drift (-2, 2)        : <n2>
  drift ( 2,-2)        : <n3>
  drift ( 2, 2)        : <n4>
locked, other word     : <n5>
locked, other drift    : <n6>
timeouts (no lock)     : <n7>
boundary hits          : <n8>
T_entry  min / median / mean / max : <min> / <med> / <mean> / <max>
T_entry histogram      :  <1000: <c>  <2000: <c>  ...  >=200000: <c>
steps executed         : <total>
wall time              : <s> s  (<m> Mstep/s)

--- top 50 longest highway-entry delays ---
rank    T_entry    drift    cell1    cell2  class
   1      <T>  (<dx>,<dy>) (  <x>, <y>) (  <x>, <y>)  standard
   ...

--- non-standard states (showing <k> of <n>) ---
  state=(...)  T=-1 steps=200000 drift=(0,0)  timeout
```

The canonical word printed in the header is byte-identical to
`StandardHighway.highwayWord` in the Lean development (verified by `--self-test`).

`--csv` columns: `x1,y1,x2,y2,t_entry,steps,drift_x,drift_y,class,word`, where `word`
is the 104-character `L`/`R` read word phase-aligned with `T_entry`
(`word[k] = readColor (T_entry + k)`), so it can be compared with
`standardColor` directly.

---

## 6. Validation (`--self-test`)

1. **Lean cross-check.** `StandardHighway.highwaySeed` (23 cells, ant at origin facing
   north) is simulated for 4·104+32 steps. The test asserts
   * the first 104 read colours equal `highwayWord` (`'L'` = black = turn left),
   * `HighwayFrom seed 0 104 (-2,-2)` holds,
   * the read word has no positive period shorter than 104
     (mirrors `highwayWord_no_short_period`).

   Since `highwaySeed`/`highwayWord` are copied verbatim out of the `.lean` file, this
   pins the C++ rule, the direction conventions, the `Int` grid, and the meaning of
   `readColor` to the Lean definitions.

2. **Blank-board reference.** The blank board must enter the standard highway at
   exactly `T_entry = 9977` with drift `(-2,-2)` (the classical Langton transient, in
   the documented ~10,000–12,080 window), and the read word at steps 10000…10103 must
   equal `StandardHighway.highwayWord` exactly (that is precisely
   `LangtonsAnt.standardColor`).

3. **Known two-black-cell delays** (values obtained from an independent Python model,
   then re-checked here):
   `(-4,-5)+(-3,-4) → 30179`, `(-9,-7)+(-9,6) → 12897`, `(-10,-3)+(-9,-5) → 83283`,
   `(13,5)+(-1,2) → 69323`.

4. **Word classifier.** Canonical word → `canonical`, reversed word → `mirror`.

5. **GPU ≡ CPU.** The *same* `ant_core` runs on both sides, so any difference can only
   come from the parallel port. The test pushes the blank board, single-cell states and
   the long-delay states above, plus a full exhaustive `--radius 2` scan (300 states)
   through the kernel and requires field-by-field equality (`t_entry`, `steps_run`,
   `drift`, `flags`, read word).

`make self-test` runs all of it; `make cpu-self-test` runs the CPU half without CUDA.

The detector itself was additionally validated externally: for 40 sampled states
(radius 3, full 200,000-step budget) `T_entry`, the drift and the phase-aligned read
word all agree with a brute-force Python model that scans the whole trajectory.

---

## 7. Performance

Work per state ≈ `min(T_entry + 104 + 520, max_steps)` steps. With cells in a radius‑16
box the dominant cost is the ~10⁴ steps per state, so
`--radius 16` is 592k states ≈ 3–8 ·10⁹ ant steps, and the exhaustive radius‑8 scan
(41.6k states) is a couple of seconds of GPU time.

Tuning notes:

* `--board-bits 256` (8 KiB/thread) fits ~8× more threads in L2 than 512 and is
  noticeably faster; use it when you trust `|x|,|y| < 128` (true for all small-radius
  scans observed so far).
* `--batch` only trades device memory for launch overhead (kernels are long, so a
  batch of a few thousand is plenty — but bigger batches keep more warps resident).
* `--max-steps` is the real cost driver for "fail to reach highway" campaigns; a
  two-pass strategy works well: a 200k pass finds the ordinary states, then re-run
  only the flagged ones with `--max-states`-style extraction or a huge `--max-steps`.
* On Windows the display driver watchdog (~2 s per kernel by default) can kill a very
  large single launch; lower `--batch` if you see a "launch timed out" error.

Measured with the host-only build (`--cpu`, one core, `-O3`, `confirm-periods 5`,
`max-steps 200000`) — useful as a baseline and as a sanity reference for GPU runs:

| scan | states | ant steps | wall | max `T_entry` | standard | flagged |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| radius 8 | 41,616 | 2.85·10⁸ | 2.8 s (103 Mstep/s) | 106,259 at `(0,0)+(-8,7)` | 41,616 (100 %) | 0 |
| radius 12 | 195,000 | 1.62·10⁹ | 17.2 s (94 Mstep/s) | 157,642 at `(-1,-8)+(-6,12)` | 195,000 (100 %) | 0 |

Two consequences worth knowing:

* With `--max-steps 200000` no two-black-cell state with cells in `[-12,12]²` fails to reach
  the standard highway; the slowest one needs 157,642 steps, i.e. that budget is close to
  saturated at radius 12. For radius ≥ 12 campaigns use `--max-steps 1000000` (or more), or
  a two-pass strategy.
* The CPU path is fast enough for radii up to ~8 as a bit-exact cross-check of any GPU
  run; the GPU is for the real campaigns (radius 16+: 592k states, radius 24: 2.9M,
  radius 32: 8.9M).

---

## 8. Honest scope / caveats

* Highway detection is an **empirical detector**: it certifies `confirm-periods`
  consecutive periods of `pos/dir/read` periodicity and reports the first certified
  `n`. It is not a machine-checked proof that the state will stay on the highway
  forever. All observed standard states have exact, stable entry times, but a Lean
  certificate (cf. `HighwayChecker.lean`, `checkCertificate`) is still the only
  kernel-checked form of the statement.
* The scan covers **two-black-cell** (optionally 0/1 black cell) initial states on a
  blank background with the ant at the origin facing north. It says nothing about
  general finite initial boards, and it is not a proof of the highway conjecture —
  it is a fast screen that produces sharply characterised counterexample candidates.
* Board bounds are explicit and reported (`boundary`); nothing is silently wrapped.
* `T_entry` is reported in the same convention as `LangtonsAnt.HighwayFrom`
  (`forall n >= T`), so it is directly usable as the `T` of
  `StandardHighwayFrom`.

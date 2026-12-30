# Proof: data walls over $\{B\} \cup \{X_k : k \ge 0\}$

## Status Summary (Proved vs. Tested)

* **Already in repo (`DataWalls.lean`)**: Lean 4 proof (`east_walls`, `east_injective`, `copying_memory`) for the two-letter sub-alphabet $\{B, X_0\}$ ($X_0 = \text{E40}$, $B = \text{E4} = \mathtt{LRRL}$).
* **Proved in Lean 4 (`InfiniteDataWalls.lean`, pure kernel, Lean 4.36.0)**: The full generalization to the **countably infinite alphabet** $\mathcal{A} = \{B\} \cup \{X_k : k = 0, 1, 2, \dots\}$, for **every** two-way infinite sequence $c : \mathbb{Z} \to \mathcal{A}$ and **every** lap $m \in \mathbb{Z}$, is formalized and kernel-checked in [`InfiniteDataWalls.lean`](InfiniteDataWalls.lean) (zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib dependency; axioms at most `[propext, Classical.choice, Quot.sound]`). It proves exact 2D Langton's ant execution (`antRun_segment`, including final pose, final board, and every intermediate turn), white exterior (`wall_white_exterior`), exact $(-1, 1)$ shift per lap (`wall_shift`, `boardAtPiece_interior`), and global injectivity (`wall_injective`). This document gives the human-readable exposition of the same proof.
* **Checked by separate Python programs (`check_tables.py`, `test_plain_ant.py`)**:
  * Exhaustive check of all finite tables, segment induction formulas ($k = 0 \dots 20$), all $625$ four-piece seam combinations ($k \le 3$), all $31$ reachable 5-column diagonal histories (and all $34$ length-5 paths of the 10-state 1-step Markov graph), all $7776$ five-piece forward/backward decoding contexts ($k \le 4$), and $3$ negative controls.
  * Plain-ant simulation (`test_plain_ant.py`, a plain ant on a `set` of black squares with no board edits between laps): $3$ positive controls (`E4`, `E40`, `E44`), $1$ negative control, $4$ structured extremal sequences ($k \le 8$), and $25$ random sequences of $40$ pieces each with $k \in \{0, \dots, 8\}$ over **$25$ laps** ($\ge 20$ laps).
* **Not proved / out of scope**:
  * **Finite starts**: As in `DataWalls.lean`, all walls here are two-way infinite. No finite start of Langton's ant follows without convex corners (none are known for east walls).

---

## 1. Conventions, Definitions, and Main Theorem

We use the exact coordinate and turn conventions of `TwelveSquareSpiral.lean`, `WallMemory.lean`, and `DataWalls.lean`:

1. **Grid and headings**: $(x, y) \in \mathbb{Z}^2$ with $x$ growing **East** ($+1$) and $y$ growing **North** ($+1$). Unit headings are $E = (1, 0)$, $S = (0, -1)$, $W = (-1, 0)$, $N = (0, 1)$.
2. **Colors and Langton's ant (`step`)**:
   * `false` = **White** (`.` in diagrams), turn `R = false` (right turn: $(dx, dy) \mapsto (dy, -dx)$).
   * `true` = **Black** (`#` in diagrams), turn `L = true` (left turn: $(dx, dy) \mapsto (-dy, dx)$).
   * From state $s = (\mathrm{black}, x, y, dx, dy)$, one step reads $b = \mathrm{black}(x, y)$, flips square $(x, y)$ to $\neg b$, updates heading to $(dx', dy')$, and moves to $(x + dx', y + dy')$.
3. **The infinite alphabet $\mathcal{A}$**:
   $$\mathcal{A} = \{B\} \cup \{X_k : k \in \mathbb{N}\}$$
   where
   $$B = \mathtt{LRRL} \quad (4\text{ steps, width } w(B) = 2)$$
   and for each $k \in \mathbb{N} = \{0, 1, 2, \dots\}$,
   $$X_k = \underbrace{\mathtt{RRRRL}}_{P_0\,(5)} \; \underbrace{(\mathtt{RRLL})^k}_{R_1(k)\,(4k)} \; \underbrace{\mathtt{RRRR}}_{T_1\,(4)} \; \underbrace{(\mathtt{LLRR})^k}_{L_1(k)\,(4k)} \; \underbrace{\mathtt{LLLL}}_{T_2\,(4)} \; \underbrace{(\mathtt{RRLL})^k}_{R_2(k)\,(4k)} \; \underbrace{\mathtt{RLLRRRRLLRLRRRRLLLLRLLRLRRL}}_{S_{27}\,(27)}$$
   has length $\ell(X_k) = 40 + 12k$ steps and width $w(X_k) = 6 + 2k$ columns. Note $w(P) \ge 2$ (and $w(P)$ is even) for all $P \in \mathcal{A}$, and $X_0 = \text{E40}$ is `X6` in `DataWalls.lean`.
4. **Two-sided cumulative positions and times**:
   For any sequence $c : \mathbb{Z} \to \mathcal{A}$ and any $f : \mathbb{Z} \to \mathbb{Z}$, define the two-sided sum $\mathrm{isum}(f, i)$ by $\mathrm{isum}(f, 0) = 0$ and $\mathrm{isum}(f, i + 1) = \mathrm{isum}(f, i) + f(i)$ for all $i \in \mathbb{Z}$. Set:
   * $\mathrm{pos}(c, i) := \mathrm{isum}(j \mapsto w(c(j)),\, i)$ (starting column of piece $i$ on lap $0$),
   * $X(c, m, i) := \mathrm{pos}(c, i) - m$ (starting column of piece $i$ on lap $m \in \mathbb{Z}$, since $D = 1, t = -1, h = 1$),
   * $\mathrm{time}(c, i) := \mathrm{isum}(j \mapsto \ell(c(j)),\, i)$ (step time at which piece $i$ starts on every lap).

### Main Theorem (Infinite-Alphabet Copying Walls)

There exist a board family $\mathrm{wall} : (\mathbb{Z} \to \mathcal{A}) \to \mathbb{Z} \to (\mathbb{Z} \to \mathbb{Z} \to \mathrm{Bool})$ and a family of two-sided ant trajectories $\mathrm{orbit} : (\mathbb{Z} \to \mathcal{A}) \to \mathbb{Z} \to (\mathbb{Z} \to \mathrm{State})$ such that for **every** $c : \mathbb{Z} \to \mathcal{A}$ and **every** lap $m \in \mathbb{Z}$:

1. **Exact ant dynamics**: For all $s \in \mathbb{Z}$, $\mathrm{orbit}(c, m, s + 1) = \mathrm{step}(\mathrm{orbit}(c, m, s))$.
2. **Piece entry poses**: For all $i \in \mathbb{Z}$, at time $s = \mathrm{time}(c, i)$ the ant stands at $(X(c, m, i),\, m) = (\mathrm{pos}(c, i) - m,\, m)$ facing East $(1, 0)$.
3. **Exact turn sequence**: For all $i \in \mathbb{Z}$ and $0 \le n < \ell(c(i))$, the turn made at time $\mathrm{time}(c, i) + n$ on lap $m$ is the $n$-th letter of $c(i)$.
4. **Board before and after the lap**: For every square $(a, b) \in \mathbb{Z}^2$, there exist $T_- \le T_+$ in $\mathbb{Z}$ such that $\mathrm{orbit}(c, m, s).\mathrm{black}(a, b) = \mathrm{wall}(c, m, a, b)$ for all $s \le T_-$ and $\mathrm{orbit}(c, m, s).\mathrm{black}(a, b) = \mathrm{wall}(c, m + 1, a, b)$ for all $s \ge T_+$.
5. **White exterior**: For all $a, b \in \mathbb{Z}$, if $b > m + 2$ (i.e. $b \ge m + 3$), then $\mathrm{wall}(c, m, a, b) = \mathtt{false}$ (white).
6. **Exact $(-1, 1)$ shift (infinite copying)**: For all $a, b, s \in \mathbb{Z}$,
   $$\mathrm{wall}(c, m + 1, a, b) = \mathrm{wall}(c, m, a + 1, b - 1) \quad\text{and}\quad \mathrm{orbit}(c, m + 1, s) = \mathrm{mv}(-1, 1)(\mathrm{orbit}(c, m, s)).$$
7. **Injectivity (unique readability)**: For any $c, c' : \mathbb{Z} \to \mathcal{A}$ and $m \in \mathbb{Z}$, if $\mathrm{wall}(c, m, a, b) = \mathrm{wall}(c', m, a, b)$ for all $a, b \in \mathbb{Z}$, then $c = c'$.

---

## 2. Local Trajectory of Each Piece and Induction on $k$

For a word $W \in \{R, L\}^*$, let $\mathrm{ev}(W, x_0, y_0, dx_0, dy_0)$ be the forced kinematic sequence of triples $(x_t, y_t, W_t)$ obtained by turning right when $W_t = R$ and left when $W_t = L$ (regardless of board colors), let $\mathrm{fin}(W, x_0, y_0, dx_0, dy_0)$ be the resulting end pose $(x, y, dx, dy)$, and let $v_0(P, u, y)$ be the chronological list of turns made by piece $P \in \mathcal{A}$ at square $(u, y)$ when started at $(0, 0)$ facing East $(1, 0)$.

By `foll_of_good` and `good_of_foll` (`TwelveSquareSpiral.lean:166-203`), an actual Langton's ant starting at $(0, 0)$ facing $(1, 0)$ on a board $B_0$ executes the exact turn word $P$ if and only if for every $(u, y) \in \mathbb{Z}^2$, the list $v_0(P, u, y)$ alternates `R`/`L` starting from `R` if $B_0(u, y) = \mathtt{false}$ and `L` if $B_0(u, y) = \mathtt{true}$; and when this holds, the ant ends at $\mathrm{fin}(P, 0, 0, 1, 0)$ and leaves each square $(u, y)$ flipped iff $|v_0(P, u, y)|$ is odd.

### 2.1 Piece $B = \mathtt{LRRL}$

Tracing $\mathtt{LRRL}$ from $(0, 0)$ facing $E = (1, 0)$:
* Step 0 (`L`): at $(0, 0), E \to N$, moves to $(0, 1)$.
* Step 1 (`R`): at $(0, 1), N \to E$, moves to $(1, 1)$.
* Step 2 (`R`): at $(1, 1), E \to S$, moves to $(1, 0)$.
* Step 3 (`L`): at $(1, 0), S \to E$, moves to $(2, 0)$, facing $E = (1, 0)$.

Thus $\mathrm{fin}(B, 0, 0, 1, 0) = (2, 0, 1, 0) = (w(B), 0, 1, 0)$, all visited squares lie in $0 \le u \le 1$, $0 \le y \le 1$, and the non-empty visit lists $v_0(B, u, y)$ are:
$$v_0(B, 0, 0) = [L], \quad v_0(B, 0, 1) = [R], \quad v_0(B, 1, 1) = [R], \quad v_0(B, 1, 0) = [L].$$

### 2.2 Inductive Analysis of $X_k$ ($k \ge 0$)

We trace the 7 segments of $X_k = P_0 \, R_1(k) \, T_1 \, L_1(k) \, T_2 \, R_2(k) \, S_{27}$ starting from $(0, 0)$ facing $E = (1, 0)$.

#### Lemma 2.1 (Repeated Block Inductions)
1. **Single block $\mathtt{RRLL}$**: Starting at $(2j, 1)$ facing $N = (0, 1)$:
   * `R` at $(2j, 1), N \to E$, to $(2j + 1, 1)$;
   * `R` at $(2j + 1, 1), E \to S$, to $(2j + 1, 0)$;
   * `L` at $(2j + 1, 0), S \to E$, to $(2j + 2, 0)$;
   * `L` at $(2j + 2, 0), E \to N$, to $(2j + 2, 1)$ facing $N = (0, 1)$.
2. **First and third repeats $(\mathtt{RRLL})^k$**: By induction on $k \ge 0$:
   * *Base $k = 0$*: empty word, starts and ends at $(0, 1)$ facing $N$, visits no squares.
   * *Inductive step $k \to k + 1$*: $(\mathtt{RRLL})^{k+1} = (\mathtt{RRLL})^k \cdot \mathtt{RRLL}$. By the induction hypothesis, $(\mathtt{RRLL})^k$ takes $(0, 1), N$ to $(2k, 1), N$; by (1) with $j = k$, the final $\mathtt{RRLL}$ takes $(2k, 1), N$ to $(2k + 2, 1), N$ and visits $(2k, 1):R$, $(2k+1, 1):R$, $(2k+1, 0):L$, $(2k+2, 0):L$, whose coordinates are strictly disjoint from those of $0 \le j < k$ (since $2j + 1 \le 2k - 1 < 2k$ in row $1$ and $2j + 2 \le 2k < 2k + 1$ in row $0$).
   * Therefore, for every $k \ge 0$, $(\mathtt{RRLL})^k$ takes $(0, 1), N$ to $(2k, 1), N$, visiting **each of its $4k$ squares at most once**:
     $$\text{row } y = 1:\; (u, 1) \mapsto [R] \text{ for } 0 \le u \le 2k - 1; \qquad \text{row } y = 0:\; (u, 0) \mapsto [L] \text{ for } 1 \le u \le 2k.$$
3. **Single reverse block $\mathtt{LLRR}$**: Starting at $(2j, 1)$ facing $N = (0, 1)$ (for $j \ge 1$):
   * `L` at $(2j, 1), N \to W$, to $(2j - 1, 1)$;
   * `L` at $(2j - 1, 1), W \to S$, to $(2j - 1, 0)$;
   * `R` at $(2j - 1, 0), S \to W$, to $(2j - 2, 0)$;
   * `R` at $(2j - 2, 0), W \to N$, to $(2j - 2, 1)$ facing $N = (0, 1)$.
4. **Second repeat $(\mathtt{LLRR})^k$**: By induction on $k \ge 0$:
   * *Base $k = 0$*: empty word, starts and ends at $(0, 1)$ facing $N$, visits no squares.
   * *Inductive step $k \to k + 1$*: $(\mathtt{LLRR})^{k+1} = \mathtt{LLRR} \cdot (\mathtt{LLRR})^k$. Starting at $(2(k+1), 1), N$, the first $\mathtt{LLRR}$ (with $j = k + 1$) visits $(2k+2, 1):L$, $(2k+1, 1):L$, $(2k+1, 0):R$, $(2k, 0):R$ and arrives at $(2k, 1), N$; then by the induction hypothesis, $(\mathtt{LLRR})^k$ takes $(2k, 1), N$ to $(0, 1), N$ on disjoint squares ($u \le 2k$ in row $1$, $u \le 2k - 1$ in row $0$).
   * Therefore, for every $k \ge 0$, $(\mathtt{LLRR})^k$ takes $(2k, 1), N$ to $(0, 1), N$, visiting **each of its $4k$ squares once**:
     $$\text{row } y = 1:\; (u, 1) \mapsto [L] \text{ for } 1 \le u \le 2k; \qquad \text{row } y = 0:\; (u, 0) \mapsto [R] \text{ for } 0 \le u \le 2k - 1.$$

#### Lemma 2.2 (Fixed Connecting Segments $P_0, T_1, T_2, S_{27}$)
1. **$P_0 = \mathtt{RRRRL}$ (5 steps) from $(0, 0), E$**:
   $$(0,0):R \to (0,-1):R \to (-1,-1):R \to (-1,0):R \to (0,0):L \to \text{pose } (0, 1, N).$$
   Visits: $(-1,-1):[R]$, $(-1,0):[R]$, $(0,-1):[R]$, $(0,0):[R, L]$.
2. **$T_1 = \mathtt{RRRR}$ (4 steps) from $(2k, 1), N$**:
   $$(2k,1):R \to (2k+1,1):R \to (2k+1,0):R \to (2k,0):R \to \text{pose } (2k, 1, N).$$
   Visits: $(2k,1):[R]$, $(2k+1,1):[R]$, $(2k+1,0):[R]$, $(2k,0):[R]$.
3. **$T_2 = \mathtt{LLLL}$ (4 steps) from $(0, 1), N$**:
   $$(0,1):L \to (-1,1):L \to (-1,0):L \to (0,0):L \to \text{pose } (0, 1, N).$$
   Visits: $(0,1):[L]$, $(-1,1):[L]$, $(-1,0):[L]$, $(0,0):[L]$.
4. **$S_{27} = \mathtt{RLLRRRRLLRLRRRRLLLLRLLRLRRL}$ (27 steps) from $(2k, 1), N$**:
   Write $u' = u - 2k$, so $S_{27}$ starts at $(u', y) = (0, 1)$ facing $N = (0, 1)$. Its 27 steps are:
   * Steps 1–9 ($\mathtt{RLLRRRRLL}$): $(0,1):R \to (1,1):L \to (1,2):L \to (0,2):R \to (0,3):R \to (1,3):R \to (1,2):R \to (0,2):L \to (0,1):L \to (1,1), E$.
   * Steps 10–20 ($\mathtt{RLRRRRLLLLR}$): $(1,1):R \to (1,0):L \to (2,0):R \to (2,-1):R \to (1,-1):R \to (1,0):R \to (2,0):L \to (2,1):L \to (1,1):L \to (1,0):L \to (2,0):R \to (2,-1), S$.
   * Steps 21–27 ($\mathtt{LLRLRRL}$): $(2,-1):L \to (3,-1):L \to (3,0):R \to (4,0):L \to (4,1):R \to (5,1):R \to (5,0):L \to \text{pose } (6, 0, E)$.

   Hence $S_{27}$ ends at $(u, y) = (2k + 6, 0) = (w(X_k), 0)$ facing $E = (1, 0)$, stays strictly within $2k \le u \le 2k + 5$ and $-1 \le y \le 3$, and has shifted visit lists $v_{S_{27}}(2k + u', y)$:
   * $u' = 0$: $(2k, 1):[R, L]$, $(2k, 2):[R, L]$, $(2k, 3):[R]$;
   * $u' = 1$: $(2k+1, -1):[R]$, $(2k+1, 0):[L, R, L]$, $(2k+1, 1):[L, R, L]$, $(2k+1, 2):[L, R]$, $(2k+1, 3):[R]$;
   * $u' = 2$: $(2k+2, -1):[R, L]$, $(2k+2, 0):[R, L, R]$, $(2k+2, 1):[L]$;
   * $u' = 3$: $(2k+3, -1):[L]$, $(2k+3, 0):[R]$;
   * $u' = 4$: $(2k+4, 0):[L]$, $(2k+4, 1):[R]$;
   * $u' = 5$: $(2k+5, 0):[L]$, $(2k+5, 1):[R]$.

#### Proposition 2.3 (Complete Closed-Form Visit Table $v_0(X_k, u, y)$ for All $k \ge 0$)
Concatenating the chronological visit lists of Segments 1 through 7 in Lemmas 2.1 and 2.2 yields $\mathrm{fin}(X_k, 0, 0, 1, 0) = (6 + 2k, 0, 1, 0)$, bounding box $-1 \le u \le 5 + 2k = w(X_k) - 1$ and $-1 \le y \le 3$, and the exact non-empty visit lists $v_0(X_k, u, y)$ below:

| Column $u$ | $y = +3$ | $y = +2$ | $y = +1$ | $y = 0$ | $y = -1$ | Segment contributions |
|---|---|---|---|---|---|---|
| $u = -1$ | `[]` | `[]` | `[L]` | `[R, L]` | `[R]` | $P_0, T_2$ (for all $k \ge 0$) |
| $u = 0$ ($k = 0$) | `[R]` | `[R, L]` | `[R, L, R, L]` | `[R, L, R, L]` | `[R]` | $P_0, T_1, T_2, S_{27}(u'=0)$ |
| $u = 0$ ($k \ge 1$) | `[]` | `[]` | `[R, L, R]` | `[R, L, R, L]` | `[R]` | $P_0, R_1, L_1, T_2, R_2$ |
| $1 \le u \le 2k-1$ ($k \ge 1$) | `[]` | `[]` | `[R, L, R]` | `[L, R, L]` | `[]` | $R_1, L_1, R_2$ ($2k - 1$ cols) |
| $u = 2k$ ($k \ge 1$) | `[R]` | `[R, L]` | `[R, L, R, L]` | `[L, R, L]` | `[]` | $R_1, T_1, L_1, R_2, S_{27}(u'=0)$ |
| $u = 2k + 1$ | `[R]` | `[L, R]` | `[R, L, R, L]` | `[R, L, R, L]` | `[R]` | $T_1, S_{27}(u'=1)$ (all $k \ge 0$) |
| $u = 2k + 2$ | `[]` | `[]` | `[L]` | `[R, L, R]` | `[R, L]` | $S_{27}(u'=2)$ (all $k \ge 0$) |
| $u = 2k + 3$ | `[]` | `[]` | `[]` | `[R]` | `[L]` | $S_{27}(u'=3)$ (all $k \ge 0$) |
| $u = 2k + 4$ | `[]` | `[]` | `[R]` | `[L]` | `[]` | $S_{27}(u'=4)$ (all $k \ge 0$) |
| $u = 2k + 5$ | `[]` | `[]` | `[R]` | `[L]` | `[]` | $S_{27}(u'=5)$ (all $k \ge 0$) |

**Verification of intra-piece alternation**: Every entry in the table above alternates `R` and `L`. For $k = 0$, the rows $u = 0\;(k \ge 1)$, $1 \le u \le 2k-1$, and $u = 2k\;(k \ge 1)$ merge into the single row $u = 0\;(k = 0)$: in $y = 0$, $P_0$ contributes `[R, L]`, $T_1$ contributes `[R]`, $T_2$ contributes `[L]` (giving `[R, L, R, L]`); in $y = 1$, $T_1$ contributes `[R]`, $T_2$ contributes `[L]`, and $S_{27}$ contributes `[R, L]` (giving `[R, L, R, L]`). For $k \ge 1$: at $(0, 0)$, $P_0$ gives `[R, L]`, $L_1(k)$ ($j=1$) gives `[R]`, $T_2$ gives `[L]` $\Rightarrow$ `[R, L, R, L]`; at $(0, 1)$, $R_1(k)$ gives `[R]`, $T_2$ gives `[L]`, $R_2(k)$ gives `[R]` $\Rightarrow$ `[R, L, R]`; at $(2k, 0)$, $R_1(k)$ gives `[L]`, $T_1$ gives `[R]`, $R_2(k)$ gives `[L]` $\Rightarrow$ `[L, R, L]`; at $(2k, 1)$, $T_1$ gives `[R]`, $L_1(k)$ gives `[L]`, $S_{27}$ gives `[R, L]` $\Rightarrow$ `[R, L, R, L]`; and at $(2k+1, 0)$ and $(2k+1, 1)$, $T_1$ gives `[R]` followed by $S_{27}$'s `[L, R, L]` $\Rightarrow$ `[R, L, R, L]`. $\square$

---

## 3. Exact Squares Read and Left, Seam Matching, and Next-Lap Shift

### 3.1 Exact Squares Each Piece Reads and Leaves

From Section 2, a piece $P \in \mathcal{A}$ starting at $(x_i, m)$ facing East $(1, 0)$ reads **only** the squares $(x_i + u, m + y)$ where $v_0(P, u, y) \neq []$, requires the initial color `White` (`.`) if $v_0(P, u, y)$ starts with `R` and `Black` (`#`) if $v_0(P, u, y)$ starts with `L`, flips the square iff $|v_0(P, u, y)|$ is odd, and leaves **all other squares of $\mathbb{Z}^2$ completely untouched**:

* **Piece $B = \mathtt{LRRL}$** ($w(B) = 2$, touches **4 squares**, all in $u \in \{0, 1\}, y \in \{0, 1\}$, **no overhang** at $u = -1$ or $u \ge 2$):
  * Reads `Black` and leaves `White`: $(0, 0), (1, 0)$.
  * Reads `White` and leaves `Black`: $(0, 1), (1, 1)$.

* **Piece $X_k$ ($k \ge 0$)** ($w(X_k) = 6 + 2k$, touches **$19 + 4k$ squares**, all in $u \in [-1, 2k + 5], y \in [-1, 3]$, **1-column left overhang** at $u = -1$, **no right overhang** at $u \ge 2k + 6$):
  * **Left overhang $u = -1$ (for all $k \ge 0$)**:
    * $(-1, +1)$: reads `Black`, leaves `White` (`[L]`);
    * $(-1, 0)$: reads `White`, leaves `White` (`[R, L]`, net parity $0$);
    * $(-1, -1)$: reads `White`, leaves `Black` (`[R]`).
  * **Interior and right boundary $0 \le u \le 2k + 5$**:
    * Reads `White`, leaves `Black` (odd-length `R...R`):
      * $(0, -1)$ and $(2k + 1, -1)$;
      * $(2k, 3)$ and $(2k + 1, 3)$;
      * $(2k + 2, 0)$ and $(2k + 3, 0)$;
      * $(2k + 4, 1)$ and $(2k + 5, 1)$;
      * plus, when $k \ge 1$: $(u, 1)$ for all $0 \le u \le 2k - 1$.
    * Reads `Black`, leaves `White` (odd-length `L...L`):
      * $(2k + 2, 1)$, $(2k + 3, -1)$, $(2k + 4, 0)$, $(2k + 5, 0)$;
      * plus, when $k \ge 1$: $(u, 0)$ for all $1 \le u \le 2k$.
    * Reads `White`, leaves `White` (even-length `R...L`, net parity $0$, still actively traversed and verified):
      * $(0, 0)$, $(2k, 1)$, $(2k, 2)$, $(2k + 1, 0)$, $(2k + 1, 1)$, $(2k + 2, -1)$.
    * Reads `Black`, leaves `Black` (even-length `L...R`, net parity $0$, actively traversed and verified):
      * $(2k + 1, 2)$.

### 3.2 How Neighbouring Pieces Interact (Single-Column Seam Isolation)

#### Lemma 3.1 (Same-Lap Seam Isolation)
On lap $m$, let piece $i$ start at $x_i = X(c, m, i)$ and end at $x_{i+1} = x_i + w(c(i)) = X(c, m, i + 1)$.
1. Piece $i$ only visits columns $x$ satisfying $x_i - 1 \le x \le x_{i+1} - 1$ (and $x_i \le x \le x_{i+1} - 1$ if $c(i) = B$).
2. Since $w(c(j)) \ge 2$ for every $j \in \mathbb{Z}$, for any column $x \in [x_i, x_{i+1} - 1]$:
   * No piece $j < i$ ever reaches $x$ (since $x_j + w(c(j)) - 1 = x_{j+1} - 1 \le x_i - 1 < x$).
   * No piece $j \ge i + 2$ ever reaches $x$ (since $x_j - 1 \ge x_{i+1} + 2 - 1 = x_{i+1} + 1 > x$).
   * Piece $i + 1$ never touches any column $x \in [x_i, x_{i+1} - 2]$; it touches $x = x_{i+1} - 1$ (the rightmost column of piece $i$) **if and only if** $c(i + 1) \in \{X_{k'} : k' \ge 0\}$, and in that case its visits at $x_{i+1} - 1$ are $(-1, 1):[L]$, $(-1, 0):[R, L]$, $(-1, -1):[R]$, **independent of $k'$**.

Thus neighbouring pieces on the same lap **do not disturb each other at all except at the single seam column $x_{i+1} - 1$**, and only in the exact $k'$-independent way stated above. $\square$

### 3.3 Intuitive Picture: Context-Free Active-Band Tiles and Universal Seam

Before giving the cumulative all-laps proof (`DataWalls.lean` framework) in Section 3.4, we display the exact local board picture on the 5 active rows $y - m \in \{-1, 0, +1, +2, +3\}$ before lap $m$.

For each piece $P \in \mathcal{A}$ of width $w = w(P)$, define the **context-free initial tile** $\mathrm{Tile}(P) \subseteq \{0, \dots, w - 1\} \times \{-1, 0, 1, 2, 3\}$:

* **$\mathrm{Tile}(B)$ ($2 \times 5$)**:
  ```text
  u =      0  1
  y = +3:  .  .
  y = +2:  .  .
  y = +1:  .  .
  y =  0:  #  #
  y = -1:  .  .
  ```
* **$\mathrm{Tile}(X_k)$ ($(6 + 2k) \times 5$, valid uniformly for $k = 0$ and all $k \ge 1$; for $k = 0$ the block $[1 \dots 2k]$ of $2k$ columns is empty)**:
  ```text
  u =      0   [1 ... 2k]   2k+1  2k+2  2k+3  2k+4  2k+5
  y = +3:  .    . ... .      .     .     .     .     .
  y = +2:  .    . ... .      #     #     .     .     .
  y = +1:  .    . ... .      .     #     #     .     .
  y =  0:  .    # ... #      .     .     .     #     #
  y = -1:  .    . ... .      .     .     #     #     .
  ```

**How each piece runs and prepares the next lap's shifted tile**:
1. Suppose when the ant arrives at $(x_i, m)$ facing East $(1, 0)$, the seam column $u = -1$ (column $x_i - 1$, just vacated by piece $i - 1$) has the **Universal Seam State** on $y - m \in \{-1, 0, 1, 2, 3\}$:
   $$\text{only } (x_i - 1, m + 1) \text{ is Black (`#`); } y - m \in \{-1, 0, 2, 3\} \text{ are White (`.`)},$$
   while columns $u \in [0, w(P_i) - 1]$ carry $\mathrm{Tile}(P_i)$ and row $y - m = +4$ (outside) is all White (`.`).
2. Comparing every entry of $\mathrm{Tile}(P_i)$ and $u = -1$ against Section 3.1:
   * Every square read by $P_i$ has the exact required color (`.` where $v_0$ starts with `R`, `#` where $v_0$ starts with `L`). Hence the ant makes the exact turns of $P_i$ and arrives at $(x_{i+1}, m)$ facing East $(1, 0)$.
   * At its own rightmost column $u = w(P_i) - 1$ (column $x_{i+1} - 1$), both $B$ ($u = 1$) and $X_k$ ($u = 2k + 5$) start on `(., ., ., #, .)` and apply `(y=+1:[R], y=0:[L])`, leaving `(., ., #, ., .)` — **the exact Universal Seam State for piece $i + 1$**!
   * Meanwhile, on the $w(P_i)$ columns $u_{\text{old}} \in \{-1, 0, \dots, w(P_i) - 2\}$ (none of which piece $i + 1$ will ever touch!) and rows $y_{\text{old}} \in \{0, 1, 2, 3, 4\}$ (writing $u_{\text{new}} = u_{\text{old}} + 1 \in [0, w(P_i) - 1]$ and $y_{\text{new}} = y_{\text{old}} - 1 \in [-1, 3]$):
     * If $P_i = B$: $B$ leaves $u_{\text{old}} = -1$ untouched as `(y=3:., y=2:., y=1:#, y=0:., y=-1:.)` and leaves $u_{\text{old}} = 0$ as `(., ., #, ., .)`. On $y_{\text{old}} \in [0, 4]$ ($y_{\text{new}} \in [-1, 3]$), $(u_{\text{new}}, y_{\text{new}})$ has `#` exclusively at $y_{\text{new}} = 0, u_{\text{new}} \in \{0, 1\}$, which is **$\mathrm{Tile}(B)$ shifted by $(-1, +1)$**.
     * If $P_i = X_k$: $X_k$ flips $u_{\text{old}} = -1$ ($u_{\text{new}} = 0$) from `(., ., #, ., .)` to `(., ., ., ., #)` (so all white on $y_{\text{old}} \in [0, 4]$!), and on $u_{\text{old}} \in [0, 2k + 4]$ ($u_{\text{new}} \in [1, 2k + 5]$) leaves:
       * $y_{\text{old}} = 4$ ($y_{\text{new}} = +3$): all `.`;
       * $y_{\text{old}} = 3$ ($y_{\text{new}} = +2$): `#` at $u_{\text{old}} = 2k, 2k+1 \iff u_{\text{new}} = 2k+1, 2k+2$;
       * $y_{\text{old}} = 2$ ($y_{\text{new}} = +1$): `#` at $u_{\text{old}} = 2k+1, 2k+2 \iff u_{\text{new}} = 2k+2, 2k+3$;
       * $y_{\text{old}} = 1$ ($y_{\text{new}} = 0$): `#` at $u_{\text{old}} \in [0, 2k-1] \cup \{2k+3, 2k+4\} \iff u_{\text{new}} \in [1, 2k] \cup \{2k+4, 2k+5\}$;
       * $y_{\text{old}} = 0$ ($y_{\text{new}} = -1$): `#` at $u_{\text{old}} = 2k+2, 2k+3 \iff u_{\text{new}} = 2k+3, 2k+4$.
       This is **pixel-for-pixel $\mathrm{Tile}(X_k)$ shifted by $(-1, +1)$**!

### 3.4 Full proof in the `DataWalls.lean` Cumulative-Lap Framework

To construct the complete two-sided board $\mathrm{wall}(c, m)$ (including the frozen wake rows $b \le m - 2$) and the complete two-sided trajectories $\mathrm{orbit}(c, m) : \mathbb{Z} \to \mathrm{State}$ for all $m \in \mathbb{Z}$ with zero boundary ambiguity at $\pm\infty$, we follow `DataWalls.lean` directly.

#### Step 1: Single-Lap Visits and Diagonal Invariance
For $c : \mathbb{Z} \to \mathcal{A}$, lap $m \in \mathbb{Z}$, piece $i \in \mathbb{Z}$, and square $(a, b) \in \mathbb{Z}^2$, define:
$$\mathrm{vis}(c, m, i, a, b) := v_0\big(c(i),\, a - X(c, m, i),\, b - m\big) = v_0\big(c(i),\, (a + m) - \mathrm{pos}(c, i),\, b - m\big).$$

By Lemma 3.1, for fixed $(m, a)$, let $i_0 = \mathrm{idx}(c, a + m)$ be the unique integer (`WallMemory.locate`, using $w(c(j)) \ge 2 \ge 1$) such that $\mathrm{pos}(c, i_0) \le a + m < \mathrm{pos}(c, i_0 + 1)$. Then $\mathrm{vis}(c, m, i, a, b) = []$ for all $i \notin \{i_0, i_0 + 1\}$. Hence the chronological list of all turns at $(a, b)$ during lap $m$ is well-defined and finite:
$$\mathrm{lapv}(c, m, a, b) := \mathrm{vis}(c, m, i_0, a, b) \mathbin{+\!+} \mathrm{vis}(c, m, i_0 + 1, a, b).$$

Crucially, because $a - X(c, m, i) = (a + m) - \mathrm{pos}(c, i)$, we have **exact diagonal invariance**:
$$\mathrm{lapv}(c, m, a, b) = \mathrm{lapv}(c, 0, a + m, b - m).$$

#### Step 2: The 9 Column Types and 10-State 1-Step Markov Automaton
On lap $0$, for any integer column $z \in \mathbb{Z}$, write $i_0 = \mathrm{idx}(c, z)$ and $u = z - \mathrm{pos}(c, i_0) \in [0, w(c(i_0)) - 1]$. By Proposition 2.3 and Lemma 3.1, the 5-row tuple of turn lists
$$C(c, z) := \big(\mathrm{lapv}(c, 0, z, 3),\; \mathrm{lapv}(c, 0, z, 2),\; \mathrm{lapv}(c, 0, z, 1),\; \mathrm{lapv}(c, 0, z, 0),\; \mathrm{lapv}(c, 0, z, -1)\big)$$
always belongs to the finite set of **9 column vectors** below (and $\mathrm{lapv}(c, 0, z, r) = []$ for all $r \notin \{-1, 0, 1, 2, 3\}$):

| Type | $y = +3$ | $y = +2$ | $y = +1$ | $y = 0$ | $y = -1$ | Where it occurs ($u = z - \mathrm{pos}(c, i_0)$) |
|---|---|---|---|---|---|---|
| `B0` | `[]` | `[]` | `[R]` | `[L]` | `[]` | $B$ col $0$; $X_k$ col $2k+4$; last col of $B$ or $X_k$ before $c(i_0+1)=B$ |
| `B1X` | `[]` | `[]` | `[R, L]` | `[L, R, L]` | `[R]` | Last col of $B$ ($u=1$) or $X_k$ ($u=2k+5$) before $c(i_0+1) = X_{k'}$ |
| `X00` | `[R]` | `[R, L]` | `[R, L, R, L]` | `[R, L, R, L]` | `[R]` | $X_0$ col $u = 0$ |
| `H` | `[]` | `[]` | `[R, L, R]` | `[R, L, R, L]` | `[R]` | $X_k$ ($k \ge 1$) col $u = 0$ |
| `M` | `[]` | `[]` | `[R, L, R]` | `[L, R, L]` | `[]` | $X_k$ ($k \ge 1$) cols $1 \le u \le 2k - 1$ ($2k - 1$ cols) |
| `J` | `[R]` | `[R, L]` | `[R, L, R, L]` | `[L, R, L]` | `[]` | $X_k$ ($k \ge 1$) col $u = 2k$ |
| `T1` | `[R]` | `[L, R]` | `[R, L, R, L]` | `[R, L, R, L]` | `[R]` | $X_k$ ($k \ge 0$) col $u = 2k + 1$ |
| `T2` | `[]` | `[]` | `[L]` | `[R, L, R]` | `[R, L]` | $X_k$ ($k \ge 0$) col $u = 2k + 2$ |
| `T3` | `[]` | `[]` | `[]` | `[R]` | `[L]` | $X_k$ ($k \ge 0$) col $u = 2k + 3$ |

Split `B0` into two syntactic states `B0a` (penultimate column $u = w - 2$, i.e. col $0$ of $B$ or col $2k+4$ of $X_k$) and `B0b` (final column $u = w - 1$ when $c(i_0 + 1) = B$), both carrying the vector `B0`. This assigns to every $z \in \mathbb{Z}$ a state $\sigma(c, z)$ in the 10-element set
$$\Sigma_{10} = \{\mathtt{B0a}, \mathtt{B0b}, \mathtt{B1X}, \mathtt{X00}, \mathtt{H}, \mathtt{M}, \mathtt{J}, \mathtt{T1}, \mathtt{T2}, \mathtt{T3}\}.$$

#### Lemma 3.2 (1-Step Column Automaton)
For every $c : \mathbb{Z} \to \mathcal{A}$, each piece $c(i)$ emits on $[\mathrm{pos}(c, i), \mathrm{pos}(c, i+1) - 1]$:
* `B` $\mapsto [\mathtt{B0a}, \mathtt{end}_i]$,
* `X_0` $\mapsto [\mathtt{X00}, \mathtt{T1}, \mathtt{T2}, \mathtt{T3}, \mathtt{B0a}, \mathtt{end}_i]$,
* `X_k` ($k \ge 1$) $\mapsto [\mathtt{H}, \underbrace{\mathtt{M}, \dots, \mathtt{M}}_{2k-1 \ge 1}, \mathtt{J}, \mathtt{T1}, \mathtt{T2}, \mathtt{T3}, \mathtt{B0a}, \mathtt{end}_i]$,

where $\mathtt{end}_i = \mathtt{B0b}$ if $c(i + 1) = B$, and $\mathtt{end}_i = \mathtt{B1X}$ if $c(i + 1) \in \{X_{k'} : k' \ge 0\}$. Consequently, for **every** $z \in \mathbb{Z}$, $(\sigma(c, z), \sigma(c, z + 1))$ is a directed edge of the 10-vertex graph $\mathcal{G}_{10}$:
$$\begin{aligned}
\mathtt{B0a} &\to \mathtt{B0b} \mid \mathtt{B1X}, & \mathtt{B0b} &\to \mathtt{B0a}, & \mathtt{B1X} &\to \mathtt{X00} \mid \mathtt{H}, & \mathtt{X00} &\to \mathtt{T1}, & \mathtt{H} &\to \mathtt{M}, \\
\mathtt{M} &\to \mathtt{M} \mid \mathtt{J}, & \mathtt{J} &\to \mathtt{T1}, & \mathtt{T1} &\to \mathtt{T2}, & \mathtt{T2} &\to \mathtt{T3}, & \mathtt{T3} &\to \mathtt{B0a}.
\end{aligned}$$
*Proof*: Immediate within each piece for $z + 1 < \mathrm{pos}(c, i_0 + 1)$ (noting $2k - 1 \ge 1$ for $k \ge 1$), and at piece boundaries $z = \mathrm{pos}(c, i_0 + 1) - 1$ because $\mathtt{B0b}$ is always followed by $c(i_0 + 1) = B$ (starting with $\mathtt{B0a}$) while $\mathtt{B1X}$ is always followed by $c(i_0 + 1) = X_{k'}$ (starting with $\mathtt{X00}$ if $k' = 0$ and $\mathtt{H}$ if $k' \ge 1$). $\square$

#### Step 3: All-Laps Square History and Exhaustive 31-Window / 34-Path Verification
Because $\mathrm{lapv}(c, m', a, b) = []$ unless $-1 \le b - m' \le 3$, i.e., $b - 3 \le m' \le b + 1$, at most **$N = 5$ laps** ever visit square $(a, b)$, starting at $k_0(b) := b - 3$. Define **the board before lap $m$** exactly as in `DataWalls.lean:199`:
$$\mathrm{wall}(c, m, a, b) := \mathrm{par}\!\left(\mathtt{false},\; \bigoplus_{m' = b - 3}^{m - 1} \mathrm{lapv}(c, m', a, b)\right)$$
(where the concatenation is empty if $m \le b - 3$). Setting $Z = a + b$ and $m' = b - 3 + r$ ($r = 0, 1, 2, 3, 4$, so $b - m' = 3 - r$ and $a + m' = Z - 3 + r$), the complete 5-lap turn history of $(a, b)$ across all laps $m' \in \mathbb{Z}$ is:
$$H(c, a, b) = \bigoplus_{m' = b - 3}^{b + 1} \mathrm{lapv}(c, m', a, b) = C(c, Z-3)_{y=3} \mathbin{+\!+} C(c, Z-2)_{y=2} \mathbin{+\!+} C(c, Z-1)_{y=1} \mathbin{+\!+} C(c, Z)_{y=0} \mathbin{+\!+} C(c, Z+1)_{y=-1}.$$

#### Proposition 3.3 (All-Laps Alternation at Every Square)
For every $c : \mathbb{Z} \to \mathcal{A}$ and every $(a, b) \in \mathbb{Z}^2$, $\mathrm{good}(\mathtt{false}, H(c, a, b)) = \mathtt{true}$.

*Proof*: By Lemma 3.2, $(\sigma(c, Z-3), \sigma(c, Z-2), \sigma(c, Z-1), \sigma(c, Z), \sigma(c, Z+1))$ is a directed path of length $5$ (4 edges) in $\mathcal{G}_{10}$. Since $\mathcal{G}_{10}$ has $10$ vertices with out-degrees $2$ (at $\mathtt{B0a}, \mathtt{B1X}, \mathtt{M}$) and $1$ (at the remaining $7$ vertices), $\mathcal{G}_{10}$ has **only $34$ length-5 directed paths in total**, projecting to **$33$ distinct 5-tuples of 9-column types** (`31` of which are actually realized over $\mathcal{A}$, plus `(B1X, H, M, M, J)` and `(H, M, M, J, T1)` corresponding to an even run `M^2`, which also alternate!). Below are all $31$ realized 5-column windows (checked by `check_tables.py`):

| # | 5-Column Window $(C_{Z-3}, C_{Z-2}, C_{Z-1}, C_Z, C_{Z+1})$ | Decomposition $(y=3 \mid 2 \mid 1 \mid 0 \mid -1)$ | Full History $H$ | Wake Color |
|---:|---|---|---|---|
| 1 | `(B0, B0, B0, B0, B0)` | `· \| · \| R \| L \| ·` | `RL` | `.` |
| 2 | `(B0, B0, B0, B0, B1X)` | `· \| · \| R \| L \| R` | `RLR` | `#` |
| 3 | `(B0, B0, B0, B1X, H)` | `· \| · \| R \| LRL \| R` | `RLRLR` | `#` |
| 4 | `(B0, B0, B0, B1X, X00)` | `· \| · \| R \| LRL \| R` | `RLRLR` | `#` |
| 5 | `(B0, B0, B1X, H, M)` | `· \| · \| RL \| RLRL \| ·` | `RLRLRL` | `.` |
| 6 | `(B0, B0, B1X, X00, T1)` | `· \| · \| RL \| RLRL \| R` | `RLRLRLR` | `#` |
| 7 | `(B0, B1X, H, M, J)` | `· \| · \| RLR \| LRL \| ·` | `RLRLRL` | `.` |
| 8 | `(B0, B1X, H, M, M)` | `· \| · \| RLR \| LRL \| ·` | `RLRLRL` | `.` |
| 9 | `(B0, B1X, X00, T1, T2)` | `· \| · \| RLRL \| RLRL \| RL` | `RLRLRLRLRL` | `.` |
| 10 | `(B1X, H, M, J, T1)` | `· \| · \| RLR \| LRL \| R` | `RLRLRLR` | `#` |
| 11 | `(B1X, H, M, M, M)` | `· \| · \| RLR \| LRL \| ·` | `RLRLRL` | `.` |
| 12 | `(B1X, X00, T1, T2, T3)` | `· \| RL \| RLRL \| RLR \| L` | `RLRLRLRLRL` | `.` |
| 13 | `(H, M, J, T1, T2)` | `· \| · \| RLRL \| RLRL \| RL` | `RLRLRLRLRL` | `.` |
| 14 | `(H, M, M, M, J)` | `· \| · \| RLR \| LRL \| ·` | `RLRLRL` | `.` |
| 15 | `(H, M, M, M, M)` | `· \| · \| RLR \| LRL \| ·` | `RLRLRL` | `.` |
| 16 | `(J, T1, T2, T3, B0)` | `R \| LR \| L \| R \| ·` | `RLRLR` | `#` |
| 17 | `(M, J, T1, T2, T3)` | `· \| RL \| RLRL \| RLR \| L` | `RLRLRLRLRL` | `.` |
| 18 | `(M, M, J, T1, T2)` | `· \| · \| RLRL \| RLRL \| RL` | `RLRLRLRLRL` | `.` |
| 19 | `(M, M, M, J, T1)` | `· \| · \| RLR \| LRL \| R` | `RLRLRLR` | `#` |
| 20 | `(M, M, M, M, J)` | `· \| · \| RLR \| LRL \| ·` | `RLRLRL` | `.` |
| 21 | `(M, M, M, M, M)` | `· \| · \| RLR \| LRL \| ·` | `RLRLRL` | `.` |
| 22 | `(T1, T2, T3, B0, B0)` | `R \| · \| · \| L \| ·` | `RL` | `.` |
| 23 | `(T1, T2, T3, B0, B1X)` | `R \| · \| · \| L \| R` | `RLR` | `#` |
| 24 | `(T2, T3, B0, B0, B0)` | `· \| · \| R \| L \| ·` | `RL` | `.` |
| 25 | `(T2, T3, B0, B1X, H)` | `· \| · \| R \| LRL \| R` | `RLRLR` | `#` |
| 26 | `(T2, T3, B0, B1X, X00)` | `· \| · \| R \| LRL \| R` | `RLRLR` | `#` |
| 27 | `(T3, B0, B0, B0, B0)` | `· \| · \| R \| L \| ·` | `RL` | `.` |
| 28 | `(T3, B0, B0, B0, B1X)` | `· \| · \| R \| L \| R` | `RLR` | `#` |
| 29 | `(T3, B0, B1X, H, M)` | `· \| · \| RL \| RLRL \| ·` | `RLRLRL` | `.` |
| 30 | `(T3, B0, B1X, X00, T1)` | `· \| · \| RL \| RLRL \| R` | `RLRLRLR` | `#` |
| 31 | `(X00, T1, T2, T3, B0)` | `R \| LR \| L \| R \| ·` | `RLRLR` | `#` |

(And the 2 extra $\mathcal{G}_{10}$ Markov windows `(B1X, H, M, M, J)` $\mapsto$ `RLRLRL` and `(H, M, M, J, T1)` $\mapsto$ `RLRLRLR` also alternate from `R`.) Every row begins with `R` and strictly alternates `R` and `L`. $\square$

#### Step 4: Assembling the Bi-Infinite Trajectory and $(-1, 1)$ Shift
From Proposition 3.3, the rest of the proof is **completely identical** to `DataWalls.lean` lines 330–540 (with $D = 1, t = -1, h = 1, dx = 1, dy = 0, yh = 3, \mathrm{ex} = \mathtt{false}$):

1. **Per-lap alternation (`wall_good` & `wall_succ`)**: Splitting $H(c, a, b)$ at lap $m$ by `good_append` and `par_append` yields
   $$\mathrm{good}\big(\mathrm{wall}(c, m, a, b),\, \mathrm{lapv}(c, m, a, b)\big) = \mathtt{true} \quad\text{and}\quad \mathrm{wall}(c, m + 1, a, b) = \mathrm{par}\big(\mathrm{wall}(c, m, a, b),\, \mathrm{lapv}(c, m, a, b)\big).$$
2. **White exterior (`wall_white`)**: If $b > m + 2$, then $m \le b - 3 = k_0(b)$, so the concatenation defining $\mathrm{wall}(c, m, a, b)$ has length $0$, giving $\mathrm{wall}(c, m, a, b) = \mathtt{false}$ (Claim 5).
3. **Piece states and continuity (`S_foll` & `S_run`)**: Define the state at the start of piece $i$ on lap $m$:
   $$S(c, m, i) := \Big\{\mathrm{black} := (a, b) \mapsto \mathrm{par}\!\Big(\mathrm{wall}(c, m, a, b), \bigoplus_{j < i} \mathrm{vis}(c, m, j, a, b)\Big),\; x := X(c, m, i),\; y := m,\; dx := 1,\; dy := 0\Big\}$$
   (where $\bigoplus_{j < i}$ sums over the at-most-2 active pieces $j \in \{\mathrm{idx}(c, a+m), \mathrm{idx}(c, a+m)+1\}$ with $j < i$). Splitting $\mathrm{lapv}(c, m, a, b)$ at piece $i$ via `good_append` gives $\mathrm{good}(S(c, m, i).\mathrm{black}(a, b), \mathrm{vis}(c, m, i, a, b)) = \mathtt{true}$ for all $(a, b)$. By `foll_of_good`, `good_of_foll`, and $\mathrm{fin}(c(i), 0, 0, 1, 0) = (w(c(i)), 0, 1, 0)$, we get $\mathrm{foll}(c(i), S(c, m, i))$ and
   $$\mathrm{run}(\ell(c(i)),\, S(c, m, i)) = S(c, m, i + 1).$$
4. **Two-sided trajectory (`orbit_step`, `orbit_turn`, `orbit_early`, `orbit_late`)**: Since $\ell(c(i)) \ge 4 \ge 1$, `locate` partitions $s \in \mathbb{Z}$ uniquely into $s = \mathrm{time}(c, i) + n$ with $0 \le n < \ell(c(i))$. Defining $\mathrm{orbit}(c, m, s) := \mathrm{run}(n, S(c, m, i))$ satisfies Claims 1, 2, 3 immediately (using $S\_\mathrm{run}$ when $n + 1 = \ell(c(i))$). For any fixed $(a, b)$ on lap $m$, letting $i_0 = \mathrm{idx}(c, a + m)$, no piece $j < i_0$ or $j > i_0 + 1$ visits $(a, b)$, so $\mathrm{orbit}(c, m, s).\mathrm{black}(a, b)$ equals $\mathrm{wall}(c, m, a, b)$ for all $s \le \mathrm{time}(c, i_0) - 1$ and equals $\mathrm{wall}(c, m + 1, a, b)$ for all $s \ge \mathrm{time}(c, i_0 + 2)$ (Claim 4).
5. **Exact $(-1, 1)$ shift**: Since $\mathrm{lapv}(c, m' + 1, a, b) = \mathrm{lapv}(c, m', a + 1, b - 1)$ and $k_0(b - 1) = b - 4 = k_0(b) - 1$, re-indexing $m'' = m' - 1$ in $\mathrm{wall}(c, m + 1, a, b)$ gives
   $$\mathrm{wall}(c, m + 1, a, b) = \mathrm{wall}(c, m, a + 1, b - 1),$$
   and hence $S(c, m + 1, i) = \mathrm{mv}(-1, 1)(S(c, m, i))$ and $\mathrm{orbit}(c, m + 1, s) = \mathrm{mv}(-1, 1)(\mathrm{orbit}(c, m, s))$ by `mv_run` (Claim 6).

---

## 4. Reading the Infinite Alphabet Message Back (Injectivity) and Finite Pass

### 4.1 Forward and Backward Decoding Rules (Proof of Claim 7)

Consider the board $\mathrm{wall}(c, m + 1)$ left after lap $m$ (by Claim 6, it suffices to take $m = 0$, i.e. $\mathrm{wall}(c, 1)$, since $\mathrm{wall}(c, m, a, b) = \mathrm{wall}(c, 1, a + m - 1, b - m + 1)$). Let $x_i = \mathrm{pos}(c, i)$ and $x_{i+1} = \mathrm{pos}(c, i + 1)$.

* **Observation A (Top row $b = 3$ on $\mathrm{wall}(c, 1)$)**: Since $k_0(3) = 0$, only lap $0$ has visited row $3$, so $\mathrm{wall}(c, 1, a, 3) = \mathrm{par}(\mathtt{false}, C(c, a)_{y=3})$. Looking at the $y = +3$ column of our 9-type table:
  $$\mathrm{wall}(c, 1, a, 3) = \mathtt{true} \iff \sigma(c, a) \in \{\mathtt{X00}, \mathtt{J}, \mathtt{T1}\}.$$
  Therefore, inside piece $i$ on $[x_i, x_{i+1} - 1]$:
  * If $c(i) = B$: row $3$ is `false` on $[x_i, x_i + 1]$.
  * If $c(i) = X_k$ ($k \ge 0$): row $3$ is `true` at **$a = x_i + 2k = x_{i+1} - 6$** and **$a = x_i + 2k + 1 = x_{i+1} - 5$**, and `false` on all other columns of $[x_i, x_{i+1} - 1]$!

* **Observation B (Wake row $b = -1$ on $\mathrm{wall}(c, 1)$)**: Since $k_0(-1) = -4$, all $5$ laps $-4, -3, -2, -1, 0$ have already visited $(a, -1)$, so $\mathrm{wall}(c, 1, a, -1) = \mathrm{par}(\mathtt{false}, H(c, a, -1))$ is the wake color at diagonal $Z = a - 1$ (where the 5th state in the window is $\sigma(c, Z + 1) = \sigma(c, a)$!):
  1. **At $a = x_i$ ($Z = x_i - 1$)**:
     * If $c(i) = B$, then $\sigma(c, x_i - 1) = \mathtt{B0b}$ and $\sigma(c, x_i) = \mathtt{B0a}$ (windows #1, #22, #24, #27 in the 31-window table), **all of which have wake color `.` (`false`)**!
     * If $c(i) = X_k$ ($k \ge 0$), then $\sigma(c, x_i - 1) = \mathtt{B1X}$ and $\sigma(c, x_i) \in \{\mathtt{X00}, \mathtt{H}\}$ (windows #3, #4, #25, #26), **all of which have wake color `#` (`true`)**!
     Hence:
     $$\mathrm{wall}(c, 1, x_i, -1) = \mathtt{true} \iff c(i) \in \{X_k : k \ge 0\}.$$
  2. **At $a = x_i + 2r$ for $1 \le r \le k$ inside $c(i) = X_k$ ($k \ge 1$)**:
     Here $Z = x_i + 2r - 1 \in [x_i + 1, x_i + 2k - 1]$, so $\sigma(c, Z) = \mathtt{M}$ and $\sigma(c, Z + 1) \in \{\mathtt{M}, \mathtt{J}\}$ (windows #7, #8, #11, #14, #15, #20, #21), **every single one of which has $H = \mathtt{RLRLRL}$ and wake color `.` (`false`)**!

* **Forward decoding (given $x_i = \mathrm{pos}(c, i)$)**:
  1. Read $\mathrm{wall}(c, 1, x_i, -1)$: if `false`, then $c(i) = B$ (and $x_{i+1} = x_i + 2$).
  2. If `true`, then $c(i) = X_k$, where by Observation A, $k \ge 0$ is the unique least $j \in \mathbb{N}$ such that $\mathrm{wall}(c, 1, x_i + 2j, 3) = \mathtt{true}$ (and $x_{i+1} = x_i + 6 + 2k$).

* **Backward decoding (given $x_{i+1} = \mathrm{pos}(c, i + 1)$)**:
  1. Read $\mathrm{wall}(c, 1, x_{i+1} - 6, 3)$:
     * If $c(i) = X_k$, then $x_{i+1} - 6 = x_i + 2k$, so by Observation A this square is `true`.
     * If $c(i) = B$ ($x_i = x_{i+1} - 2$, so $x_{i+1} - 6 = x_i - 4$), can $\sigma(c, x_i - 4)$ ever be in $\{\mathtt{X00}, \mathtt{J}, \mathtt{T1}\}$? No: every $X_{k'}$ ending at or before $x_i$ has four trailing states $[\mathtt{T2}, \mathtt{T3}, \mathtt{B0a}, \mathtt{B0b}]$ after $\mathtt{T1}$ (so if $c(i-1) = X_{k'}$, $x_i - 4$ is $\mathtt{T2}$; if $c(i-1) = B$ and $c(i-2) = X_{k'}$, $x_i - 4$ is $\mathtt{B0a}$; if $c(i-1) = c(i-2) = B$, $x_i - 4$ is $\mathtt{B0a}$). Thus $\mathrm{wall}(c, 1, x_{i+1} - 6, 3) = \mathtt{false}$ whenever $c(i) = B$!
  2. When $\mathrm{wall}(c, 1, x_{i+1} - 6, 3) = \mathtt{true}$, so $c(i) = X_k$ and $x_{i+1} - 6 - 2j = x_i + 2(k - j)$, Observation B shows that $\mathrm{wall}(c, 1, x_{i+1} - 6 - 2j, -1)$ is `false` for all $0 \le j < k$ and `true` at $j = k$. Thus $k$ is the unique least $j \in \mathbb{N}$ such that $\mathrm{wall}(c, 1, x_{i+1} - 6 - 2j, -1) = \mathtt{true}$!

* **Proof of Injectivity (Claim 7)**: Suppose $\mathrm{wall}(c, 1) = \mathrm{wall}(c', 1)$. Since $\mathrm{pos}(c, 0) = 0 = \mathrm{pos}(c', 0)$, forward induction on $i = 0, 1, 2, \dots$ via Forward Decoding proves $c(i) = c'(i)$ and $\mathrm{pos}(c, i+1) = \mathrm{pos}(c', i+1)$ for all $i \ge 0$; backward induction on $i = -1, -2, \dots$ via Backward Decoding proves $c(i) = c'(i)$ and $\mathrm{pos}(c, i) = \mathrm{pos}(c', i)$ for all $i < 0$. Hence $c = c'$. $\square$

### 4.2 Finite-Box Pass (`finite_pass`)

By Lemma 3.1 and `WallMemory.agree`, if a finite board state $s$ has the ant at $(X(c, m, i), m)$ facing $(1, 0)$ and agrees with $S(c, m, i).\mathrm{black}$ on the explicit finite bounding box
$$\mathrm{Box}(c, m, i, i + n) := \big\{(a, b) \in \mathbb{Z}^2 : X(c, m, i) - 1 \le a \le X(c, m, i + n) - 1 \;\land\; m - 1 \le b \le m + 3\big\}$$
(or $X(c, m, i) \le a$ when $c(i) = B$), then after $\mathrm{time}(c, i + n) - \mathrm{time}(c, i)$ steps of a plain Langton's ant, the ant stands at $(X(c, m, i + n), m)$ facing $(1, 0)$, the board inside $\mathrm{Box}(c, m, i, i + n)$ agrees with $S(c, m, i + n).\mathrm{black}$, and every square outside $\mathrm{Box}(c, m, i, i + n)$ is unchanged.

---

## 5. Lean 4 Formalization Architecture (`InfiniteDataWalls.lean`)

The complete, self-contained pure-kernel Lean 4 formalization is in [`InfiniteDataWalls.lean`](InfiniteDataWalls.lean) (compiled and checked with Lean 4.36.0 using `-M1536 -DwarningAsError=true`, core library only, zero `sorry`, zero `axiom`, zero `native_decide`). It implements the architecture below directly without needing `Fam`'s uniform width bound `uh`: using the 10-state 1-step Markov graph $\mathcal{G}_{10}$ keeps every kernel `decide` check small (words of at most 27 steps, 34 paths of length 5 for `good`). The outline below documents the design.

### 5.1 Definitions Needed

```lean
import WallMemory
namespace InfiniteDataWalls
open Langton WallMemory

/-- The countably infinite piece alphabet: `B = LRRL` and `X k` (`k = 0, 1, 2, ...`). -/
inductive Sym where
  | B : Sym
  | X : Nat → Sym
  deriving DecidableEq

def P0  : List Bool := [R,R,R,R,L]
def T1w : List Bool := [R,R,R,R]
def T2w : List Bool := [L,L,L,L]
def S27 : List Bool := [R,L,L,R,R,R,R,L,L,R,L,R,R,R,R,L,L,L,L,R,L,L,R,L,R,R,L]

def repR : Nat → List Bool
  | 0 => []
  | k + 1 => repR k ++ [R,R,L,L]

def repL : Nat → List Bool
  | 0 => []
  | k + 1 => [L,L,R,R] ++ repL k

def word : Sym → List Bool
  | .B   => [L,R,R,L]
  | .X k => P0 ++ repR k ++ T1w ++ repL k ++ T2w ++ repR k ++ S27

def wid : Sym → Int
  | .B   => 2
  | .X k => 6 + 2 * (k : Int)

def isX : Sym → Bool
  | .B   => false
  | .X _ => true

def v0 (p : Sym) (u y : Int) : List Bool := vl (ev (word p) 0 0 1 0) u y
def pos (c : Int → Sym) (i : Int) : Int := isum (fun j => wid (c j)) i
def Xcol (c : Int → Sym) (m i : Int) : Int := pos c i - m
def vis (c : Int → Sym) (m i a b : Int) : List Bool := v0 (c i) (a - Xcol c m i) (b - m)

/-- Closed-form visit table of Proposition 2.3. -/
def v0Form : Sym → Int → Int → List Bool
  | .B, 0, 0 => [L] | .B, 0, 1 => [R] | .B, 1, 1 => [R] | .B, 1, 0 => [L]
  | .B, _, _ => []
  | .X k, u, y =>
      if u = -1 then (if y = -1 then [R] else if y = 0 then [R,L] else if y = 1 then [L] else [])
      else if k = 0 ∧ u = 0 then
        (if y = -1 then [R] else if y = 0 then [R,L,R,L] else if y = 1 then [R,L,R,L]
         else if y = 2 then [R,L] else if y = 3 then [R] else [])
      else if 0 < k ∧ u = 0 then
        (if y = -1 then [R] else if y = 0 then [R,L,R,L] else if y = 1 then [R,L,R] else [])
      else if 1 ≤ u ∧ u < 2 * (k : Int) then
        (if y = 0 then [L,R,L] else if y = 1 then [R,L,R] else [])
      else if 0 < k ∧ u = 2 * (k : Int) then
        (if y = 0 then [L,R,L] else if y = 1 then [R,L,R,L] else if y = 2 then [R,L] else if y = 3 then [R] else [])
      else if u = 2 * (k : Int) + 1 then
        (if y = -1 then [R] else if y = 0 ∨ y = 1 then [R,L,R,L] else if y = 2 then [L,R] else if y = 3 then [R] else [])
      else if u = 2 * (k : Int) + 2 then
        (if y = -1 then [R,L] else if y = 0 then [R,L,R] else if y = 1 then [L] else [])
      else if u = 2 * (k : Int) + 3 then (if y = -1 then [L] else if y = 0 then [R] else [])
      else if u = 2 * (k : Int) + 4 ∨ u = 2 * (k : Int) + 5 then (if y = 0 then [L] else if y = 1 then [R] else [])
      else []

/-- The 10-state 1-step Markov column automaton `G_10`. -/
inductive ColState where
  | B0a | B0b | B1X | X00 | H | M | J | T1 | T2 | T3
  deriving DecidableEq

def nextStates : ColState → List ColState
  | .B0a => [.B0b, .B1X]
  | .B0b => [.B0a]
  | .B1X => [.X00, .H]
  | .X00 => [.T1]
  | .H   => [.M]
  | .M   => [.M, .J]
  | .J   => [.T1]
  | .T1  => [.T2]
  | .T2  => [.T3]
  | .T3  => [.B0a]

def adj (s1 s2 : ColState) : Bool := (nextStates s1).contains s2

def colVec : ColState → Int → List Bool
  | .B0a, 1 => [R] | .B0a, 0 => [L]
  | .B0b, 1 => [R] | .B0b, 0 => [L]
  | .B1X, 1 => [R,L] | .B1X, 0 => [L,R,L] | .B1X, -1 => [R]
  | .X00, 3 => [R] | .X00, 2 => [R,L] | .X00, 1 => [R,L,R,L] | .X00, 0 => [R,L,R,L] | .X00, -1 => [R]
  | .H,   1 => [R,L,R] | .H, 0 => [R,L,R,L] | .H, -1 => [R]
  | .M,   1 => [R,L,R] | .M, 0 => [L,R,L]
  | .J,   3 => [R] | .J, 2 => [R,L] | .J, 1 => [R,L,R,L] | .J, 0 => [L,R,L]
  | .T1,  3 => [R] | .T1, 2 => [L,R] | .T1, 1 => [R,L,R,L] | .T1, 0 => [R,L,R,L] | .T1, -1 => [R]
  | .T2,  1 => [L] | .T2, 0 => [R,L,R] | .T2, -1 => [R,L]
  | .T3,  0 => [R] | .T3, -1 => [L]
  | _,    _ => []

def hist5 (s0 s1 s2 s3 s4 : ColState) : List Bool :=
  colVec s0 3 ++ colVec s1 2 ++ colVec s2 1 ++ colVec s3 0 ++ colVec s4 (-1)
```

Plus `colStateOf (c : Int → Sym) (z : Int) : ColState` (via `locate` on `pos c` to get `(i0, u)`), `lapv c m a b := vis c m i0 a b ++ vis c m (i0 + 1) a b` (or `cat` over `[lo, hi)` as in `DataWalls.lean`), `wall c m a b := par false (cat (fun m' => lapv c m' a b) (b - 3) (m - (b - 3)).toNat)`, `S c m i`, and `orbit c m s` (matching `DataWalls.Fam` lines 360–441).

### 5.2 Exact List of Finite Checks That `decide +kernel` Would Do

Every `decide +kernel` invocation is over a small fixed constant expression (independent of $k$):

1. **Subword kinematics (`fin` and `ev`)**:
   * `fin [L,R,R,L] 0 0 1 0 = (2, 0, 1, 0)` and `∀ u ∈ [-1..2], ∀ y ∈ [-1..3], vl (ev [L,R,R,L] 0 0 1 0) u y = v0Form .B u y` (`decide +kernel`, 4-step word).
   * `fin P0 0 0 1 0 = (0, 1, 0, 1)` and its `vl` table on `[-1..1] × [-1..1]` (`decide +kernel`, 5-step word).
   * `fin [R,R,L,L] 0 1 0 1 = (2, 1, 0, 1)` and `ev [R,R,L,L] 0 1 0 1 = [(0,1,R),(1,1,R),(1,0,L),(2,0,L)]` (`decide +kernel`, 4-step word).
   * `fin T1w 0 1 0 1 = (0, 1, 0, 1)` and `ev T1w 0 1 0 1 = [(0,1,R),(1,1,R),(1,0,R),(0,0,R)]` (`decide +kernel`, 4-step word).
   * `fin [L,L,R,R] 2 1 0 1 = (0, 1, 0, 1)` and `ev [L,L,R,R] 2 1 0 1 = [(2,1,L),(1,1,L),(1,0,R),(0,0,R)]` (`decide +kernel`, 4-step word).
   * `fin T2w 0 1 0 1 = (0, 1, 0, 1)` and `ev T2w 0 1 0 1 = [(0,1,L),(-1,1,L),(-1,0,L),(0,0,L)]` (`decide +kernel`, 4-step word).
   * `fin S27 0 1 0 1 = (6, 0, 1, 0)`, bounding-box check `∀ e ∈ ev S27 0 1 0 1, 0 ≤ e.1 ∧ e.1 ≤ 5 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 3`, and `vl (ev S27 0 1 0 1) u' y` table on `[0..5] × [-1..3]` (`decide +kernel`, 27-step word).
2. **Column-vector matching at finite offsets**:
   * Matching `v0Form` (+ overhang `v0Form (.X 0) (-1) y` on the last column when `next_is_X = true`) against `colVec` for each of the 10 `ColState` cases and `y ∈ [-1..3]` (`decide +kernel`, $10 \times 5 = 50$ list equalities).
3. **All-laps alternation on the 34 Markov 5-paths**:
   * Defining `allStates : List ColState := [.B0a, .B0b, .B1X, .X00, .H, .M, .J, .T1, .T2, .T3]`, checking completeness `∀ s, s ∈ allStates` by `cases s <;> decide`, and proving:
     ```lean
     theorem markov5_good :
         ∀ s0 ∈ allStates, ∀ s1 ∈ nextStates s0, ∀ s2 ∈ nextStates s1,
         ∀ s3 ∈ nextStates s2, ∀ s4 ∈ nextStates s3,
           good false (hist5 s0 s1 s2 s3 s4) = true := by
       decide +kernel
     ```
     (Only **34** leaf evaluations of `good false` on lists of length $\le 10$!)
4. **Injectivity readout parities on the 34 Markov 5-paths**:
   * `markov5_read_start` (`decide +kernel` over the same 34 paths):
     * when `s3 = .B0b ∧ s4 = .B0a`, `par false (hist5 s0 s1 s2 s3 s4) = false`;
     * when `s3 = .B1X ∧ (s4 = .X00 ∨ s4 = .H)`, `par false (hist5 s0 s1 s2 s3 s4) = true`;
     * when `s3 = .M ∧ (s4 = .M ∨ s4 = .J)`, `par false (hist5 s0 s1 s2 s3 s4) = false`.
   * `colVec_top` (`decide +kernel` over 10 states): `par false (colVec s 3) = decide (s = .X00 ∨ s = .J ∨ s = .T1)`.

### 5.3 Inductive & Structural Lemmas Needed (Non-`decide`)

1. **`repR_spec` & `repL_spec` (induction on `k : Nat`)**:
   * `fin (repR k) 0 1 0 1 = (2 * k, 1, 0, 1)` and closed-form `vl (ev (repR k) 0 1 0 1) u y`, proved using `fin_append`, `ev_append`, `fin_shift`, `ev_shift`, `vl_append`, `vl_shift` + `decide` base block.
   * `fin (repL k) (2 * k) 1 0 1 = (0, 1, 0, 1)` and closed-form `vl (ev (repL k) (2 * k) 1 0 1) u y`, proved identically.
2. **`fin_word` & `v0_eq_v0Form` & `v0_bnd`**:
   * Combine the 7 segments via `fin_append`, `ev_append`, `vl_append` to prove `fin (word p) 0 0 1 0 = (wid p, 0, 1, 0)`, `v0 p u y = v0Form p u y`, and `v0 p u y ≠ [] → -1 ≤ u ∧ u < wid p ∧ -1 ≤ y ∧ y ≤ 3`.
3. **`vis_support` & `lapv_eq_colVec`**:
   * Using `wid p ≥ 2` and `locate`, prove that on lap `m` only `i0` and `i0 + 1` can have `vis c m i a b ≠ []`, that `v0 (.X k') (-1) r = v0 (.X 0) (-1) r`, and hence `lapv c m a b = colVec (colStateOf c (a + m)) (b - m)`.
4. **`colStateOf_adj`**:
   * Prove `adj (colStateOf c z) (colStateOf c (z + 1)) = true` by case split on whether `z + 1 < pos c (i0 + 1)` (interior step of `c i0`, arithmetic via `omega`) or `z + 1 = pos c (i0 + 1)` (seam transition from `.B0b` or `.B1X` into column `0` of `c (i0 + 1)`).
5. **`good_5` $\to$ `wall_good`, `S_foll`, `S_run`, `orbit_step`, `infinite_east_walls`, `infinite_east_injective`, `finite_pass`**:
   * Instantiate `markov5_good` at `Z = a + b` to obtain `good false (cat (fun m' => lapv c m' a b) (b - 3) 5) = true`, then carry over the proofs of `DataWalls.Fam` (`good_all` through `finite_pass`) and two-sided `outward` induction (`WallMemory.lean:495-540`) using `markov5_read_start` and `colVec_top`.

---

## 6. Independent Computational Checks and Plain-Ant Tests

Two standalone Python scripts that share no code with the search programs of this repository:

1. **`check_tables.py` (Exhaustive Finite-Table Verification)**:
   * Verified 7-segment endpoints, bounding boxes `[-1, 5 + 2k] × [-1, 3]`, intra-piece R/L alternation, and exact equality `v0 == v0Form` for `B` and `X_0 .. X_20`.
   * Verified seam matching and the 9 `ColType` vectors across all $5^4 = 625$ four-piece combinations over `{B, X_0, X_1, X_2, X_3}`.
   * Enumerated all **31** reachable 5-column windows (verifying saturation at $k = 3$: adding $X_4$ produces $0$ new windows) and all **34** length-5 paths of the Lean 10-state 1-step Markov graph $\mathcal{G}_{10}$, confirming `good(False, H) == True` for every single one.
   * Verified 3 negative controls: wrong horizontal shifts $t = 0$ and $t = +1$, and swapping an adjacent `R`/`L` pair in $X_1$, all properly rejected.
   * Verified both Forward and Backward injectivity/decoding formulas across all $6^5 = 7776$ five-piece contexts over `{B, X_0, X_1, X_2, X_3, X_4}`, plus the Markov parity readout lemmas on $\mathcal{G}_{10}$.
   * Verified the Context-Free $\mathrm{Tile}(P)$ + Universal Seam $(-1, 1)$-shift invariant directly by single-piece plain-ant simulation for `B` and `X_0 .. X_20`.

2. **`test_plain_ant.py` (Plain Langton's Ant Multi-Lap Random & Structured Tests)**:
   * Uses a plain ant stepping on a Python `set` of black `(x, y)` tuples (`R` on white, `L` on black, flip, step), with $L = 25$ left-guard `B` pieces prepended so **zero manual board edits** are made between laps.
   * **Positive controls**: Known Lean-proved walls `E4` ($B^{20}$), `E40` ($X_0^{15}$), and `E44` ($(X_0 B)^{12}$) all passed 25 laps.
   * **Negative control**: Flipping 1 square on a mixed `{B, X_0, X_3, X_5}` strip immediately broke the turn word on lap 0.
   * **Structured tests ($k \le 8$, 25 laps each)**: Up-and-down ramp $X_0 X_1 \dots X_8 X_8 \dots X_0$, pure $X_8^{15}$, alternating $(X_8 B)^{15}$, and clustered high-$k$/low-$k$/$B$ mixes all passed 25 laps.
   * **Random tests ($k \le 8$, 25 laps each)**: **25 independent random sequences** (seed `20261227`), each of length **40 pieces** drawn uniformly from $\{B, X_0, X_1, X_2, X_3, X_4, X_5, X_6, X_7, X_8\}$, ran for **25 consecutive laps** each. On every lap of every trial, the plain ant produced the exact concatenated turn word of the sequence, all squares above row $m + 2$ before lap $m$ were white, the active 5-row band shifted by $(-1, 1)$ pixel-for-pixel, and the frozen wake shifted by $(-1, 1)$.

Written with AI agents (Gemini, Claude).

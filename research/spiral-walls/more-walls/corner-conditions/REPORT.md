# Convex Corners for the $\{B, X_k\}$ Data-Wall Family: Necessary Conditions and Structural Laws

**Status:** Core structural laws formalized in standalone pure-kernel Lean 4 (`lean -M1536 -DwarningAsError=true`, zero `sorry`, zero `native_decide`, standard axioms only): [`Theorem1_2.lean`](Theorem1_2.lean) (Theorem 1 wall-shift asymmetry, Theorem 2(b)–(d) algebraic mod-4 trail law and corollaries), [`Theorem3.lean`](Theorem3.lean) (checkerboard parity, Theorem 3(a) outermost diagonal / forced `LRRRRL` + `RRRRL`, corrected Theorem 3(b) paint-or-erase domino dichotomy on top row and right column + Bartosz Naskręcki's `LL` witness, Theorem 3(c) piece-`B` preparation laws), and [`Theorem4.lean`](Theorem4.lean) (Theorem 4(a) constructive finite-state pigeonhole eventual periodicity). The geometric derivation of the exact Wall-$A$ strip formula $\Phi_A$ from general trajectories and the boundary-isolation reduction in Theorem 4(a) remain paper proofs, independently tested with a plain standard Langton's ant simulator in [`verify_all.py`](verify_all.py). **No impossibility proof for white-outside convex corners of $\{B, X_k\}$ was found**; this report states exactly what is proved and what remains open.

---

## 1. Summary of Statements

### Conventions
- Grid $\mathbb{Z}^2$ with East $= (+1, 0)$, North $= (0, +1)$, headings $d \in \{0=\text{N}, 1=\text{E}, 2=\text{S}, 3=\text{W}\}$.
- Standard Langton's ant: White ($0$) $\to$ turn right `R` ($d \mapsto d + 1 \bmod 4$) and flip to Black ($1$); Black ($1$) $\to$ turn left `L` ($d \mapsto d - 1 \bmod 4$) and flip to White ($0$).
- Global checkerboard invariant: $I := (x + y + d) \bmod 2$ is constant along every trajectory.
- Alphabet $\mathcal{A} = \{B\} \cup \{X_k : k \ge 0\}$, where $B = \mathtt{LRRL}$ has width $w(B) = 2$, length $4$, and turn excess $\delta(B) := \#\text{R} - \#\text{L} = 0$; $X_k$ has width $w(X_k) = 6 + 2k$, length $40 + 12k$, and turn excess $\delta(X_k) = +4$.
- Diagonal coordinates: $u := x + y$, $v := x - y$ (with $u \equiv v \pmod 2$).

---

### Proved Statements

1. **Theorem 1 (Wall-Shift Asymmetry — Correction to the Setting).**
   Let incoming wall $A$ be an eastbound $\{B, X_k\}$ wall (outside North $+y$, shift $\Delta_A = (-1, +1)$ per lap) and outgoing wall $B$ be the same wall rotated $90^\circ$ clockwise (southbound, outside East $+x$). Then wall $B$ shifts by $\Delta_B = (+1, +1)$ per lap. Since the convex corner moves by $\sigma_1 = (+1, +1)$ per lap:
   - Relative to the corner, **wall $A$ shifts by $(-2, 0)$ per lap**, so the corner must create **2 new columns per lap** on wall $A$ (over $m$ laps, a row of pieces $a$ with total width $W(a) = 2m$).
   - Relative to the corner, **wall $B$ shifts by $(0, 0)$ per lap** (it is stationary!). The corner creates **0 new columns per lap** on wall $B$, not 2. Any fixed semi-infinite sequence $b = (b_0, b_1, \dots) \in \mathcal{A}^{\mathbb{N}}$ (periodic or aperiodic) is geometrically compatible with any $(m, a)$.

2. **Theorem 2 (Arithmetic Compatibility and Exact Trail Conservation Law for Repeating Corners).**
   Consider a white-outside convex corner $A \to B$ repeating after $m \ge 1$ laps (shifted by $\sigma_m = (m, m)$), creating block $a = (a_1, \dots, a_p)$ of total width $W(a) = 2m$ on wall $A$ (with $n_B(a)$ pieces $B$, $n_X(a)$ pieces $X_k$, and even starting offsets $x_r \in [0, 2m - 2]$) and joining to a fixed semi-infinite sequence $b$ on wall $B$:
   - **(a) Parity:** Checkerboard parity imposes only the alignment $p_B \equiv p_A + 1 \pmod 2$ between piece-start parities of $A$ and $B$. It excludes **no** $(m, a, b)$ with $W(a) = 2m$.
   - **(b) Exact trail black-square count:** Let $u_{\min} = -2mM$ be a clean piece boundary on wall $A$ ($M$ copies of $a$ west of the corner), $v_A \le -W_0$ any even diagonal deep in wall $A$'s wake, and $v_{\max} \ge v_B \ge W_0 + 2$ clean piece boundaries on wall $B$. Let $T_m(v_A, v_B - 2) \ge 0$ be the number of black squares in one $\sigma_m$-period of the deep interior strip $u \in [u_{\min} - 2m, u_{\min} - 1],\; v \in [v_A, v_B - 2)$, and let $w_t$ ($0 \le t < m$) be the turn word of lap $t$ from piece boundary $u_{\min}$ on $A$ to piece boundary $v_{\max}$ on $B$. Then:
     $$T_m(v_A, v_B - 2) = \sum_{t=0}^{m-1} \bigl(\#\text{R}(w_t) - \#\text{L}(w_t)\bigr) - 4 M m\, n_X(a) - 4 m\, N_X\bigl(b;\;[v_B, v_{\max})\bigr) - 2 v_A\, n_X(a) - \Phi_A(a, 0) - m,$$
     where $N_X(b; [v_B, v_{\max}))$ is the number of $X_k$ pieces on wall $B$ in $[v_B, v_{\max})$, and the exact Wall-$A$ strip invariant is
     $$\Phi_A(a, 0) = m + 4 m\, n_X(a) - 5\, n_X(a) - 2 \sum_{a_r = X_k} (x_r + k).$$
   - **(c) Modulo-4 trail law:** Reducing modulo $4$ cancels $M$, $v_{\max}$, $v_A$ (even), $v_B$, piece ordering in $a$, and all of $b$:
     $$T_m(v_A, v_B - 2) \equiv -m + n_X(a) + 2 \sum_{a_r = X_k} k \equiv 3 n_B(a) + 2 n_X(a) + \sum_{a_r = X_k} k \pmod 4.$$
     (Changing $v_A$ from even to odd shifts the residue by $2 n_X(a) \pmod 4$.)
   - **(d) No arithmetic exclusion:** Parity, $\#\text{R} - \#\text{L}$, and black-square counting exclude **no** $(m, a, b)$ with $W(a) = 2m$ when black squares are permitted in the interior trail. For white-wake walls ($a = B^m, b = B^\infty$), $T_m \equiv 3m \pmod 4$ and the pure corner turn excess satisfies $\Delta_{\text{corner}} = T_m + 2m \ge 2m + ((-m) \bmod 4)$ (so $m = 1$ requires $T_1 \ge 3$ and $\Delta_{\text{corner}} \ge 5$, and a white trail $T_m = 0$ requires $4 \mid m$). For a single $X_k$ ($m = k + 3$), $T_{k+3}(v_A, v_B - 2) \equiv k + 2 \pmod 4$.

3. **Theorem 3 (Outermost Diagonal, Forced Breakthrough Motif, Minimum Tip Size, and Outer-Row Preparation).**
   For **any** white-outside convex corner (repeating or non-repeating) with global parity $I = (x + y + d) \bmod 2$:
   - **(a) Outermost NE diagonal ($x + y = M_t$):** Let $M_t := \max_{s \le \text{end of lap } t}(x_s + y_s)$ (once $M_t$ exceeds the initial black support) and let $S_t \subseteq \{x + y = M_t\}$ be the set of squares visited on $x + y = M_t$ up to lap $t$. Then:
     1. *Parity lock:* $M_t \equiv I + 1 \pmod 2$ for every $t$; hence $M_t$ can only jump by an **even** integer $\ge 2$.
     2. *Single-visit black tip:* Every square in $S_t$ is visited **exactly once** (before $M_t$ increases), entered heading $E$, turning `R`, exiting heading $S$, and left **black**. No square on $x + y = M_t$ can be entered heading $N$ or $S$.
     3. *Forced 6-step breakthrough motif:* The first step past $x + y = M_t$ must begin at a black square $(x, y) \in S_t$ entered heading $E$, and deterministically executes the 6-step word **`LRRRRL`**, leaving $(x, y), (x+1, y), (x+1, y+1)$ black and $(x, y+1)$ white, advancing the maximum to $M_t + 2$, and exiting at $(x - 1, y + 1)$ (on $x + y = M_t$) heading $W$ (back toward incoming wall $A$).
     4. *Minimum tip size:* If $(x - 1, y + 1) \notin S_t$ (white), the ant is deterministically forced to execute **`RRRRL`** next, painting a second square $(x, y + 2)$ on $x + y = M_t + 2$ black. Hence whenever $M_{t+1} = M_t + 2$, if $|S_t| = 1$ then $|S_{t+1}| \ge 2$. In particular, every $m = 1$ repeating convex corner has $|S_t| \ge 2$ on every lap and makes at least $11$ turns on the outermost three diagonals $x + y \in \{M_t, M_t + 1, M_t + 2\}$.
   - **(b) Top-row and right-column domino laws:** Every excursion onto the topmost ever-visited row $y = Y$ (before $Y + 1$ is entered) either paints a parity-aligned horizontal domino $\{(x, Y), (x + 1, Y)\}$ with $x + Y \equiv I \pmod 2$ via `RR`, or erases an adjacent pair of previously painted black squares on $y = Y$ via `LL` (entering on black heading $N$ and turning $W$ onto another black square, then exiting $S$); the leftmost and rightmost visited squares on $y = Y$ remain black until $Y + 1$ is entered. Symmetrically, every excursion onto the rightmost column $x = X$ either paints a vertical domino $\{(X, y), (X, y - 1)\}$ with $X + y \equiv I + 1 \pmod 2$ via `RR` or erases a pair via `LL`, while its topmost and bottommost visited squares remain black. *(Correction noted by Bartosz Naskręcki.)*
   - **(c) Preparation of new pieces on wall $A$:**
     - To prepare a new piece $B$ at $(x_0, t)$ before lap $t$ without visiting row $y \ge t + 1$ above it: $(x_0, t)$ ($x_0 + t \equiv I + 1 \pmod 2$) must be painted by `E -> R -> S` and $(x_0 + 1, t)$ ($(x_0 + 1) + t \equiv I \pmod 2$) by `N -> R -> E`. They cannot be painted by the same horizontal domino.
     - To prepare a new piece $X_k$ at $(x_0, t)$ before lap $t$ without visiting row $y \ge t + 3$ above it: its two topmost required black squares $(x_0 + 2k + 1, t + 2)$ and $(x_0 + 2k + 2, t + 2)$ form a single parity-aligned horizontal domino and can **only** be produced on a white row $t + 2$ by `N -> R -> E -> R -> S` (`RR`).

4. **Theorem 4 (Non-Repeating Convex Corners).**
   - **(a) No bounded-radius non-repeating convex corner exists:** Suppose a white-outside convex corner of $\{B, X_k\}$ has bounded active radius $R$ around $(t, t)$ for all $t \ge 0$ (outside $B_R(t) = [t - R, t + R]^2$, the board matches clean wall $A$ to the west, clean wall $B$ to the south, and white to the north/east, and the ant makes only clean wall-$A$/$B$ piece moves outside $B_R(t)$). Then the corner **must be eventually periodic** (period $m \le O(2^{(2R+1)^2})$). Consequently, any genuinely non-repeating convex corner must have $\limsup_{t \to \infty} R(t) = \infty$.
   - **(b) Laws surviving for unbounded-radius non-repeating corners:** Checkerboard parity ($p_B \equiv p_A + 1 \pmod 2$), all parts of Theorem 3 (outermost diagonal parity lock, single-visit black tip, forced `LRRRRL` breakthrough, $|S_{t+1}| \ge 2$ when $M_{t+1} = M_t + 2$ from $|S_t| = 1$, the corrected paint-or-erase domino laws of Theorem 3(b), and piece-preparation laws), and the finite-time black-square balance over any $T$ laps (with an additional tip-change term $B_{\text{tip}}(T) - B_{\text{tip}}(0)$, which removes the exact mod-4 trail congruence unless $B_{\text{tip}}(T) \equiv B_{\text{tip}}(0) \pmod 4$).

---

### What Is NOT Proved (Open)

1. **Existence or impossibility** of a white-outside convex corner for $\{B, X_k\}$ (for any $m \ge 1$ and any $a$ with $W(a) = 2m$, or for unbounded-radius non-repeating corners). None of Theorems 1–4 rules out a convex corner; indeed, finite white-outside transitions lasting 5–11 laps already exist in `convex/` and `more-walls/`, and the NE-oriented 104-step Langton highway shows there is no local chirality obstruction to advancing a NE tip on a white outside via `LRRRRL`.
2. **Whether any right-turning (eastbound $\to$ southbound) white-outside convex corner exists** for any periodic or data wall in standard Langton's ant.
3. **Whether an unbounded-radius non-repeating convex corner exists** (e.g., emitting drifting joints or growing a widening core).
4. **Sharp lower bounds on total corner word length or radius** beyond the local bounds in Theorems 2–3 ($T_1 \ge 3$, $\Delta_{\text{corner}} \ge 5$, $|S_t| \ge 2$, $\ge 11$ outermost steps for $m = 1$ $B \to B$).

---

## 2. Proofs

### Proof of Theorem 1 (Wall-Shift Asymmetry)

By `more-walls/PROOF.md` (Main Theorem, Claim 6), an eastbound wall $A$ over $\mathcal{A}$ (travel $+x$, outside $+y$) shifts by $\Delta_A = (-1, +1)$ per lap: piece $i$ starts at $(x_i - t, t)$ facing $E$ on lap $t$, staying on the diagonal $u = x + y = x_i$.

The $90^\circ$ clockwise rotation $\rho(x, y) = (y, -x)$ maps $N \mapsto E \mapsto S \mapsto W \mapsto N$, so it preserves right and left turns and is an exact symmetry of standard Langton's ant. Applying $\rho$ to wall $A$ yields the southbound wall $B$ (travel $(0, -1)$, outside $(+1, 0)$), whose per-lap shift is
$$\Delta_B = \rho(-1, +1) = (+1, +1).$$
Piece $j$ on wall $B$ starts at $(t, t - y_j)$ facing $S$ on lap $t$, staying on the diagonal $v = x - y = y_j$.

On lap $t$, wall $A$'s outer edge lies at $y = t + O(1)$ and wall $B$'s outer edge lies at $x = t + O(1)$, so their intersection (the convex corner) moves by $\sigma_1 = (+1, +1)$ per lap. Relative to the corner $(t, t)$:
- Wall $A$ shifts by $\Delta_A - \sigma_1 = (-2, 0)$ per lap (2 columns west per lap), so the corner must generate 2 new columns per lap on wall $A$, i.e., a block $a$ of total width $W(a) = 2m$ in $m$ laps.
- Wall $B$ shifts by $\Delta_B - \sigma_1 = (0, 0)$ per lap, so every piece $b_j$ on wall $B$ remains at constant offset $(0, -y_j)$ south of the corner forever. Thus the corner creates 0 new columns on wall $B$, and $b \in \mathcal{A}^{\mathbb{N}}$ need not even be periodic. $\square$

*(By contrast, for a **concave** corner joining eastbound $A$ to northbound $B$ via $90^\circ$ CCW rotation $\rho^{-1}(x, y) = (-y, x)$, $\Delta_B = \rho^{-1}(-1, +1) = (-1, -1)$ and $\sigma_1^{\text{conc}} = (-1, +1)$, so $A$ is stationary and $B$ is eaten by 2 columns per lap — matching the known $m = 1$ concave corner $X_1 \to B$ in `more-walls/results/c_E52_E4.json`.)*

---

### Proof of Theorem 2 (Parity, Wake Overhang, and Exact Trail Conservation Law)

#### Step 1: Parity
Every piece $P \in \mathcal{A}$ has even width $w(P) \in \{2, 6, 8, \dots\}$, so all piece starts $x_i$ on wall $A$ share one parity $p_A \in \{0, 1\}$, and all piece starts $y_j$ on wall $B$ share one parity $p_B \in \{0, 1\}$. On lap $t$:
- At a piece start on wall $A$: $(x_i - t) + t + 1 \equiv p_A + 1 \pmod 2$.
- At a piece start on wall $B$: $t + (t - y_j) + 2 \equiv p_B \pmod 2$.

Thus $I_A = I_B \iff p_B \equiv p_A + 1 \pmod 2$. Under $\sigma_m = (m, m)$, $\Delta(x + y) = 2m \equiv 0 \pmod 2$ for every $m \ge 1$. This proves (a).

#### Step 2: Single-piece wake offsets, active-band counts, and diagonal cut spills
From the closed-form visit table (`more-walls/PROOF.md`, Proposition 2.3 and Table 3.3) for clean eastbound wall $A$ on lap $0$:
1. **Active rows $y \in \{-1, 0, 1, 2\}$ before lap $0$:**
   - $\mathrm{Tile}(B)$ ($w = 2$) has 2 black squares in $y \ge 0$ (at $(0, 0), (1, 0)$) and 0 in $y = -1$.
   - $\mathrm{Tile}(X_k)$ ($w = 6 + 2k$) has $2 + 2 + (2k + 2) = 6 + 2k = w(X_k)$ black squares in $y \ge 0$, and exactly 2 black squares in $y = -1$ (at $u = 2k + 3, 2k + 4$; every other square on $y = -1$ is white before lap $0$ by direct check of the 31-window table: $C_0(x, -1) = \mathrm{wake}(x - 1) \oplus (|C(x)_{y=-1}| \bmod 2)$).
   - Summing over a block $a$ of total width $W(a) = 2m$ gives
     $$\sum_{x=0}^{2m-1} \sum_{y=-1}^{2} C_0(x, y) = 2m + 2\, n_X(a).$$
2. **Wake overhang and exact wake offsets:**
   In `more-walls/PROOF.md` Step 3, the deep wake color at diagonal $Z = x + y$ ($y \le -2$) is the parity of the 5-column window $(C_{Z-3}, C_{Z-2}, C_{Z-1}, C_Z, C_{Z+1})$. Checking all 31 realized windows in Table 3.3:
   - Immediately before any piece $c(r)$ starting at $x_r$: if $c(r) = B$, then $C_{x_r-1} = \mathtt{B0b}$ and $C_{x_r} = \mathtt{B0a}$, giving $\mathrm{wake}(x_r - 2) = \mathrm{wake}(x_r - 1) = 0$ (windows #1, #22, #24, #27). If $c(r) = X_k$, then $C_{x_r-1} = \mathtt{B1X}$ and $C_{x_r} \in \{\mathtt{X00}, \mathtt{H}\}$, giving $\mathrm{wake}(x_r - 2) = \mathrm{wake}(x_r - 1) = 1$ (windows #2–#4, #23, #25, #26, #28).
   - Inside the shifted interval $[x_r - 2, x_r + w(c(r)) - 3]$: for $c(r) = B$ ($w = 2$), all 2 diagonals are white ($0$ black). For $c(r) = X_k$ ($w = 6 + 2k$), the black wake diagonals occur at the exact 4 offsets
     $$u - x_r \in \{-2,\; -1,\; 2k,\; 2k + 3\}$$
     (specifically: $Z = x_r + 2k$ is `(B0,B0,B1X,X00,T1)`/`(T3,B0,B1X,X00,T1)` for $k=0$ and `(B1X,H,M,J,T1)`/`(M,M,M,J,T1)` for $k \ge 1$; $Z = x_r + 2k + 3$ is `(X00,T1,T2,T3,B0)`/`(J,T1,T2,T3,B0)`; all other offsets in $[0, 2k+3]$ have even-length history $H$ and wake color $0$). Note that 2 offsets are even ($-2, 2k$) and 2 are odd ($-1, 2k+3$).
3. **Diagonal cut spills:**
   Consider a piece boundary at $(0, 0)$ on lap $0$ of eastbound wall $A$ (entering piece $a_1$, preceded by $a_0$), and the half-plane $u = x + y \ge 0$.
   - The preceding piece $a_0$ (ending at $(0, 0)$) always ends with columns $u_{\text{loc}} = w - 2, w - 1$ carrying $(0, 1):[\text{R}], (0, 0):[\text{L}]$ at $x = -1$. Only $(-1, 1):[\text{R}]$ has $x + y = 0 \ge 0$, contributing $+1$ into $u \ge 0$.
   - The entering piece $a_1$ (starting at $(0, 0)$): if $a_1 = B$, all its visits lie in $x \in \{0, 1\}, y \in \{0, 1\}$, so $x + y \ge 0$ (0 steps spill into $u < 0$). If $a_1 = X_k$, its only steps with $x + y < 0$ are $(-1, 0):[\text{R}, \text{L}]$, $(-1, -1):[\text{R}]$, and $(0, -1):[\text{R}]$ (from $P_0, T_2$, independent of $k$), whose signed sum is $(+1 - 1) + (+1) + (+1) = +2$.
   - Hence the net turn-excess difference between steps in $u \ge 0$ and full pieces starting at $u \ge 0$ is
     $$\delta_A(a_1) := (+1) - (0 \text{ or } +2) = \begin{cases} +1 & \text{if } a_1 = B, \\ -1 & \text{if } a_1 = X_k. \end{cases}$$
   - Under $\rho(x, y) = (y, -x)$, $u_A = x_A + y_A$ maps to $v_B = x_B - y_B$. Therefore, cutting southbound wall $B$ at the strict inequality $v < v_{\max}$ (before piece $b_{\text{next}}$) is the exact complement of $u \ge u_{\min}$, giving
     $$\delta_B(b_{\text{next}}) = -\delta_A(b_{\text{next}}) = \begin{cases} -1 & \text{if } b_{\text{next}} = B, \\ +1 & \text{if } b_{\text{next}} = X_k. \end{cases}$$

#### Step 3: Exact diagonal-box identity
Define the finite half-open diagonal box
$$\Omega := \bigl\{(x, y) \in \mathbb{Z}^2 : u_{\min} \le x + y < u_{\max},\; v_{\min} \le x - y < v_{\max}\bigr\},$$
where $u_{\min} = -2mM$ ($M$ copies of $a$ west of the corner, piece boundary before $a_1$), $v_{\max} \ge v_B \ge W_0 + 2$ (piece boundary before $b_{\text{next}}$ on wall $B$), $u_{\max}$ is deep in the white outside after lap $m - 1$, $v_{\min} \ll u_{\min} - 2m$ is deep in the white outside above wall $A$, and $u_{\min} \ll -v_{\max}$.

By the single-square telescoping identity (`reverse/PROOF.md`, Lemma 2) summed over $\Omega$ and laps $t = 0, \dots, m - 1$:
$$\underbrace{\sum_{q \in \Omega} \bigl(C_m(q) - C_0(q)\bigr)}_{\text{LHS}} = \underbrace{\sum_{t=0}^{m-1} \bigl(\#\text{R}_t(\Omega) - \#\text{L}_t(\Omega)\bigr)}_{\text{RHS}}.$$

**Evaluating LHS:** Because the corner repeats shifted by $\sigma_m = (m, m) \leftrightarrow (\Delta u, \Delta v) = (+2m, 0)$, wall $A$ is $2m$-periodic in $u$ (repeating $a$), and wall $B$ moves by $(+2m, 0)$, we have $C_m(u, v) = C_0(u - 2m, v)$ identically everywhere in $\Omega$. Telescoping in $u$ and using $C_0 = 0$ near $u = u_{\max}$ gives
$$\text{LHS} = \sum_{u = u_{\min} - 2m}^{u_{\min} - 1} \sum_{\substack{v_{\min} \le v < v_{\max} \\ v \equiv u \pmod 2}} C_0(u, v).$$
Split $v \in [v_{\min}, v_{\max})$ at an even $v_A \le -W_0$ (deep in wall $A$'s wake) and at $v_B - 2 \ge W_0$ (clean piece-wake boundary on wall $B$):
1. $v < v_A$: clean wall $A$ strip $S_A(u_{\min}, v_A)$.
2. $v_A \le v < v_B - 2$: one $\sigma_m$-period of the corner trail, containing $T_m(v_A, v_B - 2)$ black squares.
3. $v_B - 2 \le v < v_{\max} - 2$: deep wake of wall $B$ covering the pieces of $b$ in $[v_B, v_{\max})$. Each $X_k$ contributes $4$ black $v$-diagonals, each visited $m$ times as $u$ spans $[u_{\min} - 2m, u_{\min} - 1]$ with $u \equiv v \pmod 2$, giving $4 m\, N_X(b; [v_B, v_{\max}))$.
4. $v \in \{v_{\max} - 2, v_{\max} - 1\}$: by Step 2(2), these two diagonals are $(0, 0)$ if $b_{\text{next}} = B$ and $(1, 1)$ if $b_{\text{next}} = X_k$, contributing $0$ (if $b_{\text{next}} = B$) or $+2m$ (if $b_{\text{next}} = X_k$).

**Evaluating RHS:** On each lap $t \in \{0, \dots, m - 1\}$, the ant enters $\Omega$ only across clean wall $A$ at $u = u_{\min}$ and exits $\Omega$ only across clean wall $B$ at $v = v_{\max}$. Since $u$ is invariant under $\Delta_A$ and $v$ is invariant under $\Delta_B$, both cuts remain fixed piece boundaries on every lap $t$. Thus
$$\text{RHS} = \sum_{t=0}^{m-1} \bigl(\#\text{R}(w_t) - \#\text{L}(w_t)\bigr) + m\, \delta_A(a_1) + m\, \delta_B(b_{\text{next}}).$$

**Cancellation at wall $B$:** Notice that
$$m\, \delta_B(b_{\text{next}}) - (\text{term 4 of LHS}) = \begin{cases} m(-1) - 0 = -m & \text{if } b_{\text{next}} = B, \\ m(+1) - 2m = -m & \text{if } b_{\text{next}} = X_k, \end{cases}$$
which is universally $-m$, completely independent of $b_{\text{next}}$!

#### Step 4: Exact evaluation of $\Phi_A(a, v_A) := S_A(-2mM, v_A) - 4 M m\, n_X(a) - m\, \delta_A(a_1)$
For even $v_A$, shifting $v_A$ by $-2$ removes one full row of wall $A$'s deep wake ($4 n_X(a)$ black squares), so $\Phi_A(a, v_A) = \Phi_A(a, 0) + 2 v_A\, n_X(a)$.

To compute $\Phi_A(a, 0)$, write $v = u - 2y < 0 \iff y \ge \lfloor u/2 \rfloor + 1$ and substitute $u' = u + 2m(M + 1) \in \{0, \dots, 2m - 1\}$. Then $\lfloor u/2 \rfloor = \lfloor u'/2 \rfloor - m(M + 1)$. Splitting $y \in [\lfloor u'/2 \rfloor - m(M + 1) + 1,\; 2]$ at $y = -2$:
- Wake rows ($y \le -2$): there are $m(M + 1) - 2 - \lfloor u'/2 \rfloor$ rows at each $u'$, contributing
  $$4 m(M + 1)\, n_X(a) - 8\, n_X(a) - \sum_{u'=0}^{2m-1} \lfloor u'/2 \rfloor\, \mathrm{wake}(u').$$
- Active rows ($y \in \{-1, 0, 1, 2\}$): by Step 2(1), this contributes $2m + 2 n_X(a)$.

Now evaluate $\sum_{u'=0}^{2m-1} \lfloor u'/2 \rfloor\, \mathrm{wake}(u')$ piece by piece using Step 2(2). Each piece $a_r = X_k$ starting at even $x_r \in [0, 2m - 2]$ owns the 4 unwrapped wake positions $x_r + o$ for $o \in \{-2, -1, 2k, 2k + 3\}$, whose sum of $\lfloor (x_r + o)/2 \rfloor$ is
$$\bigl(\tfrac{x_r}{2} - 1\bigr) + \bigl(\tfrac{x_r}{2} - 1\bigr) + \bigl(\tfrac{x_r}{2} + k\bigr) + \bigl(\tfrac{x_r}{2} + k + 1\bigr) = 2 x_r + 2k - 1.$$
Wrap-around modulo $2m$ affects only $r = 1$ ($x_1 = 0$) when $a_1 = X_k$: wrapping $u' = -2, -1$ to $2m - 2, 2m - 1$ increases $\lfloor u'/2 \rfloor$ by $+m$ each (total $+2m$). Combining with $-m\,\delta_A(a_1)$:
- If $a_1 = B$: wrap $= 0$, $-m\,\delta_A(B) = -m \implies$ total $-m$.
- If $a_1 = X_k$: wrap $= -2m$ (from the minus sign), $-m\,\delta_A(X_k) = +m \implies +m - 2m = -m$.

Thus the $a_1$-dependence cancels identically, yielding the exact integer formula
$$\Phi_A(a, 0) = 4 m\, n_X(a) - 8\, n_X(a) + 2m + 2\, n_X(a) - m - \sum_{a_r = X_k} (2 x_r + 2k - 1) = m + 4 m\, n_X(a) - 5\, n_X(a) - 2 \sum_{a_r = X_k} (x_r + k).$$
Equating LHS and RHS gives the exact integer equation in Theorem 2(b).

#### Step 5: Reduction modulo 4
On each lap $t$, $w_t$ starts facing $E$ ($1$) and ends facing $S$ ($2$), so $\#\text{R}(w_t) - \#\text{L}(w_t) \equiv 2 - 1 = +1 \pmod 4$. Summing over $t = 0, \dots, m - 1$ gives $+m \pmod 4$, which cancels the $-m$ term! Moreover, $4 M m\, n_X(a)$, $4 m\, N_X$, $2 v_A\, n_X(a)$ (for even $v_A$), $4 m\, n_X(a)$, and $2 x_r$ (since every $x_r$ is even) are all $0 \pmod 4$. Therefore
$$T_m(v_A, v_B - 2) \equiv -\Phi_A(a, 0) \equiv -m + n_X(a) + 2 \sum_{a_r = X_k} k \pmod 4.$$
Substituting $m = n_B(a) + 3 n_X(a) + \sum_{a_r = X_k} k$ gives $3 n_B(a) + 2 n_X(a) + \sum k \pmod 4$. If $v_A$ is shifted by $1$ (to odd), one $v$-line of wall $A$'s wake is added/removed; since each $X_k$ has 2 even and 2 odd wake diagonals, this shifts $T_m$ by $2 n_X(a) \pmod 4$. This proves Theorem 2. $\square$

---

### Proof of Theorem 3 (Outermost Diagonal, Forced Breakthrough, and Preparation Laws)

#### Part (a): Outermost NE diagonal $x + y = M$
Suppose up to step time $T$, no square with $x + y > M$ has been visited, the board is initially white in $x + y \ge M$, and at least one square $q = (x, y)$ with $x + y = M$ has been visited.
1. **First visit and parity lock:** To enter $q$ from $x + y \le M$, the ant must come from $x + y = M - 1$, so its entry heading is $E$ or $N$. Since $q$ is white on its first visit, the ant turns `R`. If entry were $N$, turning `R` would exit $E$ to $(x + 1, y)$ with $(x + 1) + y = M + 1 > M$, impossible. Hence the first visit enters heading $E$ ($d = 1$), turns `R`, paints $q$ black, and exits heading $S$ ($d = 2$). By checkerboard parity,
   $$M + 1 = x + y + 1 \equiv I \pmod 2 \implies M \equiv I + 1 \pmod 2.$$
   Therefore, any subsequent maximum $M' > M$ must also satisfy $M' \equiv I + 1 \pmod 2$, so $M' - M$ is a positive even integer.
2. **Single visit while $x + y \le M$:** Because $x + y = M \equiv I + 1 \pmod 2$, any visit to any square on $x + y = M$ has heading $d \equiv 1 \pmod 2$, i.e., $d \in \{E, W\}$. While $x + y > M$ remains unvisited, entry heading $W$ is impossible (it comes from $x + y = M + 1$), so every visit to $x + y = M$ enters heading $E$. If a square $q \in S_t$ (now black) is visited a second time, entering heading $E$ on black turns `L` and exits heading $N$ to $(x, y + 1)$ on $x + y = M + 1$, breaking through the frontier! Thus every square in $S_t$ is visited at most once before $M$ increases and remains black.
3. **Forced 6-step breakthrough motif `LRRRRL`:** Consider the very first step entering $x + y = M + 1$. By parity, any square on $x + y = M + 1$ has $x + y \equiv I \pmod 2$, so it can only be entered heading $N$ or $S$. Entering from $x + y = M$ therefore forces heading $N$, which comes from a square $q = (x, y)$ on $x + y = M$ leaving heading $N$. By (2), $q$ must be entered heading $E$ and must be **black** (so $q \in S_t$). Now trace the next 6 steps deterministically, using that $(x, y + 1), (x + 1, y + 1), (x + 1, y)$ all have $x' + y' \ge M + 1$ and are initially white:
   - Step 0: $(x, y)$ [Black], $E \xrightarrow{\mathtt{L}} N$, flip to W, move to $(x, y + 1)$.
   - Step 1: $(x, y + 1)$ [White], $N \xrightarrow{\mathtt{R}} E$, flip to B, move to $(x + 1, y + 1)$ (on $M + 2$!).
   - Step 2: $(x + 1, y + 1)$ [White], $E \xrightarrow{\mathtt{R}} S$, flip to B, move to $(x + 1, y)$.
   - Step 3: $(x + 1, y)$ [White], $S \xrightarrow{\mathtt{R}} W$, flip to B, move to $(x, y)$.
   - Step 4: $(x, y)$ [now White], $W \xrightarrow{\mathtt{R}} N$, flip to B, move to $(x, y + 1)$.
   - Step 5: $(x, y + 1)$ [now Black], $N \xrightarrow{\mathtt{L}} W$, flip to W, move to $(x - 1, y + 1)$ (on $M$).

   This executes **`LRRRRL`**, advances the maximum to $M + 2$, leaves $(x, y), (x + 1, y), (x + 1, y + 1)$ black and $(x, y + 1)$ white, and exits at $(x - 1, y + 1)$ heading $W$.
4. **Minimum tip size:** Upon arriving at $(x - 1, y + 1)$ (on $M$) heading $W$: if $(x - 1, y + 1) \notin S_t$, it is white (unvisited before this breakthrough). Then the next 5 steps are forced:
   - $(x - 1, y + 1)$ [W]: $W \xrightarrow{\mathtt{R}} N$ to $(x - 1, y + 2)$ [W, on $M + 1$];
   - $(x - 1, y + 2)$ [W]: $N \xrightarrow{\mathtt{R}} E$ to $(x, y + 2)$ [W, on $M + 2$];
   - $(x, y + 2)$ [W]: $E \xrightarrow{\mathtt{R}} S$ to $(x, y + 1)$ [W, restored by Step 5!];
   - $(x, y + 1)$ [W]: $S \xrightarrow{\mathtt{R}} W$ to $(x - 1, y + 1)$ [now B];
   - $(x - 1, y + 1)$ [B]: $W \xrightarrow{\mathtt{L}} S$ to $(x - 1, y)$ (on $M - 1$).

   This executes **`RRRRL`** (11 total steps with `LRRRRL`) and paints a **second** square $(x, y + 2)$ on $x + y = M + 2$ black. If $M_{t+1} = M_t + 2$, by (2) neither $(x + 1, y + 1)$ nor $(x, y + 2)$ can be erased during lap $t + 1$, so $|S_{t+1}| \ge 2$. If $|S_t| = 1$, then $(x - 1, y + 1)$ is automatically outside $S_t$, forcing $|S_{t+1}| \ge 2$. In an $m = 1$ repeating corner, $M_{t+1} = M_t + 2$ and $|S_{t+1}| = |S_t|$, forcing $|S_t| \ge 2$; moreover, painting $\ge 2$ squares on $M_t + 2$ takes either 1 breakthrough + `RRRRL` (11 steps) or $\ge 2$ breakthroughs ($\ge 12$ steps, actually $\ge 13$ including the exit `L` at $(x - 1, y + 1)$).

#### Part (b): Top-row and right-column domino laws
Let $y = Y$ be the maximum $y$-coordinate visited up to time $T$ (initially white). Any excursion onto $y = Y$ enters some square $(x, Y)$ heading $N$ ($d = 0$, so $x + Y \equiv I \pmod 2$):
- If $(x, Y)$ is **white**, the ant turns `R`, paints $(x, Y)$ black, and moves $E$ to $(x + 1, Y)$. If $(x + 1, Y)$ were already black, entering heading $E$ would turn `L` into $(x + 1, Y + 1)$, contradicting maximality of $Y$; hence $(x + 1, Y)$ is white, turns `R`, is painted black, and exits $S$ to $(x + 1, Y - 1)$. Thus a white entry paints a parity-aligned domino $\{(x, Y), (x + 1, Y)\}$ ($x + Y \equiv I \pmod 2$) via `RR`.
- If $(x, Y)$ is **black** (a later visit), the ant turns `L`, erases $(x, Y)$ to white, and moves $W$ to $(x - 1, Y)$. If $(x - 1, Y)$ were white, entering heading $W$ would turn `R` into $(x - 1, Y + 1)$, contradicting maximality of $Y$; hence $(x - 1, Y)$ must also be black, turns `L`, is erased to white, and exits $S$ to $(x - 1, Y - 1)$. Thus a black entry erases the pair $\{(x - 1, Y), (x, Y)\}$ via `LL` (for example, starting from black squares $(0,-1),(1,-1),(2,-1)$ with the ant at $(0,-1)$ facing $E$, the first 11 turns `L RR LL RR RR LL` erase $(2,0)$ and $(1,0)$ without entering row $1$).

In particular, a second visit to the leftmost visited square $(x_{\min}, Y)$ (heading $N$ on black) turns `L` to white $(x_{\min} - 1, Y)$, which turns `R` into row $Y + 1$; a second visit to the rightmost visited square $(x_{\max}, Y)$ (heading $E$ on black) turns `L` directly into row $Y + 1$. Thus both outermost endpoints stay black until $Y + 1$ is entered. The right-column statement follows by $90^\circ$ clockwise rotation.

#### Part (c): Preparation of new pieces on wall $A$
On lap $t$, a piece at $(x_0, t)$ on wall $A$ starts heading $E$ ($d = 1$), so $x_0 + t + 1 \equiv I \pmod 2$, i.e. $x_0 + t \equiv I + 1 \pmod 2$.
- For $B$: required blacks before lap $t$ are $(x_0, t)$ (sum $\equiv I + 1 \implies d \in \{E, W\}$) and $(x_0 + 1, t)$ (sum $\equiv I \implies d \in \{N, S\}$), with row $y \ge t + 1$ white above them. If row $y \ge t + 1$ above $\{x_0, x_0 + 1\}$ is unvisited before lap $t$, $(x_0, t)$ cannot be painted by $W \xrightarrow{\mathtt{R}} N$ (which enters $(x_0, t + 1)$), so it must be painted by $E \xrightarrow{\mathtt{R}} S$; and $(x_0 + 1, t)$ cannot be entered heading $S$ (from $(x_0 + 1, t + 1)$), so it must be painted by $N \xrightarrow{\mathtt{R}} E$. Thus they belong to two different horizontal dominoes $\{(x_0 - 1, t), (x_0, t)\}$ and $\{(x_0 + 1, t), (x_0 + 2, t)\}$.
- For $X_k$: by `more-walls/PROOF.md` Section 3.3, the topmost required blacks before lap $t$ are $(x_0 + 2k + 1, t + 2)$ (sum $\equiv x_0 + t + 1 \equiv I \pmod 2$) and $(x_0 + 2k + 2, t + 2)$ (sum $\equiv I + 1 \pmod 2$), with $y \ge t + 3$ white above them. By Part (b) applied to row $t + 2$, if row $y \ge t + 3$ above them is unvisited before lap $t$, the unique turn sequence painting both squares on a white row $t + 2$ is $N \xrightarrow{\mathtt{R}} E \xrightarrow{\mathtt{R}} S$ (`RR`). $\square$

---

### Proof of Theorem 4 (Bounded-Radius Eventual Periodicity and Unbounded-Radius Laws)

Suppose a white-outside convex corner of $\{B, X_k\}$ has bounded active radius $R$: on every lap $t \ge 0$, outside the finite box $B_R(t) := [t - R, t + R]^2$, the board matches clean wall $A$ to the west, clean wall $B$ to the south, and white to the north/east, and the ant executes only clean piece moves of wall $A$ (to the west) and wall $B$ (to the south) whenever outside $B_R(t)$.

Enlarge $R$ by $6$ if necessary so that the exit boundary of $B_R(t)$ on clean wall $B$ lies at a fixed piece boundary $v_B$ (remember by Theorem 1 wall $B$ is stationary relative to $(t, t)$!). On every lap $t$:
1. **Wall $B$ boundary ($y = t - R$):** Once the ant exits $B_R(t)$ at piece boundary $v_B$ onto clean wall $B$, by `more-walls/PROOF.md` Lemma 3.1 (rotated $90^\circ$ CW), piece $b_0$ starting at $v_B$ overhangs at most 1 row into $B_R(t)$ (in a fixed way determined by $b_0$), and no piece further south ever touches $y \ge t - R$. Thus the exterior south of $B_R(t)$ sends **zero** time-varying information into $B_R(t)$.
2. **White outside ($x > t + R$ or $y > t + R$):** Always white, sending zero time-varying information.
3. **Wall $A$ boundary ($x = t - R$):** Consider the clean wall-$A$ piece straddling or immediately west of $x = t - R$ on lap $t$.
   - If $x = t - R$ lies at a piece boundary, or within the fixed-width prefix/suffix of $B$ or $X_k$ (columns $u_{\text{loc}} = 0$ or $u_{\text{loc}} \in [2k, 2k + 5]$), then by `more-walls/PROOF.md` Lemma 3.1, the Universal Seam State `(., ., #, ., .)` isolates the piece from all earlier pieces to the west. Thus the ant's entry pose and local seam state at $x = t - R$ take only finitely many values.
   - If $x = t - R$ lies inside the arbitrarily wide middle `M` region $1 \le u_{\text{loc}} \le 2k - 1$ of an $X_k$ piece (say at an even offset $u_{\text{loc}} = 2j \ge 2$; shift the west edge by 1 if odd), then by `more-walls/PROOF.md` Lemma 2.1: Pass 1 ($R_1$) enters $x \ge t - R$ at $(t - R, t, E)$ (independent of $j$); if the corner subsequently sends the ant back west across $x = t - R$ at $(t - R - 1, t + 1, W)$ (starting $L_1$), the ant deterministically runs $(\mathtt{LLRR})^{j-1}$, turns around via $T_2 = \mathtt{LLLL}$ at the piece head $u_{\text{loc}} = 0$, and returns via $(\mathtt{RRLL})^{j-1}$ to the **exact same** pose $(t - R, t, E)$, having modified **only** squares in $x < t - R$ — completely independent of $j \ge 1$!
4. **Finite-state determinism:** Let $\Sigma_t := (F_t,\; \tau_t)$ consist of the coloring $F_t \in \{0, 1\}^{(2R+1)^2}$ of $B_R(t)$ before lap $t$ together with the finite entry-boundary descriptor $\tau_t$ (encoding which finite offset / seam / open-`M` bounce state applies at the west edge $x = t - R$). Since wall $A$ shifts west by 2 columns per lap relative to $B_R(t)$, the column at the west edge of $B_R(t + 1)$ was already strictly inside $B_R(t)$ (at $x = t - R + 2$) on lap $t$, so $\tau_{t+1}$ and $F_{t+1}$ are uniquely determined by $\Sigma_t$. Since $\Sigma_t$ takes only finitely many values ($O(2^{(2R+1)^2})$), by the Pigeonhole Principle there exist $0 \le t_0 < t_0 + m$ with $\Sigma_{t_0 + m} = \Sigma_{t_0}$, whence $\Sigma_{t + m} = \Sigma_t$ for all $t \ge t_0$.

Hence no bounded-radius non-repeating convex corner exists. Finally, for an unbounded-radius non-repeating corner, Theorem 3 never uses periodicity (it applies to every prefix of the trajectory), parity never uses periodicity, and applying Lemma 2 to a large diagonal box over laps $0, \dots, T - 1$ yields the finite-time black-square balance with the non-cancelling tip term $B_{\text{tip}}(T) - B_{\text{tip}}(0)$. $\square$

---

## 3. Plain-Ant Verification Summary

All formulas and theorems were independently verified with a plain standard Langton's ant simulator in [`verify_all.py`](verify_all.py). Every test passed:

| Test | Target / Example | What Was Verified | Negative Control |
|---|---|---|---|
| **Test 1** | Mixed `X1 B X0` eastbound & $90^\circ$ CW southbound | Plain ant confirms $\Delta_A = (-1, +1)$ and $\Delta_B = (+1, +1) = \sigma_1$ over 3 laps. | — |
| **Test 2** | $X_0 \dots X_8$ and 200 random blocks $a$ ($k \le 8$) | Exact wake offsets $\{-2, -1, 2k, 2k+3\}$, active counts, diagonal spills $\delta_A, \delta_B$, exact integer $\Phi_A(a, 0)$, and mod-4 formula. | — |
| **Test 3A** | Tail-eating convex `B -> B` ($m = 1$) | Plain ant runs 25 laps; diagonal-box $\text{LHS} = \text{RHS} = 1$, $\#\text{R} - \#\text{L} = +1$, $T_1 = -1 \equiv 3 \pmod 4$. | Truncating tail to 8 squares breaks cleanly at lap 9. |
| **Test 3B** | Concave `E52 (X1) -> E4 (B)` ($m = 1$, **non-white wake**, `more-walls/results/c_E52_E4.json`) | Plain ant runs 30 laps; rigid $(-1, +1)$ shift, diagonal-box $\text{LHS} = \text{RHS} = 18$, clean $X_1$ wake (4 blacks / 8 diagonals), trail $T_1 = 5 \equiv 1 \pmod 4$. | Flipping 1 square at $(-25, 25)$ breaks trajectory immediately. |
| **Test 3C** | Concave `E4 (B) -> E4 (B)` ($m = 1$, `corners/corners.txt`) | Plain ant runs 30 laps; $\text{LHS} = \text{RHS} = 1$, trail $T_1 = 1 \equiv 1 \pmod 4$. | Flipping 1 square at $(-25, 25)$ breaks trajectory immediately. |
| **Test 3D** | Convex `V -> V` ($m = 2$, `convex/README.md`) | Plain ant runs 28 laps; rigid $(-4, +4)$ shift, box $\text{LHS} = \text{RHS} = 30$, trail $T_2 = 14 \equiv 2 \pmod 4$; NW frontier jumps $91 \to 93 \to 95$ via exact `LRRRRL` twice, $|S_{24}| = 3 \ge 2$ all `(N, R)`. | Flipping 1 square at $(-48, 46)$ breaks trajectory immediately. |
| **Test 4** | NE-oriented 104-step Langton highway (all-white start) | All 43 consecutive frontier breakthroughs satisfy $M \equiv I + 1 \pmod 2$, jump $M \to M + 2$, and execute exact `LRRRRL`; all 34 consecutive new top rows obey the parity-aligned `RR` Domino Law. | Pre-placing 1 black square outside at $(37, 15)$ changes breakthrough from `LRRRRL` to `LLLLRR`. |

Written with AI agents (Gemini, Claude).

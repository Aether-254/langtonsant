# The Wall Wake Law and Consequences for Time-Reversed Corners

Paper proof, not checked by Lean. The statements in Sections 1–3 and Theorem 2 are proved from the definition of standard Langton's ant. Section 5 records **independent numerical tests** using a plain standard ant on a Python `set` of black squares (`test_wake_law.py`). Section 6 states exactly what **does** and **does not** follow for time-reversed corners.

---

## 1. Model and Exact Symmetries

Standard Langton's ant evolves on $\mathbb{Z}^2$ with board colouring $C : \mathbb{Z}^2 \to \{0, 1\}$ ($0$ = white, $1$ = black) and ant pose $(p, d) \in \mathbb{Z}^2 \times \{0, 1, 2, 3\}$ (headings $0=\text{N}, 1=\text{E}, 2=\text{S}, 3=\text{W}$ with unit step vectors $v_0=(0,1)$, $v_1=(1,0)$, $v_2=(0,-1)$, $v_3=(-1,0)$). One step $T(p, d, C) = (p', d', C')$ is:
- read $c = C(p)$;
- turn right ($t = \text{R}$, $\sigma(0) = +1$) if $c = 0$, or left ($t = \text{L}$, $\sigma(1) = -1$) if $c = 1$:
  $$d' = (d + \sigma(c)) \bmod 4;$$
- flip $C'(p) = 1 - c$ (leaving $C'(u) = C(u)$ for $u \neq p$);
- step $p' = p + v_{d'}$.

### Lemma 1 (Exact time-reversal involution without spatial reflection)
Define $J(p, d, C) := (p - v_d,\; (d + 2) \bmod 4,\; C)$. Then:
1. $J^2 = \mathrm{id}$.
2. $T \circ J \circ T = J$, hence $J \circ T^N \circ J = T^{-N}$ for every $N \in \mathbb{Z}$.
3. If an $N$-step forward trajectory produces turn word $w = t_0 t_1 \dots t_{N-1}$, the $N$-step trajectory starting from $J(T^N(p_0, d_0, C_0))$ visits the exact same squares in reverse order, ends at $J(p_0, d_0, C_0)$, and produces the swapped-reversed turn word
   $$w^{\text{rev}} := \overline{t_{N-1}}\,\overline{t_{N-2}}\dots\overline{t_0}, \qquad \overline{\text{R}} = \text{L},\; \overline{\text{L}} = \text{R}.$$

**Proof.**
1. Since $v_{(d+2)\bmod 4} = -v_d$, $J(J(p, d, C)) = (p - v_d - (-v_d),\; (d+4)\bmod 4,\; C) = (p, d, C)$.
2. Let $(p', d', C') = T(p, d, C)$ with $c = C(p)$, $d' = (d + \sigma(c)) \bmod 4$, $p' = p + v_{d'}$. Then
   $$J(p', d', C') = (p' - v_{d'},\; (d'+2)\bmod 4,\; C') = (p,\; (d'+2)\bmod 4,\; C').$$
   Applying $T$ to this state reads $C'(p) = 1 - c$, so it turns by $\sigma(1 - c) = -\sigma(c)$ (making the opposite turn letter $\overline{t}$), reaches heading $((d'+2) - \sigma(c)) \bmod 4 = (d+2)\bmod 4$, flips $C'(p)$ back to $c$ (restoring $C$), and steps to $p + v_{(d+2)\bmod 4} = p - v_d$. Thus $T(J(T(p, d, C))) = (p - v_d, (d+2)\bmod 4, C) = J(p, d, C)$.
3. Follows directly by induction on $N$ from the single-step computation in (2). $\blacksquare$

### Remark (Mirror + colour inversion symmetry)
Let $M(x, y) = (-x, y)$ be horizontal reflection (acting on headings by $M(0)=0, M(1)=3, M(2)=2, M(3)=1$) and $\overline{C}(q) = 1 - C(M^{-1}(q))$ be reflected colour inversion. Then $K(p, d, C) := (M(p), M(d), \overline{C})$ satisfies $K \circ T = T \circ K$ (both $M$ and colour inversion swap $\text{R} \leftrightarrow \text{L}$, so they cancel) and $K$ reverses wall chirality (East $\leftrightarrow$ West). Combining $J$ and $K$ gives the only other exact time-reversing symmetry of standard Langton's ant up to Euclidean rotations/translations; it swaps white and black outside/wake.

---

## 2. Assumptions and Definitions for the Wall Wake Law

Rotate the plane so the wall runs horizontally (along $x$) and advances into the $+y$ direction ("outside"). Let $q \ge 1$ be the number of laps in one full wall cycle and $P \ge 1$ be a common horizontal spatial period. We assume:

- **(A1) Horizontal periodicity of board and $q$ laps:**
  The initial board $C_0$ satisfies $C_0(x + P, y) = C_0(x, y)$ for all $(x, y) \in \mathbb{Z}^2$. In each lap $j \in \{0, 1, \dots, q-1\}$, the ant executes a bi-infinite periodic trajectory $(p^{(j)}_s, d^{(j)}_s)_{s \in \mathbb{Z}}$ of turn period $n_j \ge 1$ (turn word $W_j = t^{(j)}_0 \dots t^{(j)}_{n_j-1} \in \{\text{R}, \text{L}\}^{n_j}$) satisfying
  $$p^{(j)}_{s + n_j} = p^{(j)}_s + (\varepsilon_j P, 0), \qquad d^{(j)}_{s + n_j} = d^{(j)}_s, \qquad \varepsilon_j \in \{+1, -1\}.$$
  *(Important scaling note: If the minimal repeating turn word $w_j$ of lap $j$ advances by $\varepsilon_j L_j$ columns with $L_j \mid P$, then $W_j = w_j^{P/L_j}$ is the word scaled to the common period $P$. Different laps may have different minimal displacements $L_j$ or even opposite travel directions $\varepsilon_j \in \{+1, -1\}$, as long as $\varepsilon_j \neq 0$.)*

- **(A2) Bounded active strip:**
  Because each $W_j$ is finite and $y^{(j)}_{s+n_j} = y^{(j)}_s$, the vertical coordinates visited across all $q$ laps are bounded:
  $$Y_{\min} := \min_{0 \le j < q}\min_{0 \le s < n_j} y^{(j)}_s, \qquad Y_{\max} := \max_{0 \le j < q}\max_{0 \le s < n_j} y^{(j)}_s.$$

- **(A3) Periodic advancement with net rise $R_q > 0$:**
  Let $C_j$ be the board before lap $j$ (so $C_q$ is the board after all $q$ laps; Lemma 2 below shows $C_{j+1}$ is well-defined pointwise). There exist $S_q \in \mathbb{Z}$ and $R_q \ge 1$ such that the active region and outside reproduce themselves shifted by $(S_q, R_q)$:
  $$C_q(x, y) = C_0(x - S_q, y - R_q) \qquad \text{for all } x \in \mathbb{Z} \text{ and all } y \ge Y_{\min} + R_q.$$
  *(Note: We do **not** require $C_0$ to already possess an infinite periodic wake below $Y_{\min}$; a finite-depth initial wall satisfies (A3). Individual laps may have rise $0$ or even negative rise, provided the net rise $R_q$ over all $q$ laps is strictly positive.)*

- **(A4) Outside rows and white-outside specialization:**
  Fix any integer $Y_{\text{top}} \ge Y_{\max}$. The $R_q$ rows $y \in [Y_{\text{top}} + 1, Y_{\text{top}} + R_q]$ lie strictly above every visit of laps $0, \dots, q-1$ and enter the shifted region $y \le Y_{\text{top}} + R_q$ for the next cycle; denote their black count per period $P$ by
  $$B_{\text{out}} := \sum_{y = Y_{\text{top}} + 1}^{Y_{\text{top}} + R_q} \sum_{x = 0}^{P - 1} C_0(x, y).$$
  We say the wall has a **white outside** if there exists $Y_{\text{out}} \in \mathbb{Z}$ such that $C_0(x, y) = 0$ for all $y > Y_{\text{out}}$. Taking $Y_{\text{top}} := \max(Y_{\max}, Y_{\text{out}})$ then guarantees $B_{\text{out}} = 0$.

- **Definition of "deep wake":**
  In cycle $N \ge 0$ (laps $Nq, \dots, (N+1)q - 1$), by (A3) the ant executes the $(N S_q, N R_q)$-translate of cycle $0$, visiting only rows $y \in [Y_{\min} + N R_q, Y_{\max} + N R_q]$. Consequently, after cycle $N$ completes, the $R_q$ rows
  $$y \in [Y_{\min} + N R_q,\; Y_{\min} + (N+1)R_q - 1]$$
  lie strictly below $Y_{\min} + (N+1)R_q$ and are **never visited again** by any later cycle $N' > N$. Their pattern is permanently frozen and equals the $(N S_q, N R_q)$-translate of the block $[Y_{\min}, Y_{\min} + R_q - 1]$ left by cycle $0$:
  $$C_{(N+1)q}(x, y) = C_q(x - N S_q, y - N R_q) \qquad (Y_{\min} + N R_q \le y < Y_{\min} + (N+1)R_q).$$
  The **deep wake** consists of these permanently frozen rows behind the advancing active strip (or, in the bi-infinite stationary wall where $C_q(x, y) = C_0(x - S_q, y - R_q)$ holds for all $y \in \mathbb{Z}$, all rows $y < Y_{\min}$). Its black square count per period $P$ and cycle rise $R_q$ is
  $$B_{\text{wake}} := \sum_{y = Y_{\min}}^{Y_{\min} + R_q - 1} \sum_{x = 0}^{P - 1} C_q(x, y) \in \{0, 1, \dots, P R_q\}.$$

---

## 3. Proof of the Generalized and White-Outside Wake Law

### Lemma 2 (Pointwise colour change in a single lap)
Under (A1), during lap $j$, every square $u \in \mathbb{Z}^2$ is visited at most $n_j$ times. Therefore $C_{j+1}(u)$ is well-defined and
$$C_{j+1}(u) - C_j(u) = \sum_{\substack{s \in \mathbb{Z} \\ p^{(j)}_s = u}} \operatorname{sgn}(t^{(j)}_s), \qquad \operatorname{sgn}(\text{R}) = +1,\; \operatorname{sgn}(\text{L}) = -1.$$

**Proof.** For each residue $r \in \{0, \dots, n_j - 1\}$, $x^{(j)}_{r + k n_j} = x^{(j)}_r + k \varepsilon_j P$ is strictly monotone in $k \in \mathbb{Z}$ (since $\varepsilon_j P \neq 0$), so at most one $k$ hits $u_x$. Thus $u$ is visited at finitely many step times $s_1 < s_2 < \dots < s_m$ ($0 \le m \le n_j$). Let $c_0 = C_j(u)$ and let $c_i$ be the colour of $u$ immediately after step $s_i$ (so $c_m = C_{j+1}(u)$). At step $s_i$: if $c_{i-1} = 0$, then $t^{(j)}_{s_i} = \text{R}$ and $c_i = 1$, so $c_i - c_{i-1} = +1 = \operatorname{sgn}(t^{(j)}_{s_i})$; if $c_{i-1} = 1$, then $t^{(j)}_{s_i} = \text{L}$ and $c_i = 0$, so $c_i - c_{i-1} = -1 = \operatorname{sgn}(t^{(j)}_{s_i})$. Summing over $i = 1, \dots, m$ telescopes to $c_m - c_0 = \sum_{i=1}^m \operatorname{sgn}(t^{(j)}_{s_i})$. $\blacksquare$

### Lemma 3 (Net black-square change per period in one lap)
Let $F := \{0, 1, \dots, P-1\} \times [Y_{\min}, Y_{\text{top}} + R_q]$. Under (A1)–(A2) and $Y_{\text{top}} \ge Y_{\max}$, for each $j \in \{0, \dots, q-1\}$,
$$\sum_{u \in F} \bigl(C_{j+1}(u) - C_j(u)\bigr) = \#\text{R}(W_j) - \#\text{L}(W_j).$$

**Proof.** Every square $p^{(j)}_s$ visited in lap $j$ has $y^{(j)}_s \in [Y_{\min}, Y_{\max}] \subseteq [Y_{\min}, Y_{\text{top}} + R_q]$. Thus $p^{(j)}_s \in F \iff 0 \le x^{(j)}_s < P$. For each $r \in \{0, \dots, n_j - 1\}$, write $x^{(j)}_r = q_r P + \tilde{x}_r$ with $q_r = \lfloor x^{(j)}_r / P \rfloor \in \mathbb{Z}$ and $\tilde{x}_r \in \{0, \dots, P-1\}$. Since $\varepsilon_j \in \{+1, -1\}$, the unique integer $k$ satisfying $0 \le x^{(j)}_{r + k n_j} < P$ is $k_r = -\varepsilon_j q_r$. Hence $r \mapsto r + k_r n_j$ is a bijection from $\{0, \dots, n_j - 1\}$ onto $S_j := \{s \in \mathbb{Z} : p^{(j)}_s \in F\}$, and by periodicity $t^{(j)}_{r + k_r n_j} = t^{(j)}_r$. Summing Lemma 2 over $u \in F$ (finite sum, every term finite) yields
$$\sum_{u \in F} \bigl(C_{j+1}(u) - C_j(u)\bigr) = \sum_{s \in S_j} \operatorname{sgn}(t^{(j)}_s) = \sum_{r=0}^{n_j - 1} \operatorname{sgn}(t^{(j)}_r) = \#\text{R}(W_j) - \#\text{L}(W_j). \quad \blacksquare$$

*(Note: This proof avoids any cylinder-aliasing assumption. Even if a single period of $W_j$ visits squares spanning multiple copies of $\{0,\dots,P-1\}$ in $x$, each step $r$ of the period contributes to exactly one square in $F$, via its unique translate $r + k_r n_j$.)*

### Theorem 1 (Generalized Wall Wake Law)
Under (A1)–(A4),
$$B_{\text{wake}} - B_{\text{out}} = \sum_{j=0}^{q-1} \bigl(\#\text{R}(W_j) - \#\text{L}(W_j)\bigr).$$
In particular, if the wall has a **white outside** ($B_{\text{out}} = 0$), then:
$$B_{\text{wake}} = \sum_{j=0}^{q-1} \bigl(\#\text{R}(W_j) - \#\text{L}(W_j)\bigr).$$

**Proof.** Summing Lemma 3 over $j = 0, 1, \dots, q-1$ telescopes in $j$:
$$\sum_{y = Y_{\min}}^{Y_{\text{top}} + R_q} \sum_{x=0}^{P-1} C_q(x, y) - \sum_{y = Y_{\min}}^{Y_{\text{top}} + R_q} \sum_{x=0}^{P-1} C_0(x, y) = \sum_{j=0}^{q-1} \bigl(\#\text{R}(W_j) - \#\text{L}(W_j)\bigr).$$
Split the first sum at $y = Y_{\min} + R_q$:
- For $y \in [Y_{\min}, Y_{\min} + R_q - 1]$, the sum is $B_{\text{wake}}$ by definition.
- For $y \in [Y_{\min} + R_q, Y_{\text{top}} + R_q]$, by (A3) $C_q(x, y) = C_0(x - S_q, y - R_q)$, and by (A1) $C_0$ is $P$-periodic in $x$, so summing over $x \in \{0, \dots, P-1\}$ is invariant under the shift $x \mapsto x - S_q$:
  $$\sum_{y = Y_{\min} + R_q}^{Y_{\text{top}} + R_q} \sum_{x=0}^{P-1} C_q(x, y) = \sum_{y' = Y_{\min}}^{Y_{\text{top}}} \sum_{x=0}^{P-1} C_0(x, y') =: B_{\text{wall}}.$$

Split the second sum at $y = Y_{\text{top}} + 1$:
- For $y \in [Y_{\min}, Y_{\text{top}}]$, the sum is $B_{\text{wall}}$.
- For $y \in [Y_{\text{top}} + 1, Y_{\text{top}} + R_q]$, the sum is $B_{\text{out}}$.

Subtracting the two expressions cancels $B_{\text{wall}}$ identically, yielding $B_{\text{wake}} - B_{\text{out}} = \sum_{j=0}^{q-1} (\#\text{R}(W_j) - \#\text{L}(W_j))$. Setting $B_{\text{out}} = 0$ gives the white-outside Wake Law. $\blacksquare$

### Corollaries
1. **Modulo 4 quantization:** Because $d^{(j)}_{n_j} = d^{(j)}_0 \pmod 4$, we have $\#\text{R}(W_j) - \#\text{L}(W_j) \equiv 0 \pmod 4$ for every lap $j$. Hence $B_{\text{wake}} - B_{\text{out}} \equiv 0 \pmod 4$, and for any white-outside wall,
   $$B_{\text{wake}} \in \{0, 4, 8, \dots\} \cap [0, P R_q].$$
2. **White wake criterion:** On a white outside, every square in the deep wake is white ($B_{\text{wake}} = 0$) **if and only if** $\sum_{j=0}^{q-1} (\#\text{R}(W_j) - \#\text{L}(W_j)) = 0$ (since $B_{\text{wake}}$ is a sum of $\{0,1\}$ entries).
3. **Impossibility of negative net turn excess on a white outside:** If $\sum_{j=0}^{q-1} (\#\text{R}(W_j) - \#\text{L}(W_j)) < 0$, then any realization with $R_q > 0$ must satisfy $B_{\text{out}} = B_{\text{wake}} - \sum_{j=0}^{q-1}(\#\text{R}(W_j) - \#\text{L}(W_j)) \ge -\sum_{j=0}^{q-1}(\#\text{R}(W_j) - \#\text{L}(W_j)) > 0$; it can **never** advance into a white outside.
4. **Application to $B$, $X_k$, and $X_k/B$ mixtures:**
   - For $B = \text{LRRL}$ ($q=1, P=2, R_1=1$): $\#\text{R} = 2, \#\text{L} = 2 \implies B_{\text{wake}} = 0$ (white wake).
   - For $X_k = \text{RRRRL}(\text{RRLL})^k\text{RRRR}(\text{LLRR})^k\text{LLLL}(\text{RRLL})^k\text{RLL}\text{RRRRLLRLRRRRLLLLRLLRLRRL}$ ($k \ge 0$, $q=1, P=2k+6, R_1=1$):
     $$\#\text{R}(X_k) = (4 + 4 + 0 + 1 + 13) + 6k = 22 + 6k, \qquad \#\text{L}(X_k) = (1 + 0 + 4 + 2 + 11) + 6k = 18 + 6k,$$
     so $\#\text{R}(X_k) - \#\text{L}(X_k) = +4$ for every $k \ge 0$. Hence every $X_k$ leaves **exactly $4$ black squares per row per period $2k+6$** in its deep wake.
   - For any periodic 1-lap ($R_1 = 1$) concatenation of $a \ge 1$ blocks $X_{k_1}, \dots, X_{k_a}$ and $b \ge 0$ blocks $B$: $P = \sum_{i=1}^a (2k_i + 6) + 2b \ge 6a$ and $\#\text{R} - \#\text{L} = 4a$, so $B_{\text{wake}} = 4a$ with density $4a / P \in (0, 2/3]$. Since $0 < 4a < P$, the deep wake is **neither all-white nor all-black**.

---

## 4. Stress-Testing the Hypotheses ("Trying to Break It")

Every assumption (A1)–(A4) is necessary; dropping or misapplying any one produces explicit failure modes:

1. **Per-lap vs. per-cycle (multi-lap cancellation):** The Wake Law does **not** hold lap-by-lap when $q > 1$. In the 3-lap East wall `36/36/56` ($q=3, P=4, R_3=1$, rises $0, 0, +1$), the per-lap turn excesses are $+4, -4, 0$: lap 0 adds $4$ black squares inside the active wall and lap 1 removes $4$ black squares (**negative** `#R - #L` on a white-outside wall!), while the full 3-lap sum is $+4 - 4 + 0 = 0 = B_{\text{wake}}$.
2. **Word displacement $L_j$ vs. common spatial period $P$:** If lap $j$ has minimal word displacement $L_j < P$, its word must be repeated $P / L_j$ times in $W_j$. Using unscaled minimal words breaks the formula whenever $L_j$ varies across laps or $L_j < P_{\text{board}}$ (e.g. `Mix_4/20/20` on $P=4$ where each lap has $L_j = 2$).
3. **Non-white outside ($B_{\text{out}} > 0$):** Dropping white outside breaks $B_{\text{wake}} = \sum(\#\text{R}-\#\text{L})$, replacing it with $B_{\text{wake}} - B_{\text{out}} = \sum(\#\text{R}-\#\text{L})$. Verified directly below: $X_1^{\text{rev}}$ has $\#\text{R}-\#\text{L} = -4$ and advances into $X_1$'s wake ($B_{\text{out}} = 4$), leaving a white wake ($B_{\text{wake}} = 0$).
4. **Zero or negative rise ($R_q \le 0$):** If $R_q = 0$, the wall is stationary, no new wake rows are produced ($B_{\text{wake}} = B_{\text{out}} = 0$), so $\sum(\#\text{R}-\#\text{L}) = 0$ regardless of any static pattern sitting below $Y_{\min}$. If $R_q < 0$, the wall recedes downward; the roles of top and bottom swap, giving $B_{\text{top,after}} - B_{\text{bot,before}} = \sum(\#\text{R}-\#\text{L})$.
5. **All-black wake ($B_{\text{wake}} = P R_q$):** The Wake Law allows $B_{\text{wake}} = P R_q$ (whenever $4 \mid P R_q$). If such a wall existed, applying $J \circ K$ (time reversal + mirror + colour inversion) would turn its all-black wake into a white outside (with opposite chirality). None of the currently known walls has $B_{\text{wake}} = P R_q$, and for all $X_k/B$ mixtures with $a \ge 1$ we proved $0 < B_{\text{wake}} \le \frac{2}{3} P < P$, ruling out $J \circ K$ as well.
6. **Opposite-direction laps ($\varepsilon_j$ alternating):** The proof does **not** require all laps to travel the same way; it holds verbatim for to-and-fro bands (verified below for `E4` east + `L20b` west).
7. **Aperiodic walls (e.g. general $X_k/B$ data walls):** Dropping periodicity (A1) removes a single finite period $P$, but applying Lemma 2 to any finite $x$-interval $[0, M)$ still gives $B_{\text{wake}}([0, M)) = \sum_{\text{steps in }[0,M)} \operatorname{sgn}(t) + O(1)$ (the $O(1)$ boundary term comes only from finite-width overhangs at $x=0$ and $x=M$). Thus any aperiodic wall with positive asymptotic density of $X_k$ blocks still has strictly positive wake density.

---

## 5. Independent Numerical Verification (`test_wake_law.py`)

Every wall below was simulated from a **finite-depth initial strip** (all white above the top row *and* all white below the initial bottom row, so the deep wake is generated dynamically from white) using a **plain standard Langton's ant** on a Python `set`. All assertions passed (`python test_wake_law.py`):

| Wall | Side | $q$ | $P$ | $R_q$ | Per-lap $\#\text{R}-\#\text{L}$ (scaled to $P$) | Sum | Measured $B_{\text{wake}}$ | Deep wake block ($P \times R_q$) | $W^{\text{rev}} = W$? |
|---|---|---:|---:|---:|---|---:|---:|---|---|
| `V` | west | 1 | 4 | 2 | `[0]` | 0 | 0 | `..../....` | yes |
| `E4` (`B`) | east | 1 | 2 | 1 | `[0]` | 0 | 0 | `..` | yes |
| `W16` | west | 1 | 4 | 1 | `[0]` | 0 | 0 | `....` | yes |
| `L20a` | west | 1 | 2 | 3 | `[0]` | 0 | 0 | `../../..` | yes |
| `L20b` | west | 1 | 2 | 1 | `[0]` | 0 | 0 | `..` | yes |
| `W24` | west | 1 | 4 | 1 | `[0]` | 0 | 0 | `....` | yes |
| `W48` | west | 1 | 4 | 4 | `[+8]` | +8 | 8 | `X..X/.XX./..XX/..XX` | no |
| `W48b` | west | 1 | 8 | 1 | `[0]` | 0 | 0 | `........` | yes |
| `E48` | east | 1 | 4 | 1 | `[0]` | 0 | 0 | `....` | yes |
| `X_0` (`E40`) | east | 1 | 6 | 1 | `[+4]` | +4 | 4 | `XX..XX` | no |
| `X_1` (`E52`) | east | 1 | 8 | 1 | `[+4]` | +4 | 4 | `..XXX..X` | no |
| `X_2` (`E64`) | east | 1 | 10 | 1 | `[+4]` | +4 | 4 | `...X..XXX.` | no |
| `X_3` (`E76`) | east | 1 | 12 | 1 | `[+4]` | +4 | 4 | `X......X..XX` | no |
| `X_4` (`E88`) | east | 1 | 14 | 1 | `[+4]` | +4 | 4 | `XXX........X..` | no |
| `X_0+B` (`E44`) | east | 1 | 8 | 1 | `[+4]` | +4 | 4 | `..X..XXX` | no |
| `X_0+BB` (`E48b`) | east | 1 | 10 | 1 | `[+4]` | +4 | 4 | `.XXX..X...` | no |
| `X_1+B` (`E56`) | east | 1 | 10 | 1 | `[+4]` | +4 | 4 | `X..X..X..X` | no |
| `X_1+BB` (`E60`) | east | 1 | 12 | 1 | `[+4]` | +4 | 4 | `...XX..X..X.` | no |
| `X_2+B` (`E68`) | east | 1 | 12 | 1 | `[+4]` | +4 | 4 | `.XX....X..X.` | no |
| `X_1+X_0` | east | 1 | 14 | 1 | `[+8]` | +8 | 8 | `XXXX..XXX..X..` | no |
| `X_1+X_2+B` | east | 1 | 20 | 1 | `[+8]` | +8 | 8 | `X..X..XXX....X..X..X` | no |
| `W32/W32` | west | 2 | 4 | 1 | `[0, 0]` | 0 | 0 | `....` | yes |
| `36/36/56` | east | 3 | 4 | 1 | `[+4, -4, 0]` | 0 | 0 | `....` | yes |
| `West_28/44` (`ABB/BAA`) | west | 2 | 6 | 2 | `[0, 0]` | 0 | 0 | `....../......` | yes |
| `West_32/64` (`ABBB/BAAA`) | west | 2 | 8 | 2 | `[0, 0]` | 0 | 0 | `......../........` | yes |
| `West_chiral7` (`0001101`) | west | 2 | 14 | 2 | `[0, 0]` | 0 | 0 | `............../..............` | no (reverses to `1011000`) |
| `Mix_4/20/20` | west | 3 | 4 | 1 | `[0, 0, 0]` (each $L_j=2$) | 0 | 0 | `....` | yes |
| Band `L20b` (W) + `E4` (E) | W+E | 2 | 2 | 1 | `[0, 0]` | 0 | 0 | `..` | — |
| `X_1^rev` into `X_1` wake | east (180°) | 1 | 8 | 1 | `[-4]` | -4 | 0 ($B_{\text{out}}=4$) | `........` (white wake) | — |

---

## 6. What Follows — and What Does NOT Follow — for Time-Reversed Corners

### What DOES follow (proved)
1. **Geometry of time-reversed corners:** Applying $J$ to a periodic concave corner $A \to B$ (advancing into a white outside) produces a periodic **convex** corner $B^{\text{rev}} \to A^{\text{rev}}$ of standard Langton's ant with the **same chirality** (rotated by $180^\circ$). Its new outside is composed of: the old deep wake of $B$, the old deep wake of $A$, and the old concave corner's trail.
2. **Exact criterion for a white-outside reversed convex corner:**
   - Under pure time reversal $J$, the convex corner $B^{\text{rev}} \to A^{\text{rev}}$ advances into a **white outside** if and only if:
     1. $A$ has white wake ($\sum_j (\#\text{R}(W^A_j) - \#\text{L}(W^A_j)) = 0$),
     2. $B$ has white wake ($\sum_j (\#\text{R}(W^B_j) - \#\text{L}(W^B_j)) = 0$), **and**
     3. the concave corner's trail is completely white.
   - Under $J \circ K$ (time reversal + mirror + colour inversion), the resulting convex corner advances into a white outside if and only if both $A$ and $B$ have **all-black** wakes ($B_{\text{wake}} = P R_q$) and an all-black trail.
3. **Obstruction for $X_k$ and $X_k/B$ mixtures (and `W48`):**
   - Because every $X_k$ ($k \ge 0$) and every periodic mixture of $X_k$ and $B$ with at least one $X_k$ has $0 < B_{\text{wake}} = 4a \le \frac{2}{3} P < P$, its time reversal $W^{\text{rev}}$ has $\sum(\#\text{R}-\#\text{L}) = -4a < 0$ and **can never grow into a white outside**. Nor can $J \circ K$ produce a white outside (since $B_{\text{wake}} < P$).
   - Consequently, **no concave corner involving any $X_k$ (or any $X_k/B$ wall with $a \ge 1$, or `W48`) can be time-reversed (with or without $K$) into a convex corner on a white outside.**
   - *(Furthermore, $X_k^{\text{rev}}$ is not even the same wall as $X_k$, since its turn excess is $-4$ instead of $+4$.)*

### What does NOT follow (do NOT overclaim!)
1. **This does NOT prove that no convex corner exists for $X_k$, $X_k/B$, or `W48` on a white outside.** A direct (forward) convex corner such as $X_1 \to X_1$, $B \to X_1$, or $X_1 \to B$ uses walls with $\#\text{R} - \#\text{L} \ge 0$, which are fully compatible with a white outside (they deposit their black wake on the *inside* of the spiral, which is allowed for a finite starting board). The Wake Law only rules out constructing a white-outside convex corner by *time-reversing a white-outside concave corner* of non-white-wake walls.
2. **It does NOT rule out convex corners with non-white outsides** (e.g. infinite pre-painted wakes or diagonal tails, as in the reversed `E52 -> E4` corners verified in `analyze_corners.py` and the `right` wall tails in `tails.py`).
3. **It does NOT rule out time-reversed convex corners between white-wake walls** (`E4`, `E48`, `36/36/56` on the East side; `V`, `W16`, `L20a`, `L20b`, `W24`, `W48b`, `W32/W32`, and the West `A/B` data-wall family on the West side). Indeed, every known convex corner of `V` on a white outside reverses via $J$ to a white-trail concave corner of `V`!
4. **It does NOT rule out aperiodic walls or walls carrying moving joints/emitters** whose period or wake behaviour is not captured by (A1)–(A4).

---

## 7. Mod-4 Trail Conservation Law for White-Wake Corners

For corners between two **white-wake** walls $A$ and $B$ (same chirality, repeating after $m$ laps without emitting joints), the Wake Law is satisfied ($\sum (\#\text{R}-\#\text{L}) = 0$ on both walls), so time reversal maps a white-trail concave corner $A \to B$ to a white-outside convex corner $B^{\text{rev}} \to A^{\text{rev}}$. However, counting total black squares modulo $4$ imposes a sharp necessary condition on the number $T_m \ge 0$ of black squares deposited into the corner trail per $m$-lap period.

### Theorem 2 (Exact Mod-4 Trail Obstruction for `B -> B` = `E4 -> E4`)
Let a concave corner from $B = \text{E4}$ (`RRLL`) to $B = \text{E4}$ repeat after $m \ge 1$ laps on a white outside, with clean walls $A$ and $B$ far from the corner (no phase-shifting joints). Let $T_m \ge 0$ be the number of black squares left in one $\sigma_m$-period of the settled corner trail, where $\sigma_m = (-m, +m)$. Then:
$$T_m \equiv m \pmod 4.$$
In particular, **a white trail ($T_m = 0$) is impossible whenever $4 \nmid m$** (including $m = 1, 2, 3$); the smallest period where $T_m = 0$ is arithmetically allowed is $m = 4$.

**Proof.** Orient coordinates so incoming Wall $A$ runs East ($+x$, outside $+y$, initial black line at $y = -1$) and outgoing Wall $B$ runs North ($+y$, outside $-x$, initial black line at $x = +1$). Fix a large even integer $K$ well outside the corner's active region and run $m$ consecutive steady-state laps ($j = 0, 1, \dots, m-1$) on the finite truncated trajectories defined as follows:
- On lap $j$, start the ant on clean Wall $A$ at pose $(x_A^{(j)}, j, \text{N})$ with $x_A^{(j)} = -K - j$ (facing North, white square immediately above Wall $A$'s black line $y = j - 1$; parity $x_A^{(j)} - j = -K - 2j \equiv 0 \pmod 2$ is constant across all $j$, so `RRLL` runs cleanly with zero patch).
- Stop lap $j$ on clean Wall $B$ just upon reaching pose $(-j, y_B^{(j)}, \text{W})$ with $y_B^{(j)} = K - j$ (facing West, white square immediately West of Wall $B$'s black line $x = 1 - j$).

On each lap $j$, let $w_j$ be the finite turn word executed from $(x_A^{(j)}, j, \text{N})$ to $(-j, y_B^{(j)}, \text{W})$. By the single-square telescoping identity (Lemma 2), the net change in total black squares on $\mathbb{Z}^2$ over the $m$ truncated laps equals $\sum_{j=0}^{m-1}(\#\text{R}(w_j) - \#\text{L}(w_j))$. Since every lap starts facing North ($0$) and ends facing West ($3$), each lap satisfies $\#\text{R}(w_j) - \#\text{L}(w_j) \equiv 3 - 0 \equiv -1 \pmod 4$, hence
$$\Delta B_{\text{total}} = \sum_{j=0}^{m-1} \bigl(\#\text{R}(w_j) - \#\text{L}(w_j)\bigr) \equiv -m \pmod 4.$$

Now compute $\Delta B_{\text{total}}$ directly by partitioning $\mathbb{Z}^2$ into three disjoint regions using the clean cuts $x = -K + 20$ and $y = K - 20$ (well inside the clean walls and outside the active corner):
1. **Upstream cut region ($x < -K + 20$):** Because `RRLL` starting at $(-K - j, j, \text{N})$ turns $(-K-j, j)$ and $(-K-j+1, j)$ black and turns $(-K-j+1, j-1)$ and $(-K-j+2, j-1)$ white, lap $j+1$ eats $(-K-j, j)$ cleanly. After all $m$ laps, within $[-K-m, -K+20)$: row $-1$ remains black on $[-K-m, -K]$ ($m+1$ squares), rows $0, \dots, m-2$ are entirely white ($0$ squares), and row $m-1$ is black on $[-K-m+1, -K+20)$ ($m+19$ squares). Compared to the initial black row $y=-1$ ($m+20$ squares), the net change is $(m+1) + (m+19) - (m+20) = +m$.
2. **Downstream cut region ($y > K - 20$):** Symmetrically, `RRLL` stopping at $(-j, K-j, \text{W})$ leaves column $1-j$ black for $y > K-j$ and column $-j$ black up to $y = K-j-1$, which lap $j+1$ eats cleanly. After all $m$ laps, within $(K-20, K+m]$: column $1$ remains black on $[K+1, K+m]$ ($m$ squares), columns $0, \dots, -(m-2)$ are entirely white ($0$ squares), and column $-(m-1)$ is black on $(K-20, K-m]$ ($20-m$ squares). Compared to the initial black column $x=1$ ($m+20$ squares), the net change is $m + (20-m) - (m+20) = -m$.
3. **Interior corner region ($x \ge -K + 20$ and $y \le K - 20$):** Because the corner repeats rigidly shifted by $\sigma_m = (-m, +m)$, the active corner tip cancels identically; Wall $A$ shortens by $m$ columns ($-m$ black squares), Wall $B$ shortens by $m$ columns ($-m$ black squares), and one $\sigma_m$-period of the deep corner trail is newly deposited ($+T_m$ black squares). Thus the interior change is $T_m - 2m$.

Summing the three regions cancels $+m$ and $-m$ identically:
$$\Delta B_{\text{total}} = (+m) + (-m) + (T_m - 2m) = T_m - 2m.$$
Equating with $\Delta B_{\text{total}} \equiv -m \pmod 4$ gives $T_m \equiv m \pmod 4$. $\blacksquare$

*(Remark: For a **convex** corner $B \to B$, both walls lengthen by $+m$ columns ($+2m$) and the turn is Right ($+m \pmod 4$), giving $T_m^{\text{convex}} + 2m \equiv +m \pmod 4 \implies T_m^{\text{convex}} \equiv 3m \pmod 4$; for $m = 1$ this recovers the known bound $T_1^{\text{convex}} \ge 3$, while a white-outside, white-trail convex corner $B \to B$ also requires $4 \mid m$.)*

### General White-Wake Pairs (`trail_mod4.py`, verified against `corners/corners.txt`)
By the same cut-flux accounting (including the local heading offset $\sum_{j=0}^{m-1}(d_B^{\text{loc}}(j) - d_A^{\text{loc}}(j)) \bmod 4$ when $A \neq B$), `trail_mod4.py` computes exact phase compatibility, parity, and $T_m \bmod 4$ for every pair of known white-wake walls, verified for phase-invariance across all column shifts and confirmed against all 12 valid known concave corners in `research/spiral-walls/corners/corners.txt` (`check_known_trails.py`). Key East white-wake concave pairs allowing $T_m \equiv 0 \pmod 4$:
- **`E48 -> E4`**: $T_1 \equiv 0 \pmod 4$ (**already at $m = 1$!**)
- **`E4 -> E48`**: $T_2 \equiv 0 \pmod 4$ (min $m = 2$)
- **`36/36/56 -> E4`**: $T_3 \equiv 0 \pmod 4$ (min $m = 3$)
- **`E4 -> E4`**, **`E48 -> E48`**: $T_4 \equiv 0 \pmod 4$ (min $m = 4$)
- **`E4 -> 36/36/56`**: $T_6 \equiv 0 \pmod 4$ (min $m = 6$)
- **`E48 -> 36/36/56`**, **`36/36/56 -> E48`**, **`36/36/56 -> 36/36/56`**: $T_{12} \equiv 0 \pmod 4$ (min $m = 12$)

Key West white-wake concave pairs allowing $T_m \equiv 0 \pmod 4$ at small $m$:
- **`L20b -> W16`**: $T_1 \equiv 0 \pmod 4$ (**already at $m = 1$!**)
- **`W16 -> L20b`**, **`W16 -> W24`**, **`W24 -> W16`**, **`W16 -> L20a`**, **`L20a -> W16`**, **`W48b -> W16`**: $T_2 \equiv 0 \pmod 4$ (min $m = 2$)
- **`W32/W32 -> W32/W32`**: $T_4 \equiv 0 \pmod 4$ (min $m = 4$)

Written with AI agents (Gemini, Claude).

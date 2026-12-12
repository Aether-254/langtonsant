# CaseI82 (q = 5) — numeric certificate

**Target module.** `scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean`
(the **22:07 rewrite**, 3,548 lines / 216,814 B — the version the Lead gated
`EXIT=0` at `-M1536`; *not* the quarantined 20:43/20:56 file of the same name).
It is the **15th** Case I family: the header's own label correction says so.

**Object.**

    (a, b) = (7t - 1, 6t - 1),   t >= 4,   q = b div t = 5,   r = b mod t = t - 1

**Claim (sharp linear excess).** `E(t) = 2*((t-1)/2) - 1` and

    a + 2b + E(t) = 19t - 4 + 2*((t-1)/2) <= H

**Certifier.** `scratch-codex/persist-d/caseI82_q5_certificate.py` — Python 3,
stdlib only, no network, deterministic, **4.6 s** wall clock.
Nothing in the script reads or re-uses the Lean file's arithmetic: `a`, `b`,
`E(t)` are recomputed from the family rule, and the excess is measured by a
graph oracle that knows only the level-walk model, `a`, `b`.

**Reproduce.**

    cd /root/langtonsant/scratch-codex/persist-d
    python3 caseI82_q5_certificate.py      # exit 0 = all checks pass

**Trust boundary / scope.** This is a *numeric certificate over finite ranges*,
not a proof. It certifies: the excess law for `t = 4..40`; the `pred82` /
`phi82` closure and recurrence for `t = 4..40`; the two non-vacuity roots; and
disjointness on the stated finite parameter ranges. It makes no claim about
`t > 40` and does not re-verify the Lean proof term.

---

## 1. Model and the measured quantity

The level-walk model of `Structural29`–`Structural34Q1` (identical to
`CaseI43`/`CaseI46`/…/`CaseI79` and to the earlier probes
`case1_excess_probe.py`, `caseI79_family_probe.py`):

* drift `v = (b, -a)`, level form `lvl a b (x,y) = a x + b y`, so `lvl v = 0`;
* state `(L, d)`, `L` = level above the window floor, `d ∈ {E,N,W,S}`;
  level steps `lam(E)=+a`, `lam(N)=+b`, `lam(W)=-a`, `lam(S)=-b`;
  unit displacements `u(E)=(1,0)`, `u(N)=(0,1)`, `u(W)=(-1,0)`, `u(S)=(0,-1)`;
* colour `c` is a free input (white/False → right, black/True → left, exactly
  `LangtonsAnt.turn`); successor
  `succPQ p q (L,d) c = (L + lam(turn c d), turn c d)` (the Lean `succPQ` with
  `(p,q) = (a82, b82) = (7t-1, 6t-1)`);
* window at depth `H`: `0 <= L <= H`; the depth-`H` graph is the forward
  closure of the root `(H, East)` (`Structural30.top_phase_east_exists`);
* an **exact point potential** is `Phi : state -> Z×Z` with
  `Phi(root) = (0,0)` and `Phi(s') = Phi(s) + u(heading(s'))` on every legal
  edge. BFS decides it: either it assigns a consistent value to every
  reachable state, or it exhibits a cycle with non-zero displacement.

**Measured excess** (the quantity the Lean potential method bounds):

    E_obs(a,b) = B(a,b) - (a + 2b),
    B(a,b)    = 1 + max{ H : the depth-H graph has an exact point potential }.

`B` is computed by scanning `H` upward from `a + 2b - 1` (a potential exists
there for every Case I pair by `CaseI43`) and stopping at the first depth whose
graph has no consistent potential. Existence is downward closed in `H`
(Round-43 monotonicity); that was spot-checked here for `t = 4..12` by
continuing five depths past the boundary — no potential ever returns.

Because the Lean theorem is a lower bound `H >= (potential boundary)`, the
relevant numeric content is exactly `B - (a+2b) == E(t)`, *plus* `B` equal to
the theorem's closed numeral. Both hold:

    B = 19t - 4 + 2*((t-1)/2)   (the theorem's bound numeral)  for all t = 4..40
    cap82 t = B - 1             (the Lean root depth)          for all t = 4..40

so the Lean numeral is the *sharp* boundary of the potential method: the
potential exists at `H = cap82 t` and fails at `H = B`. (`B` is a lower bound
on the true minimal window height; no claim `B = H_true` is made here or in the
track.)

---

## 2. The key table, `t = 4..40`

`E(t) = 2*((t-1)//2) - 1`, `cap82 t = 19t - 3 + m82 t`,
`m82 t = 2*((t-1)//2) - 2`, `Lean` = `19t - 4 + 2*((t-1)//2)`,
`B` and `E_obs` from the BFS oracle.

|  t |   a |   b | q |  r | E(t) | cap82 | Lean | H_pot_max |   B | E_obs | match |
|---:|---:|---:|--:|---:|-----:|------:|-----:|----------:|----:|------:|:------|
|  4 |  27 |  23 | 5 |  3 |    1 |    73 |   74 |        73 |  74 |     1 | YES |
|  5 |  34 |  29 | 5 |  4 |    3 |    94 |   95 |        94 |  95 |     3 | YES |
|  6 |  41 |  35 | 5 |  5 |    3 |   113 |  114 |       113 | 114 |     3 | YES |
|  7 |  48 |  41 | 5 |  6 |    5 |   134 |  135 |       134 | 135 |     5 | YES |
|  8 |  55 |  47 | 5 |  7 |    5 |   153 |  154 |       153 | 154 |     5 | YES |
|  9 |  62 |  53 | 5 |  8 |    7 |   174 |  175 |       174 | 175 |     7 | YES |
| 10 |  69 |  59 | 5 |  9 |    7 |   193 |  194 |       193 | 194 |     7 | YES |
| 11 |  76 |  65 | 5 | 10 |    9 |   214 |  215 |       214 | 215 |     9 | YES |
| 12 |  83 |  71 | 5 | 11 |    9 |   233 |  234 |       233 | 234 |     9 | YES |
| 13 |  90 |  77 | 5 | 12 |   11 |   254 |  255 |       254 | 255 |    11 | YES |
| 14 |  97 |  83 | 5 | 13 |   11 |   273 |  274 |       273 | 274 |    11 | YES |
| 15 | 104 |  89 | 5 | 14 |   13 |   294 |  295 |       294 | 295 |    13 | YES |
| 16 | 111 |  95 | 5 | 15 |   13 |   313 |  314 |       313 | 314 |    13 | YES |
| 17 | 118 | 101 | 5 | 16 |   15 |   334 |  335 |       334 | 335 |    15 | YES |
| 18 | 125 | 107 | 5 | 17 |   15 |   353 |  354 |       353 | 354 |    15 | YES |
| 19 | 132 | 113 | 5 | 18 |   17 |   374 |  375 |       374 | 375 |    17 | YES |
| 20 | 139 | 119 | 5 | 19 |   17 |   393 |  394 |       393 | 394 |    17 | YES |
| 21 | 146 | 125 | 5 | 20 |   19 |   414 |  415 |       414 | 415 |    19 | YES |
| 22 | 153 | 131 | 5 | 21 |   19 |   433 |  434 |       433 | 434 |    19 | YES |
| 23 | 160 | 137 | 5 | 22 |   21 |   454 |  455 |       454 | 455 |    21 | YES |
| 24 | 167 | 143 | 5 | 23 |   21 |   473 |  474 |       473 | 474 |    21 | YES |
| 25 | 174 | 149 | 5 | 24 |   23 |   494 |  495 |       494 | 495 |    23 | YES |
| 26 | 181 | 155 | 5 | 25 |   23 |   513 |  514 |       513 | 514 |    23 | YES |
| 27 | 188 | 161 | 5 | 26 |   25 |   534 |  535 |       534 | 535 |    25 | YES |
| 28 | 195 | 167 | 5 | 27 |   25 |   553 |  554 |       553 | 554 |    25 | YES |
| 29 | 202 | 173 | 5 | 28 |   27 |   574 |  575 |       574 | 575 |    27 | YES |
| 30 | 209 | 179 | 5 | 29 |   27 |   593 |  594 |       593 | 594 |    27 | YES |
| 31 | 216 | 185 | 5 | 30 |   29 |   614 |  615 |       614 | 615 |    29 | YES |
| 32 | 223 | 191 | 5 | 31 |   29 |   633 |  634 |       633 | 634 |    29 | YES |
| 33 | 230 | 197 | 5 | 32 |   31 |   654 |  655 |       654 | 655 |    31 | YES |
| 34 | 237 | 203 | 5 | 33 |   31 |   673 |  674 |       673 | 674 |    31 | YES |
| 35 | 244 | 209 | 5 | 34 |   33 |   694 |  695 |       694 | 695 |    33 | YES |
| 36 | 251 | 215 | 5 | 35 |   33 |   713 |  714 |       713 | 714 |    33 | YES |
| 37 | 258 | 221 | 5 | 36 |   35 |   734 |  735 |       734 | 735 |    35 | YES |
| 38 | 265 | 227 | 5 | 37 |   35 |   753 |  754 |       753 | 754 |    35 | YES |
| 39 | 272 | 233 | 5 | 38 |   37 |   774 |  775 |       774 | 775 |    37 | YES |
| 40 | 279 | 239 | 5 | 39 |   37 |   793 |  794 |       793 | 794 |    37 | YES |

**Match 37 / 37. Smallest mismatch: none.**
Sanity identities recomputed and checked for all `t = 4..40`:
`m82` even, `m82 >= 0`, `m82 <= t-3`, `a+2b = 19t-3`,
`cap82 = a+2b+E(t)-1`, `q = 5`, `r = t-1` — all OK.
`gcd(7t-1, 6t-1) = gcd(t-1, t) = 1`, and `b < a < 2b` (`6t-1 < 7t-1 < 12t-2`),
so every member is a genuine coprime Case I pair.

Oracle volume for the whole table: 965 potential checks, 363,286 state visits,
534,787 edge relaxations.

---

## 3. The board state class `pred82` / `phi82`, re-checked

The `def`s `a82`, `b82`, `m82`, `cap82`, `k82`, `o82`, `X82`, `c82`, `phi82`,
`pred82` were transcribed line by line (only these definitions; none of the
3,000 case lemmas). `pred82` is 56 atomic offset classes, **13 east + 15 north
+ 13 west + 15 south**, each of the shape
`k82 t L = k ∧ lo <= o <= hi ∧ (o + j*t) % 2 = eps` with `o = L - k*(6t-1)`
(for `k = 0`, `o = L`, as in the source):

| heading | k = 0 | k = 1 | k = 2 | k = 3 |
|---|---|---|---|---|
| east | — | `[t, m+1+t]`; `[jt-1, m+1+jt]`, j=2..5 (parity 0) | `[0,m+1]` o odd; `[t,m+1+t]`; `[jt-1,m+1+jt]`, j=2..5 (parity 1) | `[0,m+2]` o even; `[t,t+m]` (o+t) even |
| north | — | `[0,m+1]` o odd; `o=t-1`; `[t,m+1+t]`; `[jt-1,m+1+jt]`, j=2..5 (parity 1) | `[0,m+1]` o even; `[t,m+1+t]`; `[jt-1,m+1+jt]`, j=2..5 (parity 0) | `[0,m+1]` o odd; `[t,t+m]` (o+t) odd |
| west | `[0,m+1]` L odd; `[t-1,m+1+t]`; `[jt-1,m+1+jt]`, j=2..5 (parity 1) | `[0,m+1]` o even; `[t,m+1+t]`; `[jt-1,m+1+jt]`, j=2..5 (parity 0) | `[0,m-1]` o odd | — |
| south | `[0,m+1]` L even; `[t-1,m+1+t]`; `[jt-1,m+1+jt]`, j=2..5 (parity 0) | `[0,m+1]` o odd; `[t,m+1+t]`; `[jt-1,m+1+jt]`, j=2..5 (parity 1) | `[0,m+1]` o even; `o=m+2` (no parity); `[t,m+1+t]` (o+t) even | — |

Three details matter and are easy to get wrong (each one produced a visible
closed-class violation under a wrong reading, which is how the transcription
was validated): the band-0 run `j = 1` starts at **`L = t-1`** (not `t`) for
west and south; the south band-2 run `[t, m+1+t]` carries parity **(o+t)**,
not `(o+2t)`; the south band-2 class `o = m+2` has **no** parity tag.

For each `t = 4..40`, at depth `cap82 t`, over the whole window `[0, cap82 t]`:

1. **root**: `pred82 t (cap82 t) East` is true, and `phi82 t (cap82 t)` is the
   origin — this is `pred82`-membership of the root that `no_drift_of_depth_cap82`
   establishes by `Or.inr … (⟨hk, …⟩)` at `k82 = 3`.
2. **closure** (`caseI82_class_covers` / the 56 `fam14_case_*` lemmas):
   for every `L ∈ [0, cap]`, every heading `d` with `pred82 t L d`, and both
   colours, if `succPQ (a82 t) (b82 t) (L,d) c` lands in `[0, cap]` then its
   level belongs to `pred82` for its new heading. **0 violations in 4..40.**
3. **recurrence** (`phi82_step`): on every such legal edge,
   `phi82 t L' = phi82 t L + u34 d'`. **0 violations in 4..40.**
4. **reachable set**: the actual forward closure of `(cap82 t, East)` contains
   0 states outside `pred82`, and the BFS-forced potential agrees with `phi82`
   on it (0 conflicts). Reachable-graph size at depth `cap82 t` is
   `72 + 54*floor((t-3)/2)` states (72, 126, 126, 180, 180, …, 1044 at t = 39/40):
   this is context, not a Lean-claimed quantity.

**Result: 37 / 37 `t` clean. No P1 finding.**

### Non-vacuity roots (`witness_root_4`, `witness_root_5`)

| t | `cap82 t` | `k82` | `o82` | `pred82 t (cap82 t) East` | `phi82 t (cap82 t)` |
|--:|----------:|------:|------:|:--------------------------|:--------------------|
| 4 | 73 | 3 | 4 | **true** (band 3, run `t <= o <= t+m`: `4 <= 4 <= 4`, `(o+t)` even) | **(0, 0)** |
| 5 | 94 | 3 | 7 | **true** (band 3, run `5 <= 7 <= 7`, `(o+t)` even) | **(0, 0)** |

Both agree with the Lean closed numerals `pred82 4 (cap82 4) .east` and
`phi82 4 (cap82 4) = (0,0)` (and, additionally, the analogous `t = 5` root the
file also proves). Worked values: `t = 4`, `a = 27`, `b = 23`, `m82 = 0`,
`cap82 = 73`, `k = 3`, `o = 73 - 3*23 = 4`,
`X82 = 6*4 - 6*0 - 1 - 23 = 0`, `c82 = -7*4 + 0 - 2 + 27 = -3`,
`phi82 = (0, 3-3) = (0,0)`.

---

## 4. Disjointness

### 4.1 Literal pair intersections (`t, s = 4..25`, 22 pairs per family)

| families compared | exact ordered-pair matches |
|---|---|
| q = 5 `(7t-1, 6t-1)` vs q = 4 `(6s-1, 5s-1)` | **0** |
| q = 5 `(7t-1, 6t-1)` vs q = 3 `(5s-1, 4s-1)` | **0** |

### 4.2 Why it is forced (the ladder rule), not an accident of the range

The Case I ladder is `(a,b) = (c*t-1, (c-1)*t-1)` with `c = n - 8`; this
family is `c = 7` (n = 15), the q = 4 family is `c = 6` (n = 14), the q = 3
family is `c = 5` (n = 13). If two rungs share a pair then

    c t = c' s   and   (c-1) t = (c'-1) s
    => t = s   (subtract)   => c = c'   (substitute, t > 0),

so **distinct rungs are disjoint for every `t > 0`**, not merely on `4..25`.
Checked mechanically: `c, c' ∈ {2,…,7}`, `t, s ∈ 4..25`, all pairs —
**0 collisions**.

### 4.3 Literal check against the thirteen proved families

`Fam1..Fam13` were transcribed from the `CaseI74TwelveFamilyMaster` header
(`Fam1 (2u-1,u)`, `Fam2 (3u-1,2u-1)`, `Fam3 (5u+2,3u+1)`, `Fam4 (3u+1,2u+1)`,
`Fam5 (2u+2,u+2)`, `Fam6 (5u+3,3u+2)`, `Fam7 (4u+1,3u+1)`, `Fam8 (4u-1,3u-1)`,
`Fam9 (5u+1,4u+1)`, `Fam10 (6u+1,5u+1)`, `Fam11 (7u+1,6u+1)`,
`Fam12 (8u+1,7u+1)`, `Fam13 (5u-1,4u-1)`), plus the q = 4 family
`Fam14 (6u-1,5u-1)`. Against the q = 5 pairs for `t = 4..25`, with each family
enumerated over its legal parameter range up to 60 (`Fam3`/`Fam6` from 2, the
rest from 4): **total matches 0** across all fourteen comparisons.

---

## 5. Findings

* **No P1 finding.** The observed excess equals `E(t)` for every `t = 4..40`;
  the smallest (and only) mismatch set is empty.
* The oracle's `B` equals the theorem's own numeral
  `19t - 4 + 2*((t-1)/2)` for every `t`, and the Lean root depth
  `cap82 t = 19t - 3 + m82 t` is exactly `B - 1` — i.e. the Lean bound is the
  **sharp boundary of the potential method** on this family, not merely a
  valid weaker bound.
* The 56-class table is numerically closed: 0 closure violations, 0 potential
  recurrence violations, 0 reachable states outside `pred82`, 0 potential
  conflicts on the reachable graph, for all 37 `t`.
* Both non-vacuity roots reproduce the Lean closed numerals exactly
  (`t = 4` and, additionally, `t = 5`).
* Disjointness: 0 intersections, both by literal enumeration and by the
  arithmetic ladder argument that rules out *all* collisions between distinct
  rungs for every `t > 0`.

## 6. Verdict

**The numeric content of `CaseI82Fam14ClosureCaseSplit.lean` reproduces
exactly**: for the q = 5 family `(a,b) = (7t-1, 6t-1)`, the potential-method
excess measured independently by BFS is `E(t) = 2*((t-1)//2) - 1` for all
`t = 4..40` (37/37), the Lean potential boundary `19t - 4 + 2*((t-1)/2)` is
attained as `B` and lost at every depth below it, the `pred82`/`phi82` state
class is closed and satisfies its unit-displacement recurrence with zero
violations, the two witness roots are true with potential `(0,0)`, and the
family is disjoint from the q = 4 and q = 3 neighbours and from `Fam1..Fam13`.

*Caveat, stated once:* this certifies the arithmetic and the finite graph
object over the printed ranges. It does not re-check the Lean proof term, and
it does not extend the claim to `t > 40`.

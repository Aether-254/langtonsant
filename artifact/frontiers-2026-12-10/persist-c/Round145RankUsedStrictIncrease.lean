/-
  Round145RankUsedStrictIncrease.lean -- Front C, Round 145 (lane P4).

  ## Purpose: write down what Round 34 said was missing -- the *strict-increase*
  density statement for `rUsedUpTo` -- and prove exactly the part that is
  provable, no more.

  Round 144 delivered the universal monotonicity law
  `N ≤ M → rUsedUpTo s N ≤ rUsedUpTo s M` (kernel, every state).  Round 34's
  conclusion was that monotonicity is *not* the gap: the gap is a *strict*
  growth / density statement.  A nondecreasing sequence can plateau forever, so
  `∀ k, ∃ N, k ≤ rUsedUpTo blank N` does **not** follow from monotonicity.  This
  file therefore:

    1. characterises, exactly, when a *single* step `N → N+1` strictly
       increases `rUsedUpTo` (`r145_strict_iff`, an equivalence -- not a bare
       direction), in terms of the actual `rUsedUpTo = qUsed` / `List.countP`
       definition;
    2. gives the explicit strict-growth points of `blank` at the three rank-6/7/8
       first-hit horizons 28 / 30 / 38, and the *full* list of strict-increase
       indices for `blank` over `N ≤ 40` (a `decide` kernel theorem, no
       `native_decide`);
    3. proves the best provable form of the density statement -- the finite
       prefix `∀ k ≤ 8, ∃ N, k ≤ rUsedUpTo blank N` -- and records the general
       statement as a bare `Prop` `r145_blank_unbounded_open`, **never
       asserted** (no `sorry`, no `axiom`);
    4. provides an explicit non-empty witness of a rank strictly beyond Round
       144's (blank reaches rank 9 at `N = 43` and rank 10 at `N = 45`).

  ## The real definition used (verbatim, no renaming)

  `rUsedUpTo` is `LangtonsAnt.Round69.rUsedUpTo`, defined in
  `r69_rank_defs.lean` line 154 as `rUsedUpTo s N = EupTo s N + 1 - VupTo s N`,
  and the rank identity `rUsedUpTo s N = qUsed s N` (`r69_rank_defs.lean`
  line 250) with `qUsed s N = (List.range N).countP (fun t => firstEdgeAt s t &&
  !freshLand s t)`.  A step `t` is a *non-tree* step (a "reachable revisit":
  the first traversal of a new undirected edge that lands on an already-visited
  cell) exactly when `firstEdgeAt s t && !freshLand s t = true`; each such step
  adds exactly `1` to `qUsed`, hence to `rUsedUpTo`.

  ## Measured values (probe `/tmp/probe145.lean`, N = 0..45)

      rUsedUpTo blank N, N = 0 .. 45:

      0 0 0 0 1 1 1 1 2 2 2 2 2 3 3 4 4 4 4 4 4 4 4 5 5 5 5 5 6 6 7 7 7 7 7 7 7 7 8 8 8 8 8 9 9 10

  Strict-increase indices (N with `rUsedUpTo blank N < rUsedUpTo blank (N+1)`)
  inside `N ≤ 40` are exactly `{3, 7, 12, 14, 22, 27, 29, 37}`.  The rank-6/7/8
  first-hit horizons are 28 / 30 / 38, so their *strict-transition* indices are
  27 / 29 / 37 (the value jumps into the new rank at those horizons).

  ## Honest note on the brief's "N = 28, 30, 38"

  The brief's formula `rUsedUpTo blank N < rUsedUpTo blank (N+1)` is **false**
  at the literal `N = 28, 30, 38` (the values there are `6 = 6`, `7 = 7`,
  `8 = 8`).  What *is* true, and is what "the rank first reaches 6/7/8 at
  28/30/38" means, is the strict increase **into** those horizons:
  `rUsedUpTo blank 27 < rUsedUpTo blank 28`, `rUsedUpTo blank 29 < rUsedUpTo
  blank 30`, `rUsedUpTo blank 37 < rUsedUpTo blank 38`.  Those are the three
  theorems proved below (`r145_blank_strict_28/30/38`), together with the
  full strict-index characterisation `r145_blank_strictDec_iff`, which makes
  the off-by-one fully explicit (it shows `N = 28` is *not* a strict index and
  `N = 27` is).

  ## What this does NOT license

  * `r145_blank_unbounded_open := ∀ k, ∃ N, k ≤ rUsedUpTo blank N` is a bare
    `Prop`, deliberately **never asserted**.  It is the general density
    statement and it is **open**: monotonicity (`r144_monotone`) plus any finite
    list of strict-increase points proves only finite prefixes, never
    unboundedness.  Proving it needs the unformalised Langton-ant highway /
    rank-divergence theorem.
  * The strict-index set `{3,7,12,14,22,27,29,37}` is a statement about
    `blank` over `N ≤ 40` only -- **not** `∀ s`, **not** all `N`.
  * Nothing here involves `HighwayConjecture` / `StandardHighwayFrom`.

  ## Trust base

  Imports `Round135RankUsedFiniteBound` only (the Round 140-144 import).  No
  `sorry`, no `axiom`, no `opaque`, no `native_decide`, no `Lean.ofReduceBool`,
  no `implemented_by`, no `unsafe`, no `private theorem`, no `Classical`
  opened.  `decide` leaves are pure kernel reductions with **0 axioms**; the
  symbolic strict-iff and bridge theorems inherit the established Round-62
  baseline `{propext, Quot.sound}` via `rUsedUpTo_eq_qUsed`.  See the
  `#print axioms` audit at the end.
-/
import Round135RankUsedFiniteBound

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace LangtonsAnt.Round145

open LangtonsAnt
open LangtonsAnt.Round69

/-! ## 0. The strict-increase index set for `blank` over `N ≤ 40` -/

/-- **The strict-increase index predicate of `blank` over `N ≤ 40`.**

`r145_blank_strictProp N` holds iff `rUsedUpTo blank N < rUsedUpTo blank (N+1)`
(proved below in `r145_blank_strictDec_iff`).  The three rank-6/7/8 first-hit
horizons 28/30/38 correspond to the strict transitions 27 / 29 / 37; the other
entries 3, 7, 12, 14, 22 are the strict transitions into ranks 1..5. -/
abbrev r145_blank_strictProp (N : Nat) : Prop :=
  N = 3 ∨ N = 7 ∨ N = 12 ∨ N = 14 ∨ N = 22 ∨ N = 27 ∨ N = 29 ∨ N = 37

/-! ## 1. The exact single-step strict-increase characterisation -/

/-- **`r145_strict_iff`: one step `N → N+1` strictly increases `rUsedUpTo` iff
step `N` is a non-tree step** (the first traversal of a new undirected edge
that lands on an already-visited cell -- a "reachable revisit" first realised).

This is an **equivalence** (both directions, not a bare direction), and it is
the `qUsed`/`List.countP` reading of the actual definition: `rUsedUpTo = qUsed`,
`qUsed s (N+1)` appends exactly the singleton `[N]` to `qUsed s N`, and the
singleton contributes `1` iff `firstEdgeAt s N && !freshLand s N = true`.

TIER: KERNEL (inherits `{propext, Quot.sound}` via `rUsedUpTo_eq_qUsed`). -/
theorem r145_strict_iff (s : State) (N : Nat) :
    rUsedUpTo s N < rUsedUpTo s (N + 1) ↔ (firstEdgeAt s N && !freshLand s N) = true := by
  rw [LangtonsAnt.Round69.rUsedUpTo_eq_qUsed s (N + 1),
      LangtonsAnt.Round69.rUsedUpTo_eq_qUsed s N]
  unfold qUsed
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  cases hb : (firstEdgeAt s N && !freshLand s N) <;> simp

/-- **Single-step nondecreasing** (re-derived, needed for the flat-at-others
corollary).  TIER: KERNEL (`{propext, Quot.sound}`). -/
theorem r145_nondecreasing (s : State) (N : Nat) :
    rUsedUpTo s N ≤ rUsedUpTo s (N + 1) := by
  rw [LangtonsAnt.Round69.rUsedUpTo_eq_qUsed s (N + 1),
      LangtonsAnt.Round69.rUsedUpTo_eq_qUsed s N]
  unfold qUsed
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  cases hb : (firstEdgeAt s N && !freshLand s N) <;> simp

/-! ## 2. Explicit strict-growth points of `blank` at horizons 28 / 30 / 38 -/

/-- **Two-point assessment at horizon 28** (rank 6): `rUsedUpTo blank 27 = 5`
and `rUsedUpTo blank 28 = 6`.  TIER: KERNEL (0 axioms, one `decide` leaf). -/
theorem r145_blank_twopt_28 : rUsedUpTo blank 27 = 5 ∧ rUsedUpTo blank 28 = 6 := by
  decide

/-- **Two-point assessment at horizon 30** (rank 7): `rUsedUpTo blank 29 = 6`
and `rUsedUpTo blank 30 = 7`.  TIER: KERNEL (0 axioms). -/
theorem r145_blank_twopt_30 : rUsedUpTo blank 29 = 6 ∧ rUsedUpTo blank 30 = 7 := by
  decide

/-- **Two-point assessment at horizon 38** (rank 8): `rUsedUpTo blank 37 = 7`
and `rUsedUpTo blank 38 = 8`.  TIER: KERNEL (0 axioms). -/
theorem r145_blank_twopt_38 : rUsedUpTo blank 37 = 7 ∧ rUsedUpTo blank 38 = 8 := by
  decide

/-- **Strict increase at horizon 28**: `rUsedUpTo blank 27 < rUsedUpTo blank 28`
(the jump into rank 6).  TIER: KERNEL (0 axioms, one `decide` leaf). -/
theorem r145_blank_strict_28 : rUsedUpTo blank 27 < rUsedUpTo blank 28 := by
  decide

/-- **Strict increase at horizon 30**: `rUsedUpTo blank 29 < rUsedUpTo blank 30`
(the jump into rank 7).  TIER: KERNEL (0 axioms). -/
theorem r145_blank_strict_30 : rUsedUpTo blank 29 < rUsedUpTo blank 30 := by
  decide

/-- **Strict increase at horizon 38**: `rUsedUpTo blank 37 < rUsedUpTo blank 38`
(the jump into rank 8).  TIER: KERNEL (0 axioms). -/
theorem r145_blank_strict_38 : rUsedUpTo blank 37 < rUsedUpTo blank 38 := by
  decide

/-! ## 3. Full strict-index set for `blank` over `N ≤ 40` (`decide`) -/

/-- **The `N = 0..40` strict-index predicate as a finite `Bool`.**

`r145_blank_strictDec` is the `List.range (40+1)`.all` block
`∀ N ≤ 40, (rUsedUpTo blank N < rUsedUpTo blank (N+1) ↔ r145_blank_strictProp N)`.
It says `r145_blank_strictProp` is exactly the set of strict-increase indices
for `blank` over `[0,40]`. -/
def r145_blank_strictDec : Bool :=
  (List.range (40 + 1)).all (fun N =>
    decide (rUsedUpTo blank N < rUsedUpTo blank (N + 1) ↔ r145_blank_strictProp N))

/-- **`r145_blank_strictDec_true`: the full strict-index set, one closed
`decide` leaf.**  TIER: KERNEL (0 axioms). -/
theorem r145_blank_strictDec_true : r145_blank_strictDec = true := by
  decide

/-- **`r145_blank_strictDec_iff`: the `Bool` block is exactly the `∀ N ≤ 40`
symbolic form.**  TIER: KERNEL (`{propext, Quot.sound}`). -/
theorem r145_blank_strictDec_iff :
    r145_blank_strictDec = true ↔
      (∀ N, N ≤ 40 → (rUsedUpTo blank N < rUsedUpTo blank (N + 1) ↔ r145_blank_strictProp N)) := by
  unfold r145_blank_strictDec
  rw [List.all_eq_true]
  constructor
  · intro h N hN
    have hmem : N ∈ List.range (40 + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hN)
    exact of_decide_eq_true (h N hmem)
  · intro h N hN
    have hle : N ≤ 40 := Nat.le_of_lt_succ (List.mem_range.mp hN)
    exact decide_eq_true (h N hle)

/-- **The "other `N ≤ 40` do not strictly increase" list theorem.**

For every `N ≤ 40` with `¬ r145_blank_strictProp N` (i.e. `N` outside the
strict-index set), `rUsedUpTo blank N = rUsedUpTo blank (N+1)` (the step is
flat).  This is the exact complement of the strict-increase points.
TIER: KERNEL (`{propext, Quot.sound}` + `omega`). -/
theorem r145_blank_flat_at_others (N : Nat) (hN : N ≤ 40) (hnot : ¬ r145_blank_strictProp N) :
    rUsedUpTo blank N = rUsedUpTo blank (N + 1) := by
  have hiff := (r145_blank_strictDec_iff.mp r145_blank_strictDec_true) N hN
  have hne : ¬ rUsedUpTo blank N < rUsedUpTo blank (N + 1) := by
    intro hlt
    exact hnot (hiff.mp hlt)
  have hle : rUsedUpTo blank N ≤ rUsedUpTo blank (N + 1) := r145_nondecreasing blank N
  omega

/-! ## 4. The best provable form of the density statement -/

/-- **The finite-prefix reachability predicate as a `Bool`.**

`r145_blank_reachDec` is the `∀ k ≤ 8` block that every rank `k ≤ 8` is
reached by `blank` inside `N ≤ 40`:
`(List.range (8+1)).all (fun k => (List.range (40+1)).any (fun N => decide (k ≤ rUsedUpTo blank N)))`. -/
def r145_blank_reachDec : Bool :=
  (List.range (8 + 1)).all (fun k =>
    (List.range (40 + 1)).any (fun N => decide (k ≤ rUsedUpTo blank N)))

/-- **`r145_blank_reachDec_true`: every rank `k ≤ 8` is reached, one closed
`decide` leaf.**  TIER: KERNEL (0 axioms). -/
theorem r145_blank_reachDec_true : r145_blank_reachDec = true := by
  decide

/-- **`r145_blank_reachDec_iff`: the `Bool` block is exactly the `∀ k ≤ 8`
symbolic form.**  TIER: KERNEL (`{propext, Quot.sound}`). -/
theorem r145_blank_reachDec_iff :
    r145_blank_reachDec = true ↔
      (∀ k, k ≤ 8 → ∃ N, N ≤ 40 ∧ k ≤ rUsedUpTo blank N) := by
  unfold r145_blank_reachDec
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    have hmem : k ∈ List.range (8 + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hany : ∃ x, x ∈ List.range (40 + 1) ∧ (fun N => decide (k ≤ rUsedUpTo blank N)) x = true :=
      List.any_eq_true.mp (h k hmem)
    rcases hany with ⟨N, hNmem, hNdec⟩
    exact ⟨N, Nat.le_of_lt_succ (List.mem_range.mp hNmem), of_decide_eq_true hNdec⟩
  · intro h k hmem
    have hk : k ≤ 8 := Nat.le_of_lt_succ (List.mem_range.mp hmem)
    rcases h k hk with ⟨N, hNle, hN⟩
    rw [List.any_eq_true]
    refine ⟨N, List.mem_range.mpr (Nat.lt_succ_of_le hNle), decide_eq_true hN⟩

/-- **`r145_blank_prefix_reaches`: the finite prefix of the density statement,
proved.**

`∀ k ≤ 8, ∃ N, k ≤ rUsedUpTo blank N`: every rank up to 8 is actually reached
by `blank` (with an explicit witness inside `N ≤ 40`).  This is the strongest
*density* statement provable here; the unbounded `∀ k` form is open and is kept
as the bare `Prop` `r145_blank_unbounded_open` below.  TIER: KERNEL
(`{propext, Quot.sound}`). -/
theorem r145_blank_prefix_reaches (k : Nat) (hk : k ≤ 8) :
    ∃ N, k ≤ rUsedUpTo blank N := by
  rcases (r145_blank_reachDec_iff.mp r145_blank_reachDec_true) k hk with ⟨N, _hNle, hN⟩
  exact ⟨N, hN⟩

/-- **OPEN (NOT PROVED, NOT REFUTED): blank's rank is unbounded above.**

`r145_blank_unbounded_open := ∀ k, ∃ N, k ≤ rUsedUpTo blank N`.

A bare `Prop`, deliberately **never asserted** (and never refuted).  The prefix
theorem `r145_blank_prefix_reaches` proves only `k ≤ 8`; monotonicity plus a
finite list of strict points cannot rule out an eventual plateau, so the
unbounded statement does **not** follow and is left open. -/
def r145_blank_unbounded_open : Prop :=
  ∀ k : Nat, ∃ N : Nat, k ≤ rUsedUpTo blank N

/-! ## 5. Explicit non-empty witnesses (beyond Round 144's rank 8) -/

/-- **`blank` reaches rank 9 first at `N = 43`** (`rUsedUpTo blank 42 = 8`,
`rUsedUpTo blank 43 = 9`).  TIER: KERNEL (0 axioms). -/
theorem r145_blank_rank_nine : rUsedUpTo blank 43 = 9 := by
  decide

/-- **`blank` reaches rank 10 first at `N = 45`** (`rUsedUpTo blank 44 = 9`,
`rUsedUpTo blank 45 = 10`).  TIER: KERNEL (0 axioms). -/
theorem r145_blank_rank_ten : rUsedUpTo blank 45 = 10 := by
  decide

/-- **`r145_ladder_inhabited`: the rank-9 rung is genuinely inhabited** by
`blank` at `N = 43`.  Zero-axiom inhabiting lemma (constructive witness, no
`Classical.choice`).  TIER: KERNEL (0 axioms). -/
theorem r145_ladder_inhabited :
    ∃ (s : State) (N : Nat), rUsedUpTo s N = 9 := by
  refine ⟨blank, 43, ?_⟩
  exact r145_blank_rank_nine

/-- **The rank-10 rung is also genuinely inhabited** by `blank` at `N = 45`.
TIER: KERNEL (0 axioms). -/
theorem r145_rank_ten_inhabited :
    ∃ (s : State) (N : Nat), rUsedUpTo s N = 10 := by
  refine ⟨blank, 45, ?_⟩
  exact r145_blank_rank_ten

/-! ## 6. Master synthesis -/

/-- **Front-C strict-increase density master (Round 145).**

Bundles: (1) the exact single-step strict-increase equivalence
`r145_strict_iff`; (2) single-step nondecreasing; (3) the three two-point
thresholds at horizons 28/30/38; (4) the three strict-increase points at those
horizons; (5) the `decide`/symbolic bridge for the full strict-index set over
`N ≤ 40`; (6) the closed `decide` leaf for that set; (7) the flat-at-others
corollary; (8) the `∀ k ≤ 8` reachability `decide`/symbolic bridge; (9) the
closed `decide` leaf for the prefix; (10) the proved finite prefix of the
density statement; (11) the rank-9 and rank-10 non-empty witnesses.

The open `r145_blank_unbounded_open` bare `Prop` is deliberately **not**
included.  TIER: KERNEL (`decide` leaves 0 axioms; symbolic parts
`{propext, Quot.sound}`). -/
theorem r145_master :
    -- (1) exact strict-increase equivalence
    (∀ (s : State) (N : Nat),
       rUsedUpTo s N < rUsedUpTo s (N + 1) ↔ (firstEdgeAt s N && !freshLand s N) = true) ∧
    -- (2) single-step nondecreasing
    (∀ (s : State) (N : Nat), rUsedUpTo s N ≤ rUsedUpTo s (N + 1)) ∧
    -- (3) three two-point thresholds at 28/30/38
    (rUsedUpTo blank 27 = 5 ∧ rUsedUpTo blank 28 = 6) ∧
    (rUsedUpTo blank 29 = 6 ∧ rUsedUpTo blank 30 = 7) ∧
    (rUsedUpTo blank 37 = 7 ∧ rUsedUpTo blank 38 = 8) ∧
    -- (4) three strict-increase points at 28/30/38
    (rUsedUpTo blank 27 < rUsedUpTo blank 28) ∧
    (rUsedUpTo blank 29 < rUsedUpTo blank 30) ∧
    (rUsedUpTo blank 37 < rUsedUpTo blank 38) ∧
    -- (5) strict-index decide/symbolic bridge
    (r145_blank_strictDec = true ↔
      (∀ N, N ≤ 40 → (rUsedUpTo blank N < rUsedUpTo blank (N + 1) ↔ r145_blank_strictProp N))) ∧
    -- (6) strict-index closed decide leaf
    r145_blank_strictDec = true ∧
    -- (7) flat-at-others corollary
    (∀ N, N ≤ 40 → ¬ r145_blank_strictProp N → rUsedUpTo blank N = rUsedUpTo blank (N + 1)) ∧
    -- (8) reach decide/symbolic bridge
    (r145_blank_reachDec = true ↔
      (∀ k, k ≤ 8 → ∃ N, N ≤ 40 ∧ k ≤ rUsedUpTo blank N)) ∧
    -- (9) reach closed decide leaf
    r145_blank_reachDec = true ∧
    -- (10) proved finite prefix of the density statement
    (∀ k, k ≤ 8 → ∃ N, k ≤ rUsedUpTo blank N) ∧
    -- (11) rank-9 and rank-10 non-empty witnesses
    (∃ (s : State) (N : Nat), rUsedUpTo s N = 9) ∧
    (∃ (s : State) (N : Nat), rUsedUpTo s N = 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s N
    exact r145_strict_iff s N
  · intro s N
    exact r145_nondecreasing s N
  · exact r145_blank_twopt_28
  · exact r145_blank_twopt_30
  · exact r145_blank_twopt_38
  · exact r145_blank_strict_28
  · exact r145_blank_strict_30
  · exact r145_blank_strict_38
  · exact r145_blank_strictDec_iff
  · exact r145_blank_strictDec_true
  · intro N hN hnot
    exact r145_blank_flat_at_others N hN hnot
  · exact r145_blank_reachDec_iff
  · exact r145_blank_reachDec_true
  · intro k hk
    exact r145_blank_prefix_reaches k hk
  · exact r145_ladder_inhabited
  · exact r145_rank_ten_inhabited

end LangtonsAnt.Round145

/-! ## Axiom audit (one line per theorem) -/

#print axioms LangtonsAnt.Round145.r145_strict_iff
#print axioms LangtonsAnt.Round145.r145_nondecreasing
#print axioms LangtonsAnt.Round145.r145_blank_twopt_28
#print axioms LangtonsAnt.Round145.r145_blank_twopt_30
#print axioms LangtonsAnt.Round145.r145_blank_twopt_38
#print axioms LangtonsAnt.Round145.r145_blank_strict_28
#print axioms LangtonsAnt.Round145.r145_blank_strict_30
#print axioms LangtonsAnt.Round145.r145_blank_strict_38
#print axioms LangtonsAnt.Round145.r145_blank_strictDec_true
#print axioms LangtonsAnt.Round145.r145_blank_strictDec_iff
#print axioms LangtonsAnt.Round145.r145_blank_flat_at_others
#print axioms LangtonsAnt.Round145.r145_blank_reachDec_true
#print axioms LangtonsAnt.Round145.r145_blank_reachDec_iff
#print axioms LangtonsAnt.Round145.r145_blank_prefix_reaches
#print axioms LangtonsAnt.Round145.r145_blank_rank_nine
#print axioms LangtonsAnt.Round145.r145_blank_rank_ten
#print axioms LangtonsAnt.Round145.r145_ladder_inhabited
#print axioms LangtonsAnt.Round145.r145_rank_ten_inhabited
#print axioms LangtonsAnt.Round145.r145_master

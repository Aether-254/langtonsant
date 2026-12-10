/-
  Round144RankUsedLadderSixSevenEight.lean -- Front C, Round 144 (lane P6).

  ## Purpose: extend the per-word first-hit ladder to ranks 6, 7, 8 and settle
  the monotonicity question for `rUsedUpTo`.

  Rounds 141-143 delivered (for the four Front-C reference words) the per-word
  first-hit horizons for ranks 4 and 5, blank's first-hit horizons for ranks
  6/7/8, and the universal single-step law

      rUsedUpTo s (N+1) = rUsedUpTo s N  ∨  rUsedUpTo s (N+1) = rUsedUpTo s N + 1.

  This round completes the ladder:

    1. For each of the four reference words (blank / singleBlack(0,0) / twoBlack
       / twoBlackDiag, with the same board definitions as Round 140) it proves,
       in the kernel, the two-point threshold `rUsedUpTo w (T-1) = k-1 ∧
       rUsedUpTo w T = k` for k = 6, 7, 8 -- twelve pure `decide` leaves.
    2. It cross-checks those first-hit horizons over N = 0..40 by a `decide`
       block (a `List.range (40+1)`.all` Bool) that is proved symbolically
       equivalent to the `∀ N ≤ 40` form (`r144_firstReachDec_iff`), and then
       discharged by `decide` for every (word, k) pair.
    3. It proves the commissioned monotonicity statement
       `N ≤ M → rUsedUpTo s N ≤ rUsedUpTo s M` for *every* state and every pair
       of horizons -- **proved** (not just not-refuted), by re-deriving the
       universal `0`-or-`+1` step law from `rUsedUpTo = qUsed` and iterating.
    4. It provides explicit non-empty witnesses (zero-axiom inhabiting lemmas).

  ## The real definition used (verbatim, no renaming)

  `rUsedUpTo` is `LangtonsAnt.Round69.rUsedUpTo`, defined in
  `r69_rank_defs.lean` line 154 as

      rUsedUpTo s N = EupTo s N + 1 - VupTo s N

  with `EupTo`/`VupTo` the deduplicated undirected-edge / visited-vertex counts
  of the finite window `[0,N)` / `[0,N]`.  The monotone-step proof goes through
  the rank identity `rUsedUpTo s N = qUsed s N` (`r69_rank_defs.lean` line 250).

  ## Reference words (the Round 140 four-board dictionary)

  The four boards, with their *actual* Round-140 definitions:

      blank            board = (fun _ => false)              [LangtonsAnt.blank]
      singleBlack(0,0) board = decide (q = (0,0))            [re-derived pointwise]
      twoBlack         board = decide (q=(1,0) ∨ q=(2,0))    [LangtonsAnt.Round92.twoBlack]
      twoBlackDiag     board = decide (q=(0,0) ∨ q=(1,1))    [re-derived pointwise]

  `singleBlack` and `twoBlackDiag` are written pointwise (identical to the
  Round-140 boards) because their upstream modules (`DelayedHighway`,
  `Round97FourBoardDivergence`) are not present as compiled `.olean` in this
  tree; `twoBlack` is re-exported from the compiled `Round92TwoBlackProfile`.
  The pointwise definitions are definitionally the same board used in Round 140.

  ## Measured first-hit horizons (python probe /tmp/r144_probe.py, N = 0..60)

      word             first N with rUsedUpTo = 6      = 7      = 8
      --------------   ---------------------------   -------  -------
      blank            28                             30       38
      singleBlack(0,0) 29                             31       39
      twoBlack         30                             38       43
      twoBlackDiag     29                             31       39

  (These agree with the brief's blank numbers 28/30/38; the per-word table is
  new.  twoBlack's first rank-8 hit is N = 43, i.e. *outside* [0,40], so the
  N = 0..40 consistency check records it as `∀ N ≤ 40, rUsedUpTo tb N < 8`,
  which is true -- see section 3.)

  ## What is proved here

  1. `r144_monotone_step` / `r144_nondecreasing` / `r144_monotone` -- the
     universal `0`-or-`+1` step law and its monotonicity corollaries.
  2. Twelve per-word two-point thresholds `rUsedUpTo w (T-1) = k-1 ∧
     rUsedUpTo w T = k` for k = 6,7,8 (pure `decide`, 0 axioms).
  3. `r144_firstReachDec_iff` + twelve `r144_firstReach_*` -- the N ≤ 40
     `decide`/symbolic consistency check for every (word, k) first-hit horizon.
  4. `r144_step_by_one_witness` and `r144_ladder_inhabited` -- explicit
     non-empty witnesses (0 axioms).
  5. `r144_master` -- the bundled synthesis.

  ## What this does NOT license

  * The first-hit horizons are for the **four reference words**, not
    `∀ s : State`.
  * The monotonicity theorem `N ≤ M → rUsedUpTo s N ≤ rUsedUpTo s M` is proved
    for **every** state, but it says nothing about the *rate* of growth: a
    `0/1` step sequence can plateau forever, so **no** linear lower bound and
    **no** unboundedness (`∀ k, ∃ N, k ≤ rUsedUpTo s N`) follow from it.
  * `r144_blank_asymptotic_open` and `r144_blank_linear_lower_open` are bare
    `Prop`s, deliberately **never asserted**: proving them would require the
    unformalised Langton-ant highway / rank-divergence theorem.
  * Nothing here involves `HighwayConjecture` / `StandardHighwayFrom`.

  ## Trust base

  Imports `Round135RankUsedFiniteBound` only.  No `sorry`, no `axiom`, no
  `opaque`, no `native_decide`, no `Lean.ofReduceBool`, no `implemented_by`, no
  `unsafe`, no `private theorem`, no `Classical` opened.  `decide` leaves are
  pure kernel reductions with **0 axioms**; the symbolic step law and bridge
  inherit `{propext, Quot.sound}` via `rUsedUpTo_eq_qUsed`.  See the
  `#print axioms` audit at the end (one line per theorem).
-/
import Round135RankUsedFiniteBound

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace LangtonsAnt.Round144

open LangtonsAnt
open LangtonsAnt.Round69

/-! ## 0. Reference words and first-hit thresholds -/

/-- The single-black word at the origin (Round-140 board, written pointwise). -/
abbrev sb : State :=
  { board := fun q => decide (q = (0, 0)), pos := (0, 0), dir := .north }

/-- The two-black word (black at `(1,0)` and `(2,0)`), re-exported from Round 92. -/
abbrev tb : State := LangtonsAnt.Round92.twoBlack

/-- The two-black diagonal word (Round-140 board, written pointwise). -/
abbrev tbd : State :=
  { board := fun q => decide (q = (0, 0) ∨ q = (1, 1)), pos := (0, 0), dir := .north }

/-! First-hit horizons for rank 6. -/

abbrev T6_blank : Nat := 28
abbrev T6_sb : Nat := 29
abbrev T6_tb : Nat := 30
abbrev T6_tbd : Nat := 29

/-! First-hit horizons for rank 7. -/

abbrev T7_blank : Nat := 30
abbrev T7_sb : Nat := 31
abbrev T7_tb : Nat := 38
abbrev T7_tbd : Nat := 31

/-! First-hit horizons for rank 8. -/

abbrev T8_blank : Nat := 38
abbrev T8_sb : Nat := 39
abbrev T8_tb : Nat := 43
abbrev T8_tbd : Nat := 39

/-! ## 1. The universal monotone step and its corollaries -/

/-- **`r144_monotone_step`: one step adds 0 or 1 to `rUsedUpTo`, for *every*
state and *every* horizon.**

`rUsedUpTo s (N+1) = rUsedUpTo s N ∨ rUsedUpTo s (N+1) = rUsedUpTo s N + 1`.
Re-derived verbatim from Round 141/142/143: `rUsedUpTo = qUsed`
(`r69_rank_defs.lean` line 250), and `qUsed s (N+1)` appends at most one new
non-tree step (step `N`) to the `List.range N` count.  TIER: KERNEL (inherits
`{propext, Quot.sound}` via `rUsedUpTo_eq_qUsed`). -/
theorem r144_monotone_step (s : State) (N : Nat) :
    rUsedUpTo s (N + 1) = rUsedUpTo s N ∨ rUsedUpTo s (N + 1) = rUsedUpTo s N + 1 := by
  rw [LangtonsAnt.Round69.rUsedUpTo_eq_qUsed s (N + 1),
      LangtonsAnt.Round69.rUsedUpTo_eq_qUsed s N]
  unfold qUsed
  rw [List.range_succ, List.countP_append, List.countP_singleton]
  by_cases h : (firstEdgeAt s N && !freshLand s N) = true
  · right
    simp [h]
  · left
    simp [h]

/-- **Single-step nondecreasing**: `rUsedUpTo s N ≤ rUsedUpTo s (N+1)`. -/
theorem r144_nondecreasing (s : State) (N : Nat) :
    rUsedUpTo s N ≤ rUsedUpTo s (N + 1) := by
  rcases r144_monotone_step s N with h | h <;> omega

/-- **`r144_monotone` (the commissioned statement): `N ≤ M → rUsedUpTo s N ≤
rUsedUpTo s M`, for *every* state and *every* pair of horizons.**

This is **proved** (not merely not-refuted): it is the iterated single-step
nondecreasing law.  A python search over the four reference words for N ≤ 40
finds no counterexample, consistent with the fact that the statement is a
universal theorem.  TIER: KERNEL (`{propext, Quot.sound}` + `omega`). -/
theorem r144_monotone (s : State) (m n : Nat) (h : m ≤ n) :
    rUsedUpTo s m ≤ rUsedUpTo s n := by
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      omega
  | succ n ih =>
      by_cases hmn : m = n + 1
      · subst m
        omega
      · have hle : m ≤ n := by omega
        have h1 : rUsedUpTo s m ≤ rUsedUpTo s n := ih m hle
        have h2 : rUsedUpTo s n ≤ rUsedUpTo s (n + 1) := r144_nondecreasing s n
        omega

/-! ## 2. Per-word two-point thresholds for ranks 6, 7, 8 -/

/-- **`blank` reaches rank 6 first at `N = 28`** (`rUsedUpTo blank 27 = 5`).
TIER: KERNEL (0 axioms, one `decide` leaf). -/
theorem r144_blank_threshold_six :
    rUsedUpTo blank (T6_blank - 1) = 5 ∧ rUsedUpTo blank T6_blank = 6 := by
  decide

/-- **`blank` reaches rank 7 first at `N = 30`**. TIER: KERNEL (0 axioms). -/
theorem r144_blank_threshold_seven :
    rUsedUpTo blank (T7_blank - 1) = 6 ∧ rUsedUpTo blank T7_blank = 7 := by
  decide

/-- **`blank` reaches rank 8 first at `N = 38`**. TIER: KERNEL (0 axioms). -/
theorem r144_blank_threshold_eight :
    rUsedUpTo blank (T8_blank - 1) = 7 ∧ rUsedUpTo blank T8_blank = 8 := by
  decide

/-- **`singleBlack (0,0)` reaches rank 6 first at `N = 29`**. TIER: KERNEL (0 axioms). -/
theorem r144_sb_threshold_six :
    rUsedUpTo sb (T6_sb - 1) = 5 ∧ rUsedUpTo sb T6_sb = 6 := by
  decide

/-- **`singleBlack (0,0)` reaches rank 7 first at `N = 31`**. TIER: KERNEL (0 axioms). -/
theorem r144_sb_threshold_seven :
    rUsedUpTo sb (T7_sb - 1) = 6 ∧ rUsedUpTo sb T7_sb = 7 := by
  decide

/-- **`singleBlack (0,0)` reaches rank 8 first at `N = 39`**. TIER: KERNEL (0 axioms). -/
theorem r144_sb_threshold_eight :
    rUsedUpTo sb (T8_sb - 1) = 7 ∧ rUsedUpTo sb T8_sb = 8 := by
  decide

/-- **`twoBlack` reaches rank 6 first at `N = 30`**. TIER: KERNEL (0 axioms). -/
theorem r144_tb_threshold_six :
    rUsedUpTo tb (T6_tb - 1) = 5 ∧ rUsedUpTo tb T6_tb = 6 := by
  decide

/-- **`twoBlack` reaches rank 7 first at `N = 38`**. TIER: KERNEL (0 axioms). -/
theorem r144_tb_threshold_seven :
    rUsedUpTo tb (T7_tb - 1) = 6 ∧ rUsedUpTo tb T7_tb = 7 := by
  decide

/-- **`twoBlack` reaches rank 8 first at `N = 43`**. TIER: KERNEL (0 axioms). -/
theorem r144_tb_threshold_eight :
    rUsedUpTo tb (T8_tb - 1) = 7 ∧ rUsedUpTo tb T8_tb = 8 := by
  decide

/-- **`twoBlackDiag` reaches rank 6 first at `N = 29`**. TIER: KERNEL (0 axioms). -/
theorem r144_tbd_threshold_six :
    rUsedUpTo tbd (T6_tbd - 1) = 5 ∧ rUsedUpTo tbd T6_tbd = 6 := by
  decide

/-- **`twoBlackDiag` reaches rank 7 first at `N = 31`**. TIER: KERNEL (0 axioms). -/
theorem r144_tbd_threshold_seven :
    rUsedUpTo tbd (T7_tbd - 1) = 6 ∧ rUsedUpTo tbd T7_tbd = 7 := by
  decide

/-- **`twoBlackDiag` reaches rank 8 first at `N = 39`**. TIER: KERNEL (0 axioms). -/
theorem r144_tbd_threshold_eight :
    rUsedUpTo tbd (T8_tbd - 1) = 7 ∧ rUsedUpTo tbd T8_tbd = 8 := by
  decide

/-! ## 3. First-hit consistency check over N = 0..40 (`decide` vs symbolic) -/

/-- **The per-(word, k) first-hit predicate as a finite `Bool`.**

`firstReachDec w k T` is the `List.range (40+1)`.all` block
`∀ N ≤ 40, (N < T ↔ rUsedUpTo w N < k)`; it says `T` is exactly the first
horizon (within `[0,40]`) at which word `w` reaches rank `k`. -/
def firstReachDec (w : State) (k T : Nat) : Bool :=
  (List.range (40 + 1)).all (fun N => decide (N < T ↔ rUsedUpTo w N < k))

/-- **`r144_firstReachDec_iff`: the `Bool` block is exactly the `∀ N ≤ 40`
symbolic form.**

The left side is the finite `List.range (40+1)`.all` decidability block; the
right side is the `∀ N ≤ 40` statement.  Pure list-membership bookkeeping.
TIER: KERNEL (inherits `{propext, Quot.sound}`). -/
theorem r144_firstReachDec_iff (w : State) (k T : Nat) :
    firstReachDec w k T = true ↔ (∀ N, N ≤ 40 → (N < T ↔ rUsedUpTo w N < k)) := by
  unfold firstReachDec
  rw [List.all_eq_true]
  constructor
  · intro h N hN
    have hmem : N ∈ List.range (40 + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hN)
    exact of_decide_eq_true (h N hmem)
  · intro h N hN
    have hle : N ≤ 40 := Nat.le_of_lt_succ (List.mem_range.mp hN)
    exact decide_eq_true (h N hle)

/-! ## 3a. The twelve `decide` leaves for the first-hit consistency check -/

/-- `blank` rank 6: first hit at `N = 28` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_blank_six : firstReachDec blank 6 T6_blank = true := by
  decide

/-- `blank` rank 7: first hit at `N = 30` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_blank_seven : firstReachDec blank 7 T7_blank = true := by
  decide

/-- `blank` rank 8: first hit at `N = 38` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_blank_eight : firstReachDec blank 8 T8_blank = true := by
  decide

/-- `singleBlack (0,0)` rank 6: first hit at `N = 29` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_sb_six : firstReachDec sb 6 T6_sb = true := by
  decide

/-- `singleBlack (0,0)` rank 7: first hit at `N = 31` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_sb_seven : firstReachDec sb 7 T7_sb = true := by
  decide

/-- `singleBlack (0,0)` rank 8: first hit at `N = 39` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_sb_eight : firstReachDec sb 8 T8_sb = true := by
  decide

/-- `twoBlack` rank 6: first hit at `N = 30` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_tb_six : firstReachDec tb 6 T6_tb = true := by
  decide

/-- `twoBlack` rank 7: first hit at `N = 38` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_tb_seven : firstReachDec tb 7 T7_tb = true := by
  decide

/-- `twoBlack` rank 8: first hit at `N = 43` (outside `[0,40]`), i.e. over
`N ≤ 40` we certify `rUsedUpTo tb N < 8` for every `N`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_tb_eight : firstReachDec tb 8 T8_tb = true := by
  decide

/-- `twoBlackDiag` rank 6: first hit at `N = 29` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_tbd_six : firstReachDec tbd 6 T6_tbd = true := by
  decide

/-- `twoBlackDiag` rank 7: first hit at `N = 31` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_tbd_seven : firstReachDec tbd 7 T7_tbd = true := by
  decide

/-- `twoBlackDiag` rank 8: first hit at `N = 39` over `N ≤ 40`. TIER: KERNEL (0 axioms). -/
theorem r144_firstReach_tbd_eight : firstReachDec tbd 8 T8_tbd = true := by
  decide

/-! ## 4. Explicit non-empty witnesses -/

/-- **`r144_step_by_one_witness`: blank's step from `27` to `28` is exactly
`+1`** (the first-6 jump), inhabiting the `0`-or-`+1` step law.  TIER: KERNEL
(0 axioms, one `decide` leaf). -/
theorem r144_step_by_one_witness :
    rUsedUpTo blank T6_blank = rUsedUpTo blank (T6_blank - 1) + 1 := by
  decide

/-- **`r144_ladder_inhabited`: the rank-8 rung is genuinely inhabited** by
`blank` at `N = 38`.  Zero-axiom inhabiting lemma (constructive witness, no
`Classical.choice`).  TIER: KERNEL (0 axioms). -/
theorem r144_ladder_inhabited :
    ∃ (s : State) (N : Nat), rUsedUpTo s N = 8 := by
  refine ⟨blank, T8_blank, ?_⟩
  exact r144_blank_threshold_eight.2

/-! ## 5. Honest boundary (bare `Prop`s, never asserted) -/

/-- **OPEN (NOT PROVED, NOT REFUTED): blank's rank is unbounded above.**

`r144_blank_asymptotic_open := ∀ k, ∃ N, k ≤ rUsedUpTo blank N`.

A bare `Prop`, deliberately **never asserted**.  `r144_monotone_step` (each
step adds 0 or +1) plus the finite measurements prove only finite witnesses
(ranks 1..8 are reached); a 0/1 sequence can reach any finite rank and then
plateau, so unboundedness does **not** follow. -/
def r144_blank_asymptotic_open : Prop :=
  ∀ k : Nat, ∃ N : Nat, k ≤ rUsedUpTo blank N

/-- **OPEN (NOT PROVED, NOT REFUTED): a linear lower bound for blank's rank.**

`r144_blank_linear_lower_open := ∀ N, N / 8 ≤ rUsedUpTo blank N`.

A bare `Prop`, deliberately **never asserted**.  It needs a proof that blank's
walk closes cycles at a positive linear rate -- the unformalised highway /
rank-divergence theorem.  No concrete linear constant is asserted anywhere. -/
def r144_blank_linear_lower_open : Prop :=
  ∀ N : Nat, N / 8 ≤ rUsedUpTo blank N

/-! ## 6. Master synthesis -/

/-- **Front-C rank-used ladder + monotonicity master (Round 144).**

Bundles: (1) the universal `0`-or-`+1` monotone step; (2) single-step
nondecreasing; (3) the commissioned monotonicity `N ≤ M → rUsedUpTo s N ≤
rUsedUpTo s M` (proved); (4) the twelve per-word two-point thresholds for ranks
6,7,8; (5) the `∀ N ≤ 40` `decide`/symbolic bridge; (6) the twelve first-hit
`decide` leaves; (7) the `+1` step witness; (8) the rank-8 inhabiting witness.
The two open bare `Prop`s are deliberately **not** included.  TIER: KERNEL
(`decide` leaves 0 axioms; symbolic parts `{propext, Quot.sound}`). -/
theorem r144_master :
    -- (1) universal monotone step
    (∀ (s : State) (N : Nat),
       rUsedUpTo s (N + 1) = rUsedUpTo s N ∨ rUsedUpTo s (N + 1) = rUsedUpTo s N + 1) ∧
    -- (2) nondecreasing single-step
    (∀ (s : State) (N : Nat), rUsedUpTo s N ≤ rUsedUpTo s (N + 1)) ∧
    -- (3) monotonicity (the commissioned statement, proved)
    (∀ (s : State) (N M : Nat), N ≤ M → rUsedUpTo s N ≤ rUsedUpTo s M) ∧
    -- (4) twelve per-word two-point thresholds
    (rUsedUpTo blank (T6_blank - 1) = 5 ∧ rUsedUpTo blank T6_blank = 6) ∧
    (rUsedUpTo blank (T7_blank - 1) = 6 ∧ rUsedUpTo blank T7_blank = 7) ∧
    (rUsedUpTo blank (T8_blank - 1) = 7 ∧ rUsedUpTo blank T8_blank = 8) ∧
    (rUsedUpTo sb (T6_sb - 1) = 5 ∧ rUsedUpTo sb T6_sb = 6) ∧
    (rUsedUpTo sb (T7_sb - 1) = 6 ∧ rUsedUpTo sb T7_sb = 7) ∧
    (rUsedUpTo sb (T8_sb - 1) = 7 ∧ rUsedUpTo sb T8_sb = 8) ∧
    (rUsedUpTo tb (T6_tb - 1) = 5 ∧ rUsedUpTo tb T6_tb = 6) ∧
    (rUsedUpTo tb (T7_tb - 1) = 6 ∧ rUsedUpTo tb T7_tb = 7) ∧
    (rUsedUpTo tb (T8_tb - 1) = 7 ∧ rUsedUpTo tb T8_tb = 8) ∧
    (rUsedUpTo tbd (T6_tbd - 1) = 5 ∧ rUsedUpTo tbd T6_tbd = 6) ∧
    (rUsedUpTo tbd (T7_tbd - 1) = 6 ∧ rUsedUpTo tbd T7_tbd = 7) ∧
    (rUsedUpTo tbd (T8_tbd - 1) = 7 ∧ rUsedUpTo tbd T8_tbd = 8) ∧
    -- (5) decide/symbolic bridge
    (∀ (w : State) (k T : Nat), firstReachDec w k T = true ↔
        (∀ N, N ≤ 40 → (N < T ↔ rUsedUpTo w N < k))) ∧
    -- (6) twelve first-hit decide leaves
    firstReachDec blank 6 T6_blank = true ∧ firstReachDec blank 7 T7_blank = true ∧
    firstReachDec blank 8 T8_blank = true ∧
    firstReachDec sb 6 T6_sb = true ∧ firstReachDec sb 7 T7_sb = true ∧
    firstReachDec sb 8 T8_sb = true ∧
    firstReachDec tb 6 T6_tb = true ∧ firstReachDec tb 7 T7_tb = true ∧
    firstReachDec tb 8 T8_tb = true ∧
    firstReachDec tbd 6 T6_tbd = true ∧ firstReachDec tbd 7 T7_tbd = true ∧
    firstReachDec tbd 8 T8_tbd = true ∧
    -- (7) +1 step witness
    (rUsedUpTo blank T6_blank = rUsedUpTo blank (T6_blank - 1) + 1) ∧
    -- (8) rank-8 inhabiting witness
    (∃ (s : State) (N : Nat), rUsedUpTo s N = 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s N
    exact r144_monotone_step s N
  · intro s N
    exact r144_nondecreasing s N
  · intro s N M h
    exact r144_monotone s N M h
  · exact r144_blank_threshold_six
  · exact r144_blank_threshold_seven
  · exact r144_blank_threshold_eight
  · exact r144_sb_threshold_six
  · exact r144_sb_threshold_seven
  · exact r144_sb_threshold_eight
  · exact r144_tb_threshold_six
  · exact r144_tb_threshold_seven
  · exact r144_tb_threshold_eight
  · exact r144_tbd_threshold_six
  · exact r144_tbd_threshold_seven
  · exact r144_tbd_threshold_eight
  · intro w k T
    exact r144_firstReachDec_iff w k T
  · exact r144_firstReach_blank_six
  · exact r144_firstReach_blank_seven
  · exact r144_firstReach_blank_eight
  · exact r144_firstReach_sb_six
  · exact r144_firstReach_sb_seven
  · exact r144_firstReach_sb_eight
  · exact r144_firstReach_tb_six
  · exact r144_firstReach_tb_seven
  · exact r144_firstReach_tb_eight
  · exact r144_firstReach_tbd_six
  · exact r144_firstReach_tbd_seven
  · exact r144_firstReach_tbd_eight
  · exact r144_step_by_one_witness
  · exact r144_ladder_inhabited

end LangtonsAnt.Round144

/-! ## Axiom audit (one line per theorem) -/

#print axioms LangtonsAnt.Round144.r144_monotone_step
#print axioms LangtonsAnt.Round144.r144_nondecreasing
#print axioms LangtonsAnt.Round144.r144_monotone
#print axioms LangtonsAnt.Round144.r144_blank_threshold_six
#print axioms LangtonsAnt.Round144.r144_blank_threshold_seven
#print axioms LangtonsAnt.Round144.r144_blank_threshold_eight
#print axioms LangtonsAnt.Round144.r144_sb_threshold_six
#print axioms LangtonsAnt.Round144.r144_sb_threshold_seven
#print axioms LangtonsAnt.Round144.r144_sb_threshold_eight
#print axioms LangtonsAnt.Round144.r144_tb_threshold_six
#print axioms LangtonsAnt.Round144.r144_tb_threshold_seven
#print axioms LangtonsAnt.Round144.r144_tb_threshold_eight
#print axioms LangtonsAnt.Round144.r144_tbd_threshold_six
#print axioms LangtonsAnt.Round144.r144_tbd_threshold_seven
#print axioms LangtonsAnt.Round144.r144_tbd_threshold_eight
#print axioms LangtonsAnt.Round144.r144_firstReachDec_iff
#print axioms LangtonsAnt.Round144.r144_firstReach_blank_six
#print axioms LangtonsAnt.Round144.r144_firstReach_blank_seven
#print axioms LangtonsAnt.Round144.r144_firstReach_blank_eight
#print axioms LangtonsAnt.Round144.r144_firstReach_sb_six
#print axioms LangtonsAnt.Round144.r144_firstReach_sb_seven
#print axioms LangtonsAnt.Round144.r144_firstReach_sb_eight
#print axioms LangtonsAnt.Round144.r144_firstReach_tb_six
#print axioms LangtonsAnt.Round144.r144_firstReach_tb_seven
#print axioms LangtonsAnt.Round144.r144_firstReach_tb_eight
#print axioms LangtonsAnt.Round144.r144_firstReach_tbd_six
#print axioms LangtonsAnt.Round144.r144_firstReach_tbd_seven
#print axioms LangtonsAnt.Round144.r144_firstReach_tbd_eight
#print axioms LangtonsAnt.Round144.r144_step_by_one_witness
#print axioms LangtonsAnt.Round144.r144_ladder_inhabited
#print axioms LangtonsAnt.Round144.r144_master

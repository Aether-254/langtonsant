/-
  Round72Rank2Unified.lean -- Front C, Round 72: the unified rank-2 topological
  trichotomy (`Theta | Fig8 | Dumbbell`) and the single-entry theorem.

  Round 70 closed the *theta* half of forever-confinement (`mult = 0`), and
  Round 71 closed the *non-theta* half for the figure-8 and dumbbell cores
  (`mult <= 2`, or two reverse traversals; `mult <= 2` in the no-reentry
  reading).  Round 70 (NoStart) further showed that the *bounded* theta bound
  `mult <= 3` follows from cycle rank `rUsedUpTo s N <= 2` with **no** start
  hypothesis.

  This file does not prove anything new about the ant; it *packages* the three
  rank-2 2-core topologies into a single inductive `Rank2ConfinedCore` carrying
  each topology's structural frame, its forever-confinement hypothesis, and a
  distinguished target arc `(u, v)`, and states the three closures uniformly:

  * `rank2_forever_confined_mult_dichotomy` : for **any** forever-confined
    rank-2 core, in the theta case `mult s N (u,v) = 0`, and in the figure-8 /
    dumbbell cases `mult s N (u,v) <= 2` or `2 <= mult s N (v,u)`.

  * `rank2_forever_confined_mult_le_two_no_reenter` : the tightening under the
    no-reentry reading -- if the reverse target arc `(v,u)` is never traversed
    inside the window, then `mult s N (u,v) <= 2` (for the non-theta cores;
    the theta core already gives `= 0`).

  * `rank2_theta_mult_le_three_of_rank_le_two` : the unified corollary with
    `Round70NoStart.mult_le_three_of_rank_le_two_nostart` -- for a theta core,
    `rUsedUpTo s N <= 2` forces `mult s N (u,v) <= 3` **unconditionally**, with
    no start hypothesis and no confinement hypothesis.

  ## Trust base

  Imports `Round70NoStart`, `Round70Escape`, `Round71NonThetaConfined` (hence
  `Round62`, `Round63`, `Round67`, `Round68Chord`, `Round69Confined`,
  `Round69NonTheta`, `r69_rank_theta`).  No `sorry`, no `axiom`, no
  `native_decide`, no Mathlib.  Every theorem here is a pure `cases`/`exact`
  composition of the imported kernels, so the axiom base is the inherited
  Round-62/67/69 baseline `{propext, Classical.choice, Quot.sound}` -- nothing
  new is introduced.
-/
import Round70NoStart
import Round70Escape
import Round71NonThetaConfined

namespace LangtonsAnt.Round72

open LangtonsAnt

/-! ## 0. Re-exports (canonical declarations) -/

/-- Directed-arc multiplicity in the window `[0, N)` (Round-62 declaration). -/
abbrev mult (s : State) (N : Nat) (α : Point × Point) : Nat :=
  LangtonsAnt.Round62.mult s N α

/-- Directed arc taken at time `n` (Round-62 declaration). -/
abbrev arcAt (s : State) (n : Nat) : Point × Point :=
  LangtonsAnt.Round62.arcAt s n

/-- The undirected used-edge relation (canonical Round-63 declaration; the one
used by the Round-66/67/69/70 theta frame). -/
abbrev usedEdge (s : State) (x y : Point) : Prop :=
  LangtonsAnt.Round63.usedEdge s x y

/-- The theta skeleton predicate (Round-67 declaration). -/
abbrev Theta (w1 w2 : Nat → Point) (L1 L2 : Nat) (x : Point) : Prop :=
  LangtonsAnt.Round67.Theta w1 w2 L1 L2 x

/-- The figure-8 frame predicate (Round-69 declaration). -/
abbrev Fig8 (w1 : Nat → Point) (L1 : Nat) (w2 : Nat → Point) (L2 : Nat)
    (x : Point) : Prop :=
  LangtonsAnt.Round69.Fig8 w1 L1 w2 L2 x

/-- The dumbbell frame predicate (Round-69 declaration). -/
abbrev Dumbbell (wa : Nat → Point) (La : Nat) (wb : Nat → Point) (Lb : Nat)
    (p : Nat → Point) (Lp : Nat) (x : Point) : Prop :=
  LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp x

/-- The exposed degree-two chain-frame hypothesis (Round-69 declaration). -/
abbrev ChainFrame (T : Point → Prop) (w : Nat → Point) (L : Nat) : Prop :=
  LangtonsAnt.Round69.ChainFrame T w L

/-- The chain injectivity hypothesis (Round-69 declaration). -/
abbrev ChainInj (w : Nat → Point) (L : Nat) : Prop :=
  LangtonsAnt.Round69.ChainInj w L

/-- The theta edge list: two chains plus the chord (Round-69 declaration). -/
abbrev thetaEdgeList (w1 w2 : Nat → Point) (L1 L2 : Nat) : List (Point × Point) :=
  LangtonsAnt.Round69.thetaEdgeList w1 w2 L1 L2

/-- The undirected edge of `e` is traversed within `[0, N)` (Round-69
declaration). -/
abbrev arcUsedUpTo (s : State) (N : Nat) (e : Point × Point) : Prop :=
  LangtonsAnt.Round69.arcUsedUpTo s N e

/-- Cycle rank of the finite-window used graph (Round-69 declaration). -/
abbrev rUsedUpTo (s : State) (N : Nat) : Nat :=
  LangtonsAnt.Round69.rUsedUpTo s N

/-! ## 1. The three rank-2 2-core topologies -/

/-- The kind of a rank-2 2-core. -/
inductive Rank2Kind where
| theta
| fig8
| dumbbell

/-! ## 2. The case-specific data

Each constructor carries the *full* structural frame of one topology, its
forever-confinement hypothesis, and (for the theta) the extra hypotheses the
rank corollary consumes.  The distinguished target arc `(u, v)` is the index of
the family: for the theta it is the chord `(u, v)`; for the figure-8 it is an
interior arc `(w1 i, w1 (i+1))` of cycle `w1`; for the dumbbell it is an
interior arc `(p i, p (i+1))` of the bridge `p`. -/

inductive Rank2CoreData (s : State) (N : Nat) : Rank2Kind → Point → Point → Type where
| theta (u v : Point) (w1 w2 : Nat → Point) (L1 L2 : Nat)
    (h10 : w1 0 = v) (h1u : w1 (L1 + 1) = u)
    (h20 : w2 0 = v) (h2u : w2 (L2 + 1) = u)
    (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2)
    (hinj1 : ∀ i j, i ≤ L1 + 1 → j ≤ L1 + 1 → w1 i = w1 j → i = j)
    (hinj2 : ∀ i j, i ≤ L2 + 1 → j ≤ L2 + 1 → w2 i = w2 j → i = j)
    (hdisj2 : ∀ j, j ≤ L2 + 1 → w2 j ≠ w1 1)
    (hdisj1 : ∀ j, j ≤ L1 + 1 → w1 j ≠ w2 1)
    (hdeg_u : ∀ q, usedEdge s u q →
      q = v ∨ q = w1 L1 ∨ q = w2 L2 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hdeg_v : ∀ q, usedEdge s v q →
      q = u ∨ q = w1 1 ∨ q = w2 1 ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain1 : ∀ j, 1 ≤ j → j ≤ L1 → ∀ q, usedEdge s (w1 j) q →
      q = w1 (j - 1) ∨ q = w1 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hchain2 : ∀ j, 1 ≤ j → j ≤ L2 → ∀ q, usedEdge s (w2 j) q →
      q = w2 (j - 1) ∨ q = w2 (j + 1) ∨ ¬ Theta w1 w2 L1 L2 q)
    (hcross : ∀ i, i ≤ L1 + 1 → ∀ j, j ≤ L2 + 1 → w1 i = w2 j →
      (i = 0 ∧ j = 0) ∨ (i = L1 + 1 ∧ j = L2 + 1))
    (hθE : ∀ e ∈ thetaEdgeList w1 w2 L1 L2, arcUsedUpTo s N e)
    (hconf : ∀ t, Theta w1 w2 L1 L2 (run s t).pos) :
    Rank2CoreData s N .theta u v
| fig8 (w1 : Nat → Point) (L1 : Nat) (w2 : Nat → Point) (L2 : Nat) (i : Nat)
    (hfr : ChainFrame (Fig8 w1 L1 w2 L2) w1 L1) (hinj : ChainInj w1 L1)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ L1)
    (hconf : ∀ t, Fig8 w1 L1 w2 L2 (run s t).pos) :
    Rank2CoreData s N .fig8 (w1 i) (w1 (i + 1))
| dumbbell (wa : Nat → Point) (La : Nat) (wb : Nat → Point) (Lb : Nat)
    (p : Nat → Point) (Lp : Nat) (i : Nat)
    (hfr : ChainFrame (Dumbbell wa La wb Lb p Lp) p Lp) (hinj : ChainInj p Lp)
    (hi : 1 ≤ i) (hiL : i + 3 ≤ Lp)
    (hconf : ∀ t, Dumbbell wa La wb Lb p Lp (run s t).pos) :
    Rank2CoreData s N .dumbbell (p i) (p (i + 1))

/-! ## 3. The unified forever-confined rank-2 core

A single object packaging a state `s`, a horizon `N`, the topology kind, the
distinguished target arc `(u, v)`, and the case-specific structural data. -/
structure Rank2ConfinedCore where
  s : State
  N : Nat
  kind : Rank2Kind
  u : Point
  v : Point
  data : Rank2CoreData s N kind u v

/-! ## 4. The unified trichotomy -/

/-- **The rank-2 forever-confinement trichotomy.**

For **any** forever-confined rank-2 2-core (theta, figure-8, or dumbbell):

* if the core is a **theta**, its chord arc is never traversed, so
  `mult s N (u, v) = 0`;
* if the core is a **figure-8** or a **dumbbell**, then `mult s N (u, v) <= 2`,
  or the reverse arc `(v, u)` is traversed at least twice:
  `2 <= mult s N (v, u)`.

This is the single-entry form of `Round70.mult_eq_zero_of_theta_forever_confined`
together with `Round71.fig8_mult_le_two_or_back_of_forever_confined` and
`Round71.dumbbell_mult_le_two_or_back_of_forever_confined`. -/
theorem rank2_forever_confined_mult_dichotomy (C : Rank2ConfinedCore) :
    (C.kind = .theta → mult C.s C.N (C.u, C.v) = 0) ∧
    (C.kind = .fig8 ∨ C.kind = .dumbbell →
      mult C.s C.N (C.u, C.v) ≤ 2 ∨ 2 ≤ mult C.s C.N (C.v, C.u)) := by
  cases C with
  | mk s N kind u v data =>
    cases data with
    | theta u v w1 w2 L1 L2 h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
        hdeg_u hdeg_v hchain1 hchain2 hcross hθE hconf =>
        constructor
        · intro _hk
          exact LangtonsAnt.Round70.mult_eq_zero_of_theta_forever_confined s N
            h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1 hdeg_u hdeg_v
            hchain1 hchain2 hconf
        · intro hnt
          rcases hnt with h | h <;> cases h
    | fig8 w1 L1 w2 L2 i hfr hinj hi hiL hconf =>
        constructor
        · intro hk
          cases hk
        · intro _hnt
          exact LangtonsAnt.Round71.fig8_mult_le_two_or_back_of_forever_confined
            (s := s) (N := N) (w1 := w1) (L1 := L1) (w2 := w2) (L2 := L2) (i := i)
            hfr hinj hi hiL hconf
    | dumbbell wa La wb Lb p Lp i hfr hinj hi hiL hconf =>
        constructor
        · intro hk
          cases hk
        · intro _hnt
          exact LangtonsAnt.Round71.dumbbell_mult_le_two_or_back_of_forever_confined
            (s := s) (N := N) (wa := wa) (La := La) (wb := wb) (Lb := Lb)
            (p := p) (Lp := Lp) (i := i)
            hfr hinj hi hiL hconf

/-! ## 5. The no-reentry tightening -/

/-- **No-reentry reading of the trichotomy.**

For a forever-confined figure-8 / dumbbell core, if the reverse target arc
`(v, u)` is never traversed inside the window `[0, N)`, then the bound closes to
`mult s N (u, v) <= 2`.  (For a theta core the trichotomy already gives the
stronger `mult = 0`; the `kind` premise here simply rules the theta out so the
statement is exactly Round 71's one-way corollaries.) -/
theorem rank2_forever_confined_mult_le_two_no_reenter (C : Rank2ConfinedCore)
    (hback : ∀ t, t < C.N → arcAt C.s t ≠ (C.v, C.u)) :
    (C.kind = .fig8 ∨ C.kind = .dumbbell) → mult C.s C.N (C.u, C.v) ≤ 2 := by
  intro hnt
  cases C with
  | mk s N kind u v data =>
    cases data with
    | theta u v w1 w2 L1 L2 h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
        hdeg_u hdeg_v hchain1 hchain2 hcross hθE hconf =>
        rcases hnt with h | h <;> cases h
    | fig8 w1 L1 w2 L2 i hfr hinj hi hiL hconf =>
        exact LangtonsAnt.Round71.fig8_mult_le_two_of_forever_confined_no_reenter
          (s := s) (N := N) (w1 := w1) (L1 := L1) (w2 := w2) (L2 := L2) (i := i)
          hfr hinj hi hiL hconf hback
    | dumbbell wa La wb Lb p Lp i hfr hinj hi hiL hconf =>
        exact LangtonsAnt.Round71.dumbbell_mult_le_two_of_forever_confined_no_reenter
          (s := s) (N := N) (wa := wa) (La := La) (wb := wb) (Lb := Lb)
          (p := p) (Lp := Lp) (i := i)
          hfr hinj hi hiL hconf hback

/-! ## 6. The unified rank corollary (zero start hypothesis) -/

/-- **Single-entry theta bound from cycle rank at most two.**

For a theta core, the cycle-rank bound `rUsedUpTo s N <= 2` forces
`mult s N (u, v) <= 3` -- **unconditionally**: no start hypothesis
(`Theta … (run s 0).pos`), and no forever-confinement hypothesis.  This is the
unified corollary combining `Round70NoStart.mult_le_three_of_rank_le_two_nostart`
with the theta arm of `Rank2ConfinedCore`. -/
theorem rank2_theta_mult_le_three_of_rank_le_two (C : Rank2ConfinedCore)
    (hrank : rUsedUpTo C.s C.N ≤ 2) :
    C.kind = .theta → mult C.s C.N (C.u, C.v) ≤ 3 := by
  intro hk
  cases C with
  | mk s N kind u v data =>
    cases data with
    | theta u v w1 w2 L1 L2 h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1
        hdeg_u hdeg_v hchain1 hchain2 hcross hθE hconf =>
        exact LangtonsAnt.Round70.mult_le_three_of_rank_le_two_nostart s N
          h10 h1u h20 h2u hL1 hL2 hinj1 hinj2 hdisj2 hdisj1 hdeg_u hdeg_v
          hchain1 hchain2 hcross hθE hrank
    | fig8 w1 L1 w2 L2 i hfr hinj hi hiL hconf =>
        cases hk
    | dumbbell wa La wb Lb p Lp i hfr hinj hi hiL hconf =>
        cases hk

/-! ## 7. Honest stratification (summary)

The three theorems above are *pure compositions* of the Round-70/71 kernels;
they introduce no new ant reasoning, no `sorry`, no `axiom`, no
`native_decide`, no Mathlib.  The only surviving open obligation is unchanged
from Round 71 (obligation `R2'` of Round 69): the reverse-traversal
alternative `2 <= mult (v,u)` for the figure-8 / dumbbell, which needs the
global straight-cell escape analysis and is not silently assumed here. -/

end LangtonsAnt.Round72

/-! ## Axiom audit -/

#print axioms LangtonsAnt.Round72.rank2_forever_confined_mult_dichotomy
#print axioms LangtonsAnt.Round72.rank2_forever_confined_mult_le_two_no_reenter
#print axioms LangtonsAnt.Round72.rank2_theta_mult_le_three_of_rank_le_two

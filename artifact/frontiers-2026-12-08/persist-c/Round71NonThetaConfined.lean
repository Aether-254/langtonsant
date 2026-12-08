/-
  Round71NonThetaConfined.lean -- Front C, Round 71 (track C kernel contribution).

  ## Question

  Round 70 closed the *theta* half of the forever-confinement story: under
  `∀ t, Theta w1 w2 L1 L2 (run s t).pos` the Round-67 escape disjunct
  `¬ Theta … q` of every degree/chain hypothesis is unreachable, because every
  used edge has both endpoints on the trajectory (`usedEdge_mem_frame`).
  Stripping the disjuncts (`strip_escape3`, `strip_escape2`) collapses the
  Round-67 escape frame onto Round 66's *pure* theta frame, and
  `Round66.theta_frame_no_alpha` gives `arcAt s n ≠ (u,v)` for every `n`, hence
  `mult s N (u,v) = 0`.

  This round applies the *same* escape-stripping mechanism to the two
  **non-theta** rank-2 2-cores of Round 69 -- the figure-8 (two cycles sharing a
  junction) and the dumbbell (two cycles joined by a bridge path) -- and derives
  the pure-kernel closure that is the honest non-theta analogue of the theta
  `mult = 0`:

  * the escape disjunct `¬ T q` of a non-theta degree-two chain frame
    (`ChainFrameEsc`) is unreachable under forever confinement, so the frame
    collapses to the *pure* chain frame (`ChainFramePure`) -- the exact
    two-neighbour form `Round69.ChainFrame_neigh` delivers;

  * the escape disjunct of a three-way junction/hub frame (`JunctionEsc`) is
    likewise unreachable, collapsing to a pure three-way frame (`JunctionPure`);

  * the two facts are recorded for the actual frame predicates `Fig8` and
    `Dumbbell` (`*_escape_unreachable`, `*_chain_escape_stripped`,
    `*_junction_no_escape`);

  * composed with Round 69's chain bound this gives the **tight multiplicity
    bound** for a forever-confined figure-8 / dumbbell:

        mult s N (w i, w (i+1)) ≤ 2   ∨   2 ≤ mult s N (w (i+1), w i)

    and, in the one-way / no-reentry reading (no reverse traversal of the chain
    arc inside the window),

        mult s N (w i, w (i+1)) ≤ 2.

  ## What is deliberately *not* claimed (honest stratification)

  For the theta, the stripped frame is *empty* (the chord is never traversed),
  which is why the tight closure is `mult = 0`.  A figure-8 and a dumbbell have
  **no chord**: the figure-8 is two cycles sharing one vertex (no shared edge),
  and the dumbbell is two cycles plus a bridge (the bridge is part of the
  frame, not a third branch left out of it).  Consequently there is no
  distinguished arc that is "never traversed", and `mult = 0` is *not* a
  consequence of forever confinement for these two types.

  The remaining gap is therefore exactly obligation `R2'` of Round 69: proving
  that the reverse-traversal alternative (`2 ≤ mult (v,u)`) cannot in fact
  occur -- equivalently, that a *pure* figure-8 / dumbbell supports no bounded
  orbit at all.  Round 69's stratification note shows corridor rigidity is
  *satisfied* in the surviving configuration (all four demanded colour bits
  agree), so this needs the global escape analysis (straight cells and colour
  parity around a closed cycle), not another corridor lemma.  It is recorded
  here as an open obligation, not silently assumed.  The theorems below are
  exactly the *local* half -- the escape disjunct is unreachable, and the only
  obstruction left is the reverse-transit alternative -- in the form the global
  argument consumes.

  ## Trust base

  Imports `Round70Escape` (hence `Round69Confined`, `Round69NonTheta`,
  `Round67`, `Round66`, `Round68Chord`, `Round62`, `Round63`, `LangtonsAnt`).
  No `sorry`, no `axiom`, no `native_decide`, no Mathlib.

  The new escape-stripping declarations are **`Classical.choice`-free** (they
  are local, constructive facts about used edges; `#print axioms` reports at
  most `{propext, Quot.sound}`).  The two multiplicity corollaries at the end
  cite Round 69's `chain_mult_le_two_or_back` /
  `chain_mult_le_two_of_oneway`, whose `Classical.choice` comes (once, through
  `Round62.exists_consecutive_triple_of_count_ge_three`) from Lean core's
  `List.pairwise_lt_range`; that is the established Round-67/69 baseline and is
  inherited verbatim, not introduced here.
-/
import Round70Escape

namespace LangtonsAnt.Round71

open LangtonsAnt

/-! ## 0. Vocabulary

`Round63.usedEdge` is the canonical used-edge relation (the one occurring in the
Round-66/67/69/70 frames).  `Round68.usedEdge` has the same definition
(`Round69.usedEdge_r68_r63` is `Iff.rfl`), so the two notions are definitionally
equal. -/

/-- The undirected edge set of the trajectory (canonical Round-63 declaration). -/
abbrev usedEdge (s : State) (x y : Point) : Prop := LangtonsAnt.Round63.usedEdge s x y

/-- Directed-arc multiplicity in the window `[0, N)` (Round-62 declaration). -/
abbrev mult (s : State) (N : Nat) (α : Point × Point) : Nat :=
  LangtonsAnt.Round62.mult s N α

/-- Directed arc taken at time `n` (Round-62 declaration). -/
abbrev arcAt (s : State) (n : Nat) : Point × Point :=
  LangtonsAnt.Round62.arcAt s n

/-! ## 1. The non-theta escape frames, and their pure forms

`Round69.ChainFrame` is *geometric* (it constrains every adjacent frame cell),
and `Round69.ChainFrame_neigh` already transfers it to the used graph.  The
Round-67 escape frame, by contrast, is a *used-edge* frame carrying an explicit
`¬ T q` disjunct.  To make the Round-70 escape-stripping mechanism applicable to
the non-theta types, the used-edge forms are stated here with the same escape
disjunct, and the strip lemmas are the exact non-theta analogue of
`Round70.strip_escape2` / `Round70.strip_escape3`. -/

/-- **Escape chain frame.**  Every used edge out of an interior chain cell goes
to one of the two chain neighbours or leaves `T`.  This is the figure-8/dumbbell
analogue of Round 67's `hchain_*`. -/
def ChainFrameEsc (s : State) (T : Point → Prop) (w : Nat → Point) (L : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < L → ∀ q, usedEdge s (w k) q →
    q = w (k - 1) ∨ q = w (k + 1) ∨ ¬ T q

/-- **Pure chain frame.**  The same frame with the escape disjunct stripped. -/
def ChainFramePure (s : State) (w : Nat → Point) (L : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < L → ∀ q, usedEdge s (w k) q →
    q = w (k - 1) ∨ q = w (k + 1)

/-- **Escape junction frame.**  A degree-three branch cell (the dumbbell hubs,
or a degree-three reading of the figure-8 junction) whose used edges are the
three branch cells or leave `T`.  This is the figure-8/dumbbell analogue of
Round 67's `hdeg_u` / `hdeg_v`. -/
def JunctionEsc (s : State) (T : Point → Prop) (x a b c : Point) : Prop :=
  ∀ q, usedEdge s x q → q = a ∨ q = b ∨ q = c ∨ ¬ T q

/-- **Pure junction frame.**  The same frame with the escape disjunct stripped. -/
def JunctionPure (s : State) (x a b c : Point) : Prop :=
  ∀ q, usedEdge s x q → q = a ∨ q = b ∨ q = c

/-! ## 2. Forever confinement kills the escape disjunct

The two strip lemmas are the non-theta versions of `Round70.strip_escape2` /
`Round70.strip_escape3`.  They consume the same `usedEdge_mem_frame` fact (both
endpoints of a used edge lie on the trajectory, hence in `T` by confinement),
so the disjunct `¬ T q` can never be the case. -/

/-- **Strip the escape disjunct from a two-way chain hypothesis.** -/
theorem strip_chain_escape (s : State) {T : Point → Prop} {w : Nat → Point} {L : Nat}
    (hT : ∀ t, T (run s t).pos) (h : ChainFrameEsc s T w L) :
    ChainFramePure s w L := by
  intro k hk hkL q hq
  exact LangtonsAnt.Round70.strip_escape2 (s := s) (T := T) hT
    (A := fun q => q = w (k - 1)) (B := fun q => q = w (k + 1))
    (h k hk hkL) q hq

/-- **Strip the escape disjunct from a three-way junction hypothesis.** -/
theorem strip_junction_escape (s : State) {T : Point → Prop} {x a b c : Point}
    (hT : ∀ t, T (run s t).pos) (h : JunctionEsc s T x a b c) :
    JunctionPure s x a b c := by
  intro q hq
  exact LangtonsAnt.Round70.strip_escape3 (s := s) (T := T) hT
    (A := fun q => q = a) (B := fun q => q = b) (C := fun q => q = c) h q hq

/-! ## 3. The geometric `ChainFrame` already implies the escape form

`Round69.ChainFrame_neigh` transfers the geometric chain frame to the used
graph; the result is exactly the escape chain frame with the escape disjunct
never produced.  Composing it with `strip_chain_escape` shows the loop

    `ChainFrame T w L` + confinement  ==>  `ChainFrameEsc s T w L`
                                       ==>  `ChainFramePure s w L`

i.e. the geometric frame, the escape frame and the pure frame coincide under
forever confinement. -/

/-- **A geometric chain frame, under confinement, is an escape chain frame.**
(The escape disjunct is simply never selected: `ChainFrame_neigh` returns only
the two chain neighbours.) -/
theorem chain_frame_esc_of_chain_frame (s : State) {T : Point → Prop}
    {w : Nat → Point} {L : Nat} (hfr : LangtonsAnt.Round69.ChainFrame T w L)
    (hT : ∀ t, T (run s t).pos) : ChainFrameEsc s T w L := by
  intro k hk hkL q hq
  rcases LangtonsAnt.Round69.ChainFrame_neigh (s := s) hfr hk hkL hT q hq with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **A geometric chain frame, under confinement, is a pure chain frame.** -/
theorem chain_frame_pure_of_chain_frame (s : State) {T : Point → Prop}
    {w : Nat → Point} {L : Nat} (hfr : LangtonsAnt.Round69.ChainFrame T w L)
    (hT : ∀ t, T (run s t).pos) : ChainFramePure s w L :=
  strip_chain_escape s hT (chain_frame_esc_of_chain_frame s hfr hT)

/-! ## 4. The escape disjunct is unreachable on the two frame predicates

Instantiations of `Round70.usedEdge_mem_frame` and of the strip lemmas for the
actual `Fig8` and `Dumbbell` predicates.  These record, concretely, that on a
forever-confined figure-8 / dumbbell *no used edge ever leaves the frame*, and
that the escape disjunct of any degree hypothesis is therefore vacuous. -/

/-- **Both endpoints of a used edge lie in a forever-confined figure-8.** -/
theorem fig8_escape_unreachable (s : State) {w1 : Nat → Point} {L1 : Nat}
    {w2 : Nat → Point} {L2 : Nat}
    (hT : ∀ t, LangtonsAnt.Round69.Fig8 w1 L1 w2 L2 (run s t).pos)
    {x y : Point} (h : usedEdge s x y) :
    LangtonsAnt.Round69.Fig8 w1 L1 w2 L2 x ∧
      LangtonsAnt.Round69.Fig8 w1 L1 w2 L2 y :=
  LangtonsAnt.Round70.usedEdge_mem_frame
    (s := s) (T := LangtonsAnt.Round69.Fig8 w1 L1 w2 L2) hT h

/-- **Both endpoints of a used edge lie in a forever-confined dumbbell.** -/
theorem dumbbell_escape_unreachable (s : State) {wa : Nat → Point} {La : Nat}
    {wb : Nat → Point} {Lb : Nat} {p : Nat → Point} {Lp : Nat}
    (hT : ∀ t, LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp (run s t).pos)
    {x y : Point} (h : usedEdge s x y) :
    LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp x ∧
      LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp y :=
  LangtonsAnt.Round70.usedEdge_mem_frame
    (s := s) (T := LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp) hT h

/-- **A forever-confined figure-8 cycle is a pure chain frame.** -/
theorem fig8_chain_escape_stripped (s : State) {w1 : Nat → Point} {L1 : Nat}
    {w2 : Nat → Point} {L2 : Nat}
    (hfr : LangtonsAnt.Round69.ChainFrame (LangtonsAnt.Round69.Fig8 w1 L1 w2 L2) w1 L1)
    (hT : ∀ t, LangtonsAnt.Round69.Fig8 w1 L1 w2 L2 (run s t).pos) :
    ChainFramePure s w1 L1 :=
  chain_frame_pure_of_chain_frame s hfr hT

/-- **A forever-confined dumbbell arm is a pure chain frame.** -/
theorem dumbbell_chain_escape_stripped (s : State) {wa : Nat → Point} {La : Nat}
    {wb : Nat → Point} {Lb : Nat} {p : Nat → Point} {Lp : Nat}
    (hfr : LangtonsAnt.Round69.ChainFrame
      (LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp) p Lp)
    (hT : ∀ t, LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp (run s t).pos) :
    ChainFramePure s p Lp :=
  chain_frame_pure_of_chain_frame s hfr hT

/-- **The escape disjunct of a degree hypothesis at a figure-8 junction is
unreachable.** -/
theorem fig8_junction_no_escape (s : State) {w1 : Nat → Point} {L1 : Nat}
    {w2 : Nat → Point} {L2 : Nat} {x a b c : Point}
    (hT : ∀ t, LangtonsAnt.Round69.Fig8 w1 L1 w2 L2 (run s t).pos)
    (hdeg : JunctionEsc s (LangtonsAnt.Round69.Fig8 w1 L1 w2 L2) x a b c) :
    JunctionPure s x a b c :=
  strip_junction_escape s hT hdeg

/-- **The escape disjunct of a degree hypothesis at a dumbbell hub is
unreachable.** -/
theorem dumbbell_junction_no_escape (s : State) {wa : Nat → Point} {La : Nat}
    {wb : Nat → Point} {Lb : Nat} {p : Nat → Point} {Lp : Nat} {x a b c : Point}
    (hT : ∀ t, LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp (run s t).pos)
    (hdeg : JunctionEsc s (LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp) x a b c) :
    JunctionPure s x a b c :=
  strip_junction_escape s hT hdeg

/-! ## 5. Tight multiplicity bounds on a forever-confined non-theta core

The escape disjunct being unreachable, Round 69's chain bound
(`chain_mult_le_two_or_back`) is the pure-frame bound for these two types.
The corollaries below record the exact forever-confined signatures.

The first pair is the honest non-theta analogue of the theta `mult = 0`:
`mult (u,v) ≤ 2`, with the reverse-traversal alternative as the *only* surviving
obstruction (which is obligation `R2'`, see the header).  The second pair is the
one-way / no-reentry reading, where that alternative is excluded by hypothesis
and the bound closes to `mult ≤ 2`. -/

/-- **Figure-8, forever confined: chain-arc bound** (`≤ 2`, or two reverse
traversals). -/
theorem fig8_mult_le_two_or_back_of_forever_confined (s : State) {w1 : Nat → Point}
    {L1 : Nat} {w2 : Nat → Point} {L2 : Nat} {i N : Nat}
    (hfr : LangtonsAnt.Round69.ChainFrame (LangtonsAnt.Round69.Fig8 w1 L1 w2 L2) w1 L1)
    (hinj : LangtonsAnt.Round69.ChainInj w1 L1) (hi : 1 ≤ i) (hiL : i + 3 ≤ L1)
    (hT : ∀ t, LangtonsAnt.Round69.Fig8 w1 L1 w2 L2 (run s t).pos) :
    mult s N (w1 i, w1 (i + 1)) ≤ 2 ∨ 2 ≤ mult s N (w1 (i + 1), w1 i) :=
  LangtonsAnt.Round69.fig8_mult_le_two_or_back hfr hinj hi hiL hT

/-- **Dumbbell, forever confined: chain-arc bound** (`≤ 2`, or two reverse
traversals). -/
theorem dumbbell_mult_le_two_or_back_of_forever_confined (s : State)
    {wa : Nat → Point} {La : Nat} {wb : Nat → Point} {Lb : Nat}
    {p : Nat → Point} {Lp : Nat} {i N : Nat}
    (hfr : LangtonsAnt.Round69.ChainFrame
      (LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp) p Lp)
    (hinj : LangtonsAnt.Round69.ChainInj p Lp) (hi : 1 ≤ i) (hiL : i + 3 ≤ Lp)
    (hT : ∀ t, LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp (run s t).pos) :
    mult s N (p i, p (i + 1)) ≤ 2 ∨ 2 ≤ mult s N (p (i + 1), p i) :=
  LangtonsAnt.Round69.dumbbell_mult_le_two_or_back hfr hinj hi hiL hT

/-- **Figure-8, forever confined and no reverse traversal: `mult ≤ 2`.** -/
theorem fig8_mult_le_two_of_forever_confined_no_reenter (s : State) {w1 : Nat → Point}
    {L1 : Nat} {w2 : Nat → Point} {L2 : Nat} {i N : Nat}
    (hfr : LangtonsAnt.Round69.ChainFrame (LangtonsAnt.Round69.Fig8 w1 L1 w2 L2) w1 L1)
    (hinj : LangtonsAnt.Round69.ChainInj w1 L1) (hi : 1 ≤ i) (hiL : i + 3 ≤ L1)
    (hT : ∀ t, LangtonsAnt.Round69.Fig8 w1 L1 w2 L2 (run s t).pos)
    (hback : ∀ t, t < N → arcAt s t ≠ (w1 (i + 1), w1 i)) :
    mult s N (w1 i, w1 (i + 1)) ≤ 2 :=
  LangtonsAnt.Round69.chain_mult_le_two_of_oneway (s := s) hfr hinj hi hiL hT hback

/-- **Dumbbell, forever confined and no reverse traversal: `mult ≤ 2`.** -/
theorem dumbbell_mult_le_two_of_forever_confined_no_reenter (s : State)
    {wa : Nat → Point} {La : Nat} {wb : Nat → Point} {Lb : Nat}
    {p : Nat → Point} {Lp : Nat} {i N : Nat}
    (hfr : LangtonsAnt.Round69.ChainFrame
      (LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp) p Lp)
    (hinj : LangtonsAnt.Round69.ChainInj p Lp) (hi : 1 ≤ i) (hiL : i + 3 ≤ Lp)
    (hT : ∀ t, LangtonsAnt.Round69.Dumbbell wa La wb Lb p Lp (run s t).pos)
    (hback : ∀ t, t < N → arcAt s t ≠ (p (i + 1), p i)) :
    mult s N (p i, p (i + 1)) ≤ 2 :=
  LangtonsAnt.Round69.chain_mult_le_two_of_oneway (s := s) hfr hinj hi hiL hT hback

/-! ## 6. Honest stratification (summary)

Proved above, purely in the kernel, for a forever-confined figure-8 / dumbbell:

* the escape disjunct of every non-theta degree hypothesis is **unreachable**
  (`fig8_escape_unreachable`, `dumbbell_escape_unreachable`, and the three
  strip theorems `strip_chain_escape` / `strip_junction_escape` /
  `chain_frame_pure_of_chain_frame`);
* consequently the used graph is **contained in the frame** (a sub-2-core), and
  Round 69's chain bound applies in its pure form:
  `mult (u,v) ≤ 2 ∨ 2 ≤ mult (v,u)`, closing to `mult ≤ 2` in the no-reentry
  reading.

Unifying the three rank-2 topological types under forever confinement:

  * **theta** (`Round70.mult_eq_zero_of_theta_forever_confined`): `mult = 0` --
    the chord `(u,v)` is the third branch left out of `Theta`, and the stripped
    frame is *empty* for it;
  * **figure-8** / **dumbbell** (this file): `mult ≤ 2` modulo the reverse
    traversal -- there is no chord, so `mult = 0` has no target arc, and the
    surviving obstruction is exactly the reverse-transit alternative.

What is **not** proved, and not claimed: the unconditional `mult ≤ 2` for the
figure-8 / dumbbell (obligation `R2'` of Round 69).  The reverse-traversal
alternative is the only thing left, and closing it needs the global escape
analysis -- straight cells (Round 70's local half) plus the closed-cycle parity
argument -- not another corridor lemma.  The theorems above are the precise
local half in the form that global argument consumes.
-/

end LangtonsAnt.Round71

/-! ## Axiom audit

The new escape-stripping declarations are `Classical.choice`-free.  The four
multiplicity corollaries inherit the Round-62 baseline `Classical.choice`
through `Round69.chain_mult_le_two_or_back` /
`Round69.chain_mult_le_two_of_oneway` (see the module header). -/

#print axioms LangtonsAnt.Round71.strip_chain_escape
#print axioms LangtonsAnt.Round71.strip_junction_escape
#print axioms LangtonsAnt.Round71.chain_frame_esc_of_chain_frame
#print axioms LangtonsAnt.Round71.chain_frame_pure_of_chain_frame
#print axioms LangtonsAnt.Round71.fig8_escape_unreachable
#print axioms LangtonsAnt.Round71.dumbbell_escape_unreachable
#print axioms LangtonsAnt.Round71.fig8_chain_escape_stripped
#print axioms LangtonsAnt.Round71.dumbbell_chain_escape_stripped
#print axioms LangtonsAnt.Round71.fig8_junction_no_escape
#print axioms LangtonsAnt.Round71.dumbbell_junction_no_escape
#print axioms LangtonsAnt.Round71.fig8_mult_le_two_or_back_of_forever_confined
#print axioms LangtonsAnt.Round71.dumbbell_mult_le_two_or_back_of_forever_confined
#print axioms LangtonsAnt.Round71.fig8_mult_le_two_of_forever_confined_no_reenter
#print axioms LangtonsAnt.Round71.dumbbell_mult_le_two_of_forever_confined_no_reenter

/-
  Round68Chord.lean -- Round 68 kernel contribution (track C).

  ## Question

  Round 67 (`Round67.mult_le_three_of_theta_escape`) proves that on a theta
  frame with a one-way door the chord arc `(u,v)` is traversed at most three
  times, and `p67_witnesses.json` records 8 real runs that attain
  `chord_mult = 3`.  Every one of them leaves the theta on the step right after
  the third traversal.  This round isolates **which real-ant consistency
  constraint** forces that departure, and kernels it.

  ## The three candidates, and which one is the separator

  Three *a priori* candidates were tested (`r68_chord_probe.py`):

  (A) **colour-flip parity** -- a cell visited twice with no intermediate visit
      shows opposite colours (`colour_flip_parity` below, the Round-62
      `board_ne_of_no_revisit`).

  (B) **axis-parity** -- `LangtonsAnt.axisParity` is conserved
      (`LangtonsAnt.axisParity_run`).  A conserved quantity is satisfied by
      *every* trajectory, so it can never forbid a step -- in particular not the
      escaping step.  It is therefore **vacuous** as a separator.  (Checked, not
      assumed: the probe records `axisParity` constant on all 8 witnesses.)

  (C) **demand-bit interlacing** -- a *fixed directed corridor* `p -> z -> q`
      demands a fixed colour bit at `z` on every transit: with the entry
      direction fixed, `turn` is a bijection from the two colours onto the two
      perpendicular exits, so exactly one of them exits towards `q`
      (`corridor_rigid` below).  (A) says the bit *alternates* between visits of
      `z`.  Hence a **second** transit of the same corridor, with no
      intermediate visit of `z`, cannot leave towards `q` again -- and if the
      only cells of the frame available from `z` are `p` and `q`, it must leave
      the frame (`second_transit_leaves`).

  **Verdict: (C) is the separator; (A) is the ingredient that makes it work;
  (B) separates nothing.**

  ## Why chord-3 lands exactly in the separated configuration

  The 8 witnesses (and the exhaustive scan of their shapes) all have the same
  anatomy.  Write `t` for the branch point the chord lands on and `z_A`, `z_B`
  for the first cells of the two non-chord branches at `t`:

  ```
  traversal 1 of the chord s -> t  : exit from t into z_A   (gap 1: branch A to s)
  traversal 2 of the chord s -> t  : exit from t into z_B   (gap 2: branch B to s)
  traversal 3 of the chord s -> t  : exit from t into z_A   <-- z_A again
  ```

  The third exit is the same directed corridor `t -> z_A` as the first one, and
  `z_A` has not been revisited in between (branch A is a simple chain and branch
  B is disjoint from it).  `second_transit_leaves` then says the third exit must
  leave the frame.  `three_landings_two_share_exit` supplies the pigeonhole step
  (`k` landings at `t` leave through `k` exits, only two of which are branch
  cells, so two exits coincide).

  ## What is proved here (all kernel; no `sorry`, no `axiom`, no
  ## `native_decide`, no Mathlib; the only import is `LangtonsAnt`)

  | theorem | content |
  | :--- | :--- |
  | `moveDir`, `usedEdge`, `step_usedEdge` | local re-declarations, so the module's trust base is `LangtonsAnt` alone |
  | `move_inj` | `move p` is injective in the direction |
  | `turn_color_inj`, `turn_horizontal_ne` | at a fixed entry direction `turn` is injective in the colour, and always swaps the axis |
  | `board_eq_of_no_visit`, `colour_flip_parity` | (A): the colour bit flips between consecutive visits |
  | `no_reverse` | the ant never returns to the cell it just left |
  | `corridor_rigid` | (C) core: the same corridor `p -> z -> q` cannot be transited twice with different colour bits at `z` |
  | **`second_transit_leaves`** | **the separating obstruction**: a second transit of `t -> z` (with the first exit `z'`) forces the second exit out of the frame |
  | `branch_reentry_leaves` | the same, phrased on a degree-two chain `w` (the theta branch formalism of Rounds 66/67) |
  | `chord3_pattern_leaves` | the explicit 11-position chord-3 pattern of the 8 witnesses; its 12th position is outside the frame |
  | `three_landings_two_share_exit` | pigeonhole: three landings at a branch point, whose only other frame-neighbours are `z1`, `z2`, give two equal exits |

  ## Next obligation (not proved here)

  Compose `second_transit_leaves` (or `chord3_pattern_leaves`) with Round 67's
  gap machinery (`Round67.gap_route_theta`, `two_gaps_same_branch_false_escape`,
  `alternating_branch_false_escape`) to get

  ```
  (confined theta run, i.e. `honeway` holds because `T` always holds)
      =>  mult s N (u,v) <= 2
  ```

  i.e. Round 67's bound `3` is attained **only** by escaping runs, and a genuine
  `r(used) = 2` theta *tail* (which never escapes) pays `mult <= 2`.  The gap
  that is left is bookkeeping, not mathematics: `gap_route_theta` already
  delivers "the return between two chord traversals is one whole branch", which
  is exactly the shape in which `second_transit_leaves` applies.  The
  unproved graph-theoretic bridge is still (R1) of 67.6 (`r(used) = 2` =>
  one-way door / theta 2-core).
-/
import LangtonsAnt

namespace LangtonsAnt.Round68

open LangtonsAnt

/-! ## 0. Local vocabulary (self-contained; trust base = `LangtonsAnt` only) -/

/-- The direction of the step taken at time `n`. -/
def moveDir (s : State) (n : Nat) : Direction :=
  turn ((run s n).board (run s n).pos) ((run s n).dir)

/-- The position after the step is the old position moved in `moveDir`. -/
theorem pos_succ_moveDir (s : State) (n : Nat) :
    (run s (n + 1)).pos = move (run s n).pos (moveDir s n) := rfl

/-- The heading after the step is the direction just taken. -/
theorem dir_succ_moveDir (s : State) (n : Nat) :
    (run s (n + 1)).dir = moveDir s n := rfl

/-- Undirected edge traced somewhere by the trajectory. -/
def usedEdge (s : State) (x y : Point) : Prop :=
  (∃ n, x = (run s n).pos ∧ y = (run s (n + 1)).pos) ∨
    (∃ n, y = (run s n).pos ∧ x = (run s (n + 1)).pos)

/-- Every step of a trajectory is an edge of its used graph. -/
theorem step_usedEdge (s : State) (n : Nat) :
    usedEdge s ((run s n).pos) ((run s (n + 1)).pos) :=
  Or.inl ⟨n, rfl, rfl⟩

/-! ## 1. The rule: injectivity in the direction and in the colour -/

/-- At a fixed cell, `move` is injective in the direction. -/
theorem move_inj (p : Point) {d₁ d₂ : Direction} (h : move p d₁ = move p d₂) :
    d₁ = d₂ := by
  cases d₁ <;> cases d₂ <;> simp_all [move] <;> omega

/-- At a fixed entry direction, `turn` is injective in the colour bit.  This is
the whole content of "the demanded bit is well defined": exactly one colour
turns towards each of the two perpendicular exits. -/
theorem turn_color_inj {c₁ c₂ : Bool} {d : Direction}
    (h : turn c₁ d = turn c₂ d) : c₁ = c₂ := by
  cases d <;> cases c₁ <;> cases c₂ <;>
    simp_all [turn, Direction.left, Direction.right]

/-- A right/left turn always swaps the axis. -/
theorem turn_horizontal_ne (c : Bool) (d : Direction) :
    (turn c d).horizontal ≠ d.horizontal := by
  cases d <;> cases c <;>
    simp [turn, Direction.left, Direction.right, Direction.horizontal]

/-- Two grid steps in opposite directions have the same axis. -/
theorem move_opposite_horizontal {a b : Point} {d e : Direction}
    (h1 : move a d = b) (h2 : move b e = a) :
    d.horizontal = e.horizontal := by
  obtain ⟨x, y⟩ := a
  cases h1
  cases d <;> cases e <;> simp [move, Direction.horizontal] at h2 ⊢ <;> omega

/-! ## 2. (A) Colour-flip parity

The colour of a cell is unchanged while the cell is not visited, and flips at
each visit.  Hence two consecutive visits see opposite bits. -/

/-- If a cell is not visited during `[n, m)`, its colour is unchanged. -/
theorem board_eq_of_no_visit (s : State) {n m : Nat} (hnm : n ≤ m) {q : Point}
    (hno : ∀ j, n ≤ j → j < m → (run s j).pos ≠ q) :
    (run s m).board q = (run s n).board q := by
  induction m with
  | zero =>
      have hn0 : n = 0 := by omega
      subst n
      rfl
  | succ m ih =>
      by_cases hnm' : n ≤ m
      · have hprev : (run s m).board q = (run s n).board q :=
          ih hnm' (fun j hj hlt => hno j hj (by omega))
        have hneq : (run s m).pos ≠ q := hno m (by omega) (by omega)
        have hstep : (run s (m + 1)).board q = (run s m).board q := by
          rw [run_succ]
          change flip (run s m).board ((run s m).pos) q = (run s m).board q
          simp [flip, Ne.symm hneq]
        rw [hstep, hprev]
      · have hnm_eq : n = m + 1 := by omega
        subst n
        rfl

/-- **(A) colour-flip parity.**  Between two consecutive visits of `q` the
colour bit of `q` flips exactly once. -/
theorem colour_flip_parity (s : State) {n m : Nat} (hnm : n < m) {q : Point}
    (hpn : (run s n).pos = q)
    (hno : ∀ j, n < j → j < m → (run s j).pos ≠ q) :
    (run s m).board q ≠ (run s n).board q := by
  have hsucc : (run s (n + 1)).board q = !((run s n).board q) := by
    rw [run_succ]
    simp [step, flip, hpn]
  have hmid : (run s m).board q = (run s (n + 1)).board q := by
    apply board_eq_of_no_visit (s := s) (n := n + 1) (m := m) (q := q) (by omega)
    intro j hj hlt
    exact hno j (by omega) hlt
  rw [hmid, hsucc]
  cases (run s n).board q <;> simp

/-! ## 3. No reversal -/

/-- The ant never returns to the cell it just left. -/
theorem no_reverse (s : State) (n : Nat) :
    (run s (n + 2)).pos ≠ (run s n).pos := by
  intro h
  have hin : move (run s n).pos (moveDir s n) = (run s (n + 1)).pos :=
    (pos_succ_moveDir s n).symm
  have hout : move (run s (n + 1)).pos (moveDir s (n + 1)) = (run s n).pos := by
    have hstep := pos_succ_moveDir s (n + 1)
    have h2 : (run s ((n + 1) + 1)).pos = (run s n).pos := by
      rw [show (n + 1) + 1 = n + 2 by omega]
      exact h
    rw [← hstep, h2]
  have haxis : (moveDir s n).horizontal = (moveDir s (n + 1)).horizontal :=
    move_opposite_horizontal hin hout
  have hdir : (run s (n + 1)).dir = moveDir s n := dir_succ_moveDir s n
  have hturn : (moveDir s (n + 1)).horizontal ≠
      (run s (n + 1)).dir.horizontal := by
    simpa [moveDir] using
      turn_horizontal_ne ((run s (n + 1)).board ((run s (n + 1)).pos))
        ((run s (n + 1)).dir)
  exact hturn (by rw [hdir]; exact haxis.symm)

/-! ## 4. (C) Demand-bit interlacing: corridor rigidity

A corridor is a pair of steps `p -> z -> q`.  Its two transits enter `z` along
the same direction (the two cells determine the direction) and leave along the
same direction, so the turns performed at `z` agree; `turn` is injective in the
colour, so the colour bits at `z` agree.  A different bit therefore forbids the
second transit. -/

/-- The turn performed at time `τ`, with the cell made explicit. -/
theorem moveDir_at (s : State) (τ : Nat) {z : Point} (hz : (run s τ).pos = z) :
    moveDir s τ = turn ((run s τ).board z) ((run s τ).dir) := by
  unfold moveDir
  rw [hz]

/-- **(C) corridor rigidity.**  The same corridor `p -> z -> q` cannot be
transited twice with *different* colour bits at `z`.

This is the "demand" half of demand-bit interlacing: the corridor demands the
bit, and there is exactly one bit that satisfies it. -/
theorem corridor_rigid (s : State) {p z q : Point} {a b : Nat}
    (ha0 : (run s a).pos = p) (ha1 : (run s (a + 1)).pos = z)
    (ha2 : (run s (a + 2)).pos = q)
    (hb0 : (run s b).pos = p) (hb1 : (run s (b + 1)).pos = z)
    (hb2 : (run s (b + 2)).pos = q)
    (hcolor : (run s (a + 1)).board z ≠ (run s (b + 1)).board z) : False := by
  have hin : ∀ {n : Nat} {r w : Point}, (run s n).pos = r → (run s (n + 1)).pos = w →
      move r (moveDir s n) = w := by
    intro n r w hr hw
    rw [← hr, ← hw]
    exact (pos_succ_moveDir s n).symm
  have hentry : moveDir s a = moveDir s b :=
    move_inj p ((hin ha0 ha1).trans (hin hb0 hb1).symm)
  have hexit : moveDir s (a + 1) = moveDir s (b + 1) :=
    move_inj z ((hin ha1 ha2).trans (hin hb1 hb2).symm)
  have hdir : (run s (a + 1)).dir = (run s (b + 1)).dir := by
    rw [dir_succ_moveDir s a, dir_succ_moveDir s b, hentry]
  have hturn : turn ((run s (a + 1)).board z) ((run s (a + 1)).dir) =
      turn ((run s (b + 1)).board z) ((run s (b + 1)).dir) := by
    rw [← moveDir_at s (a + 1) ha1, ← moveDir_at s (b + 1) hb1, hexit]
  rw [hdir] at hturn
  exact hcolor (turn_color_inj hturn)

/-! ## 5. The separating obstruction -/

/-- **The separating obstruction (Round 68).**

Let `z` be a frame cell whose only frame neighbours are `p` and `z'`
(`hneigh`; the third disjunct is the *escape* option, exactly as in Round 67's
`hdeg_*`/`hchain_*`).  Suppose the directed corridor `p -> z` is entered twice,
at times `a` and `b`, with no visit of `z` in between, and suppose the first
transit leaves towards `z'`.  Then the **second** transit leaves the frame:

    ¬ T ((run s (b + 2)).pos)

Proof: (i) the second exit is an edge of `z`, hence `p`, `z'` or outside `T`;
(ii) `p` is impossible because the ant never reverses (`no_reverse`);
(iii) `z'` is impossible because the corridor `p -> z -> z'` would have been
transited twice with different colour bits at `z` (`colour_flip_parity`), which
`corridor_rigid` forbids.  So the exit is outside `T`.

This is the positive (constructive) form of `Round67.no_reenter_branch_cell`,
which only records the contradiction `False` under the extra hypothesis that
both exits stay inside the frame.  The extra content here is that the escape
cell is *identified* and that the reason is exactly the interlaced demand bit. -/
theorem second_transit_leaves (s : State) {T : Point → Prop} {p z z' : Point}
    {a b : Nat}
    (hab : a < b)
    (ha0 : (run s a).pos = p) (ha1 : (run s (a + 1)).pos = z)
    (ha2 : (run s (a + 2)).pos = z')
    (hb0 : (run s b).pos = p) (hb1 : (run s (b + 1)).pos = z)
    (hneigh : ∀ q, usedEdge s z q → q = p ∨ q = z' ∨ ¬ T q)
    (hno : ∀ j, a + 1 < j → j < b + 1 → (run s j).pos ≠ z) :
    ¬ T ((run s (b + 2)).pos) := by
  intro hT
  have hedge : usedEdge s z ((run s (b + 2)).pos) := by
    have h := step_usedEdge s (b + 1)
    rw [hb1] at h
    exact h
  rcases hneigh _ hedge with h | h | h
  · exact no_reverse s b (h.trans hb0.symm)
  · refine corridor_rigid s ha0 ha1 ha2 hb0 hb1 h ?_
    exact (colour_flip_parity s (n := a + 1) (m := b + 1) (q := z)
      (by omega) ha1 hno).symm
  · exact h hT

/-! ## 6. The theta-branch formalism of Rounds 66/67

`Round66`/`Round67` write a branch as a chain `w` with a degree-condition
`hchain`.  This is the form the separating theorem takes there: the cell `z` is
`w 1`, the demanded target is `w 2`, the entry source is `w 0`. -/

/-- **The separating obstruction on a degree-two chain.**  If the chain cell
`w 1` is entered from `w 0` twice (with no intermediate visit of `w 1`), and the
first transit leaves towards `w 2`, then the second transit leaves the frame. -/
theorem branch_reentry_leaves (s : State) {T : Point → Prop} {w : Nat → Point}
    {L : Nat} {a b : Nat}
    (hchain : ∀ j, 1 ≤ j → j ≤ L →
      ∀ q, usedEdge s (w j) q → q = w (j - 1) ∨ q = w (j + 1) ∨ ¬ T q)
    (hL : 2 ≤ L)
    (hab : a < b)
    (ha0 : (run s a).pos = w 0) (ha1 : (run s (a + 1)).pos = w 1)
    (ha2 : (run s (a + 2)).pos = w 2)
    (hb0 : (run s b).pos = w 0) (hb1 : (run s (b + 1)).pos = w 1)
    (hno : ∀ j, a + 1 < j → j < b + 1 → (run s j).pos ≠ w 1) :
    ¬ T ((run s (b + 2)).pos) :=
  second_transit_leaves s (T := T) (p := w 0) (z := w 1) (z' := w 2) hab
    ha0 ha1 ha2 hb0 hb1
    (fun q hq => by
      have h := hchain 1 (by omega) (by omega) q hq
      simpa using h)
    hno

/-! ## 7. The chord-3 pattern of the eight witnesses

The probe (`r68_chord_anatomy.json`) shows that all 8 witnesses have the same
11-position prefix, with the chord traversed three times in the same direction:

```
 v, u, z, z', v, u, y, y', v, u, z
```

i.e. chord, branch A, chord, branch B, chord, branch A again.  The 12th position
is outside the theta.  The next theorem states that this is forced. -/

set_option linter.unusedVariables false in
/-- **Chord-3 forces the escape.**  If the trajectory realises the 11-position
chord-3 pattern and `z` is not revisited between the two transits of `u -> z`,
and `z`'s only frame neighbours are `u` and `z'`, then the 12th position is
outside the frame.

(The hypotheses `h0`, `h4`--`h8` record the *full* pattern -- the chord at
`n`, `n+4`, `n+8` and the second branch `y`, `y'` -- and are not needed for the
contradiction, which only uses the two entries into `z`.  They are kept so the
statement can be matched verbatim against the probe output.) -/
theorem chord3_pattern_leaves (s : State) {T : Point → Prop}
    {v u z z' y y' : Point} {n : Nat}
    (h0 : (run s n).pos = v)
    (h1 : (run s (n + 1)).pos = u)
    (h2 : (run s (n + 2)).pos = z)
    (h3 : (run s (n + 3)).pos = z')
    (h4 : (run s (n + 4)).pos = v)
    (h5 : (run s (n + 5)).pos = u)
    (h6 : (run s (n + 6)).pos = y)
    (h7 : (run s (n + 7)).pos = y')
    (h8 : (run s (n + 8)).pos = v)
    (h9 : (run s (n + 9)).pos = u)
    (h10 : (run s (n + 10)).pos = z)
    (hneigh : ∀ q, usedEdge s z q → q = u ∨ q = z' ∨ ¬ T q)
    (hno : ∀ j, n + 3 ≤ j → j ≤ n + 9 → (run s j).pos ≠ z) :
    ¬ T ((run s (n + 11)).pos) := by
  have h := second_transit_leaves s (T := T) (p := u) (z := z) (z' := z')
    (a := n + 1) (b := n + 9) (by omega)
    h1
    (by rw [show n + 1 + 1 = n + 2 by omega]; exact h2)
    (by rw [show n + 1 + 2 = n + 3 by omega]; exact h3)
    h9
    (by rw [show n + 9 + 1 = n + 10 by omega]; exact h10)
    hneigh
    (fun j hj1 hj2 => hno j (by omega) (by omega))
  rw [show n + 11 = n + 9 + 2 by omega]
  exact h

/-! ## 8. Pigeonhole: three landings, two branch cells

The last ingredient of the separation: a branch point `t` whose frame
neighbours are the chord source `src` and the two branch first cells `z1`, `z2`
can only be exited towards `z1` or `z2` (never back to `src`, by `no_reverse`).
Three landings therefore produce three exits with only two possible values, so
two of them coincide -- i.e. some branch first cell is entered from `t` twice. -/

/-- **Pigeonhole.**  Three landings at `t`, all exits inside `T`, force two of
the exits to coincide. -/
theorem three_landings_two_share_exit (s : State) {T : Point → Prop}
    {src t z1 z2 : Point} {n1 n2 n3 : Nat}
    (hdeg : ∀ q, usedEdge s t q → q = src ∨ q = z1 ∨ q = z2 ∨ ¬ T q)
    (hs1 : (run s n1).pos = src) (ht1 : (run s (n1 + 1)).pos = t)
    (hs2 : (run s n2).pos = src) (ht2 : (run s (n2 + 1)).pos = t)
    (hs3 : (run s n3).pos = src) (ht3 : (run s (n3 + 1)).pos = t)
    (hT1 : T ((run s (n1 + 2)).pos))
    (hT2 : T ((run s (n2 + 2)).pos))
    (hT3 : T ((run s (n3 + 2)).pos)) :
    (run s (n1 + 2)).pos = (run s (n2 + 2)).pos ∨
      (run s (n1 + 2)).pos = (run s (n3 + 2)).pos ∨
      (run s (n2 + 2)).pos = (run s (n3 + 2)).pos := by
  have e : ∀ {n : Nat}, (run s n).pos = src → (run s (n + 1)).pos = t →
      T ((run s (n + 2)).pos) →
      (run s (n + 2)).pos = z1 ∨ (run s (n + 2)).pos = z2 := by
    intro n hn ht hT
    have hedge : usedEdge s t ((run s (n + 2)).pos) := by
      have h := step_usedEdge s (n + 1)
      rw [ht] at h
      exact h
    rcases hdeg _ hedge with h | h | h | h
    · exact absurd (h.trans hn.symm) (no_reverse s n)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hT h
  rcases e hs1 ht1 hT1 with h1 | h1 <;>
    rcases e hs2 ht2 hT2 with h2 | h2 <;>
    rcases e hs3 ht3 hT3 with h3 | h3 <;>
    first
      | exact Or.inl (h1.trans h2.symm)
      | exact Or.inr (Or.inl (h1.trans h3.symm))
      | exact Or.inr (Or.inr (h2.trans h3.symm))

end LangtonsAnt.Round68

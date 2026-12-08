/-
  Front B' / Round 66.  Self-contained Lean 4 *kernel* certificate for the
  primitive 44-event witness of Round 65 (m = 2 fibre of the Round 63 port
  tables), which until now existed only as a Python trajectory certificate.

  No `sorry`, no `axiom`, no `native_decide`, no Mathlib.  Every finite check is
  `decide +kernel`, i.e. discharged by the Lean kernel evaluator, so the trust
  base is the Lean kernel plus the three standard axioms reported by
  `#print axioms` (`propext`, `Classical.choice`, `Quot.sound`).

  1. `words` is the Round 63 table (7 depths x 2 lanes) and `outp` / `inp` are
     the Round 63 port encodings, in port units.
  2. `succOf` *computes* the Round 63 successor of a port event from the word
     data: k-th outgoing port, transport by the port delta, lane voltage split,
     inbound rank by occurrence count.  It is a function, and the certificate
     checks that the stored trajectory is its graph.
  3. The stored 44-state trajectory is `succOf`-consistent at *every* natural
     time, consists of 44 pairwise distinct events, covers all 44 events of the
     table, and is periodic with period 44 and winding number 1 (lifted x grows
     by exactly 2 = m * 1 per period).  Hence the whole table's successor is a
     single 44-cycle with voltage one.
  4. The witness is primitive in the exact Round 65 sense (`x -> x+1` is not a
     symmetry of the table).
  5. Return structure: 30 consecutive-`tau` return pairs, 14 of them not
     rank-increasing, 8 of those `tau`-inverting, and none of them depth-strict.
     So "strict first returns satisfy rank + 1" does not force a `tau`-monotone
     rank layout - which is the mathematical point of the witness.
-/
import Lean.Elab.Tactic.Omega

namespace BP66Witness44

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! ## 1. The Round 63 port table at m = 2 -/

/-- `words[d][x]` is the binary word of depth `d`, lane `x` (m = 2 lanes). -/
def words : List (List (List Nat)) :=
  [[[0], [0]],
   [[0,0,1,0], [1,0,0,0]],
   [[0,0,1,1,1], [1,0,1,1,0]],
   [[1,1,0], [1,1,0]],
   [[0,0,0,1], [0,0,0,1]],
   [[1,1,0,1], [1,1,0,1]],
   [[1], [1]]]

/-- Number of depths, number of lanes, fundamental period. -/
def nD : Nat := 7
def nX : Nat := 2
def per : Nat := 44

/-- The word of cell `(d,x)`; total via defaults. -/
def word (d x : Nat) : List Nat := (words.getD d []).getD x []

/-- The `k`-th bit of cell `(d,x)`; total via defaults. -/
def wbit (d x k : Nat) : Nat := (word d x).getD k 0

/-- Outgoing port of rank `k`: `d%2 + 2 * (bit ^ (k%2) ^ (1-d%2))`; all three
summands are `0/1`, so `% 2` on the `Nat` sum is exclusive or. -/
def outp (d x k : Nat) : Nat := d % 2 + 2 * ((wbit d x k + k + 1 - d % 2) % 2)

/-- Incoming port of rank `k`: `1-d%2 + 2 * bit`. -/
def inp (d x k : Nat) : Nat := 1 - d % 2 + 2 * wbit d x k

/-- Port deltas in Round 63 order `(-1,0), (-1,1), (1,0), (1,-1)`. -/
def dDep : List Int := [-1, -1, 1, 1]
def dLane : List Int := [0, 1, 0, -1]

/-- How many ranks `< k` carry outgoing port `q`. -/
def occ (d x k q : Nat) : Nat := ((List.range k).filter (fun j => outp d x j == q)).length

/-- Inbound ranks of `(d,x)` whose incoming port is `q`. -/
def inRanks (d x q : Nat) : List Nat :=
  (List.range (word d x).length).filter (fun j => inp d x j == q)

/-- The Round 63 successor of port event `(d,x,k)`: target event and the lane
voltage of the transport (`v` counts lane wraps). -/
def succOf (d x k : Nat) : Option (Nat × Nat × Nat × Int) :=
  let q := outp d x k
  let d' : Int := (d : Int) + (dDep.getD q 0)
  let x' : Int := (x : Int) + (dLane.getD q 0)
  let v : Int := x' / 2
  let lane' : Nat := (x' - 2 * v).toNat
  match (inRanks d'.toNat lane' q)[occ d x k q]? with
  | some j => some (d'.toNat, lane', j, v)
  | none => none

/-! ## 2. The stored trajectory (one fundamental period) -/

/-- Cycle order, one entry per event: `(depth, rank, lane, lane voltage)`. -/
def trace : List (Nat × Nat × Nat × Int) :=
  [(0,0,0,0), (1,2,0,0), (2,2,1,-1), (1,3,1,-1),
   (2,4,0,-1), (1,3,0,-1), (2,3,1,-2), (3,0,1,-2),
   (4,3,0,-2), (5,3,0,-2), (4,2,1,-2), (5,1,1,-2),
   (4,0,0,-1), (5,0,0,-1), (6,0,1,-2), (5,2,1,-2),
   (4,1,0,-1), (3,2,0,-1), (2,4,1,-1), (3,1,1,-1),
   (2,0,0,0), (3,0,0,0), (4,3,1,-1), (5,3,1,-1),
   (4,2,0,0), (5,1,0,0), (4,0,1,0), (5,0,1,0),
   (6,0,0,0), (5,2,0,0), (4,1,1,0), (3,2,1,0),
   (2,1,0,1), (1,0,0,1), (0,0,1,1), (1,0,1,1),
   (2,2,0,1), (1,1,0,1), (2,0,1,0), (1,1,1,0),
   (2,3,0,0), (3,1,0,0), (2,1,1,0), (1,2,1,0)]

/-- Cycle index and period count of a natural time. -/
def cyc (t : Nat) : Nat := t % per
def lvl (t : Nat) : Nat := t / per

/-- The trace entry of time `t`. -/
def entry (t : Nat) : Nat × Nat × Nat × Int := trace.getD (cyc t) (0, 0, 0, 0)

/-- Depth, rank, lane at time `t`. -/
def dep (t : Nat) : Nat := (entry t).1
def rnk (t : Nat) : Nat := (entry t).2.1
def lane (t : Nat) : Nat := (entry t).2.2.1

/-- Lifted horizontal coordinate: lane plus twice the accumulated voltage. -/
def xpos (t : Nat) : Int := (lane t : Int) + 2 * ((entry t).2.2.2 + (lvl t : Int))

/-- The port event occupied at time `t`. -/
def state (t : Nat) : Nat × Nat × Nat := (dep t, lane t, rnk t)

/-! ## 3. Successor fidelity along the whole trajectory -/

/-- One transport step is correct: the computed successor is the next trace entry
and the lifted coordinate advances by the transported lane voltage. -/
def stepOk (t : Nat) : Bool :=
  match succOf (dep t) (lane t) (rnk t) with
  | none => false
  | some p =>
      p.1 == dep (t + 1) && p.2.1 == lane (t + 1) && p.2.2.1 == rnk (t + 1) &&
      (xpos (t + 1) - xpos t) == ((lane (t + 1) : Int) - (lane t : Int) + 2 * p.2.2.2)

/-- Finite kernel check over one period. -/
theorem step_check : (List.range per).all stepOk = true := by decide +kernel

theorem dep_add (t : Nat) : dep (t + per) = dep t := by simp [dep, entry, cyc]

theorem rnk_add (t : Nat) : rnk (t + per) = rnk t := by simp [rnk, entry, cyc]

theorem lane_add (t : Nat) : lane (t + per) = lane t := by simp [lane, entry, cyc]

theorem lvl_add (t : Nat) : lvl (t + per) = lvl t + 1 := by
  simp only [lvl, per]
  omega

theorem xpos_add (t : Nat) : xpos (t + per) = xpos t + 2 := by
  have hc : cyc (t + per) = cyc t := by simp [cyc]
  simp only [xpos, entry, lane, hc, lvl_add]
  push_cast
  omega

theorem stepOk_add (t : Nat) : stepOk (t + per) = stepOk t := by
  have harc : xpos ((t + 1) + per) - xpos (t + per) = xpos (t + 1) - xpos t := by
    rw [xpos_add (t + 1), xpos_add t]
    omega
  have hidx : (t + per) + 1 = (t + 1) + per := by rw [Nat.add_right_comm]
  simp only [stepOk, hidx, dep_add, lane_add, rnk_add, harc]

/-- Successor fidelity at *every* natural time, by period reduction. -/
theorem step_all (t : Nat) : stepOk t = true := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < per
    · exact List.all_eq_true.mp step_check t (List.mem_range.mpr ht)
    · have hper : 0 < per := by decide
      have hprev : stepOk (t - per) = true := ih (t - per) (by omega)
      have he : t - per + per = t := by omega
      rw [← he, stepOk_add]
      exact hprev

/-- Pointwise form: at every time the table successor carries the trace state to
the next trace state, with the transported lane voltage. -/
theorem trajectory (t : Nat) :
    ∃ v : Int, succOf (dep t) (lane t) (rnk t) = some (dep (t + 1), lane (t + 1), rnk (t + 1), v)
      ∧ xpos (t + 1) - xpos t = (lane (t + 1) : Int) - (lane t : Int) + 2 * v := by
  have h := step_all t
  simp only [stepOk] at h
  cases hs : succOf (dep t) (lane t) (rnk t) with
  | none =>
    rw [hs] at h
    exact absurd h Bool.false_ne_true
  | some p =>
    obtain ⟨d', x', j, v⟩ := p
    rw [hs] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨v, by rw [h1, h2, h3], h4⟩

/-! ## 4. Periodicity and winding number -/

theorem period_state (t : Nat) : state (t + per) = state t := by
  simp [state, dep_add, lane_add, rnk_add]

theorem period_point (t : Nat) :
    dep (t + per) = dep t ∧ lane (t + per) = lane t ∧ rnk (t + per) = rnk t ∧
      xpos (t + per) = xpos t + 2 :=
  ⟨dep_add t, lane_add t, rnk_add t, xpos_add t⟩

/-- Winding number one: one period lifts the horizontal coordinate by `m = 2`,
i.e. by `m * 1`. -/
theorem winding_one : xpos per - xpos 0 = 2 := by decide +kernel

theorem winding_one_all (t : Nat) : xpos (t + per) - xpos t = 2 := by
  rw [xpos_add]
  omega

/-! ## 5. The 44 events: totality, distinctness, single-cycle coverage -/

/-- All port events of the table, read off the word data. -/
def nodes : List (Nat × Nat × Nat) :=
  (List.range nD).flatMap fun d =>
    (List.range nX).flatMap fun x =>
      (List.range (word d x).length).map fun k => (d, x, k)

theorem nodes_length : nodes.length = 44 := by decide +kernel

theorem nodes_nodup : nodes.Nodup := by decide +kernel

/-- The successor is defined on every event of the table. -/
theorem succ_total : nodes.all (fun u => (succOf u.1 u.2.1 u.2.2).isSome) = true := by
  decide +kernel

/-- The successor is injective on the event set (44 events, 44 distinct images):
it is a permutation of the 44 events. -/
theorem succ_images_nodup :
    (nodes.map fun u => ((succOf u.1 u.2.1 u.2.2).map fun p => (p.1, p.2.1, p.2.2.1))).Nodup := by
  decide +kernel

theorem orbit_nodup : ((List.range per).map state).Nodup := by decide +kernel

/-- Every event of the table is hit by the stored trajectory. -/
theorem orbit_covers :
    nodes.all (fun u => (List.range per).any (fun t => state t == u)) = true := by
  decide +kernel

/-- The trajectory stays inside the event set. -/
theorem orbit_in_nodes :
    (List.range per).all (fun t => nodes.any (fun u => u == state t)) = true := by
  decide +kernel

theorem covers {u : Nat × Nat × Nat} (hu : u ∈ nodes) : ∃ t, t < per ∧ state t = u := by
  have h := List.all_eq_true.mp orbit_covers u hu
  obtain ⟨t, ht, hb⟩ := List.any_eq_true.mp h
  exact ⟨t, List.mem_range.mp ht, beq_iff_eq.mp hb⟩

theorem state_mem_nodes {t : Nat} (ht : t < per) : state t ∈ nodes := by
  have h := List.all_eq_true.mp orbit_in_nodes t (List.mem_range.mpr ht)
  obtain ⟨u, hu, hb⟩ := List.any_eq_true.mp h
  have hb' : u = state t := beq_iff_eq.mp hb
  rw [← hb']
  exact hu

/-- The trajectory image is exactly the event set. -/
theorem orbit_eq_nodes {u : Nat × Nat × Nat} : u ∈ (List.range per).map state ↔ u ∈ nodes := by
  constructor
  · intro hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact state_mem_nodes (List.mem_range.mp ht)
  · intro hu
    obtain ⟨t, ht, rfl⟩ := covers hu
    exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩

theorem state_distinct :
    (List.range per).all
      (fun s => (List.range per).all (fun t => (state s == state t) == (s == t))) = true := by
  decide +kernel

/-- Distinct times in one period occupy distinct events. -/
theorem state_inj {s t : Nat} (hs : s < per) (ht : t < per) (h : state s = state t) : s = t := by
  have hck := List.all_eq_true.mp state_distinct s (List.mem_range.mpr hs)
  have hck2 := List.all_eq_true.mp hck t (List.mem_range.mpr ht)
  have h2 : (state s == state t) = true := beq_iff_eq.mpr h
  rw [h2] at hck2
  have h3 : (s == t) = true := by simpa using hck2
  exact beq_iff_eq.mp h3

/-- The successor of an event of the table is again an event of the table
(closure of the port table). -/
theorem succ_closed :
    nodes.all (fun u => match succOf u.1 u.2.1 u.2.2 with
      | some p => nodes.any (fun w => w == (p.1, p.2.1, p.2.2.1))
      | none => false) = true := by
  decide +kernel

/-- Every event is visited by the trajectory exactly once per period: the orbit is
a single 44-cycle through the whole event set, not a union of shorter cycles. -/
theorem covers_unique {u : Nat × Nat × Nat} (hu : u ∈ nodes) :
    ∃ t, t < per ∧ state t = u ∧ ∀ s, s < per → state s = u → s = t := by
  obtain ⟨t, ht, rfl⟩ := covers hu
  refine ⟨t, ht, rfl, ?_⟩
  intro s hs hsu
  exact state_inj hs ht hsu

/-- The period is minimal: no `p` with `0 < p < 44` is a trajectory period. -/
theorem minimal_period (p : Nat) (hp : 0 < p) (hp' : p < per) :
    ¬ (∀ t, state (t + p) = state t) := by
  intro h
  have h0 : state p = state 0 := by simpa using h 0
  have hper : 0 < per := by decide
  have := state_inj hp' hper h0
  omega

/-! ## 6. Primitivity of the witness -/

/-- The two lanes of depth 1 carry different words. -/
theorem lane_words_differ : word 1 0 ≠ word 1 1 := by decide +kernel

/-- Round 65 primitivity: for every nontrivial horizontal shift `k < m` some
depth has different words in lane `x` and lane `x + k`.  With `m = 2` there is
only `k = 1`. -/
theorem primitive (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < nX) :
    ∃ d x, x < nX ∧ word d x ≠ word d ((x + k) % nX) := by
  have hk2' : k < 2 := by simpa [nX] using hk2
  have hk : k = 1 := by omega
  subst hk
  have hmod : (1 : Nat) % nX = 1 := by simp [nX]
  refine ⟨1, 0, by decide, ?_⟩
  rw [Nat.zero_add, hmod]
  exact lane_words_differ

/-- Consequently the witness has no `x -> x+1` translation symmetry. -/
theorem not_translation_invariant : ¬ (∀ d, word d 0 = word d 1) := by
  intro h
  exact lane_words_differ (h 1)

/-! ## 7. Return structure: `tau`, consecutive return pairs, inversions -/

/-- Traversal lift of a cycle index. -/
def lifts (i : Nat) : Int := (entry i).2.2.2

/-- Cycle index of a port event (total: `0` if absent). -/
def pos (d x k : Nat) : Nat := ((List.range per).find? (fun t => state t == (d, x, k))).getD 0

/-- `tau` of a port event: cycle index minus `per` times its traversal lift. -/
def tauOf (d x k : Nat) : Int := (pos d x k : Int) - (per : Int) * lifts (pos d x k)

/-- How many ranks of `(d,x)` have `tau` strictly between those of ranks `r` and `j`. -/
def betweenN (d x r j : Nat) : Nat :=
  ((List.range (word d x).length).filter (fun m => m != r && m != j &&
      decide (tauOf d x r < tauOf d x m) && decide (tauOf d x m < tauOf d x j))).length

/-- Consecutive `tau` pairs of one cell, as `(d, x, r, j, tau r, tau j)`. -/
def retPairs (d x : Nat) : List (Nat × Nat × Nat × Nat × Int × Int) :=
  ((List.range (word d x).length).flatMap fun r =>
      (List.range (word d x).length).map fun j => (r, j)).filterMap fun p =>
    if decide (tauOf d x p.1 < tauOf d x p.2) && (betweenN d x p.1 p.2 == 0) then
      some (d, x, p.1, p.2, tauOf d x p.1, tauOf d x p.2)
    else none

/-- The 14 cells of the table. -/
def cells : List (Nat × Nat) := (List.range nD).flatMap fun d => (List.range nX).map fun x => (d, x)

/-- All consecutive `tau` return pairs of the table, computed from the data. -/
def retsC : List (Nat × Nat × Nat × Nat × Int × Int) := cells.flatMap fun c => retPairs c.1 c.2

/-- The 30 return pairs, in cell order (frozen copy of `retsC`). -/
def rets : List (Nat × Nat × Nat × Nat × Int × Int) :=
  [(1,0,0,1,-11,-7), (1,0,1,2,-7,1), (1,0,2,3,1,49), (1,1,0,1,-9,39),
   (1,1,1,2,39,43), (1,1,2,3,43,47), (2,0,0,3,20,40), (2,0,1,2,-12,-8),
   (2,0,2,0,-8,20), (2,0,3,4,40,48), (2,1,0,1,38,42), (2,1,1,2,42,46),
   (2,1,2,4,46,62), (2,1,4,3,62,94), (3,0,0,1,21,41), (3,0,1,2,41,61),
   (3,1,1,0,63,95), (3,1,2,1,31,63), (4,0,0,1,56,60), (4,0,1,3,60,96),
   (4,0,2,0,24,56), (4,1,0,1,26,30), (4,1,1,3,30,66), (4,1,3,2,66,98),
   (5,0,0,3,57,97), (5,0,1,2,25,29), (5,0,2,0,29,57), (5,1,0,3,27,67),
   (5,1,1,2,99,103), (5,1,3,1,67,99)]

/-- The frozen pair list is exactly what the successor data computes: completeness
and soundness of the return enumeration are kernel-checked, not asserted. -/
theorem rets_eq_computed : retsC = rets := by decide +kernel

/-- Lifted-time index of an integer time. -/
def idx (s : Int) : Nat := (s % (per : Int)).toNat

/-- Depth at lifted time `s`. -/
def depthAt (s : Int) : Nat := dep (idx s)

/-- Depths strictly inside the lifted interval `(a,b)`. -/
def pathDepths (a b : Int) : List Nat :=
  (List.range (b - a - 1).toNat).map fun k => depthAt (a + ((k : Nat) : Int) + 1)

/-- Lifted horizontal coordinate of the port event occupied at lifted time `s`. -/
def xliftAt (s : Int) : Int := (lane (idx s) : Int) + 2 * lifts (idx s)

/-- Round 65 side classification: the interior of the first return is entirely
above the start depth (`strict`) or entirely below. -/
def strictSide (p : Nat × Nat × Nat × Nat × Int × Int) : Bool :=
  let ds := pathDepths p.2.2.2.2.1 p.2.2.2.2.2
  ds.all (fun z => decide (z < p.1)) || ds.all (fun z => decide (p.1 < z))

/-- `0` = strict, `1` = weak-only, `2` = two-sided (the Round 65 `classify`). -/
def kindOf (p : Nat × Nat × Nat × Nat × Int × Int) : Nat :=
  let ds := pathDepths p.2.2.2.2.1 p.2.2.2.2.2
  if ds.all (fun z => decide (z < p.1)) || ds.all (fun z => decide (p.1 < z)) then 0
  else if ds.all (fun z => decide (z ≤ p.1)) || ds.all (fun z => decide (p.1 ≤ z)) then 1
  else 2

/-- A return pair is bad when it does not increase the rank by exactly one. -/
def bad (p : Nat × Nat × Nat × Nat × Int × Int) : Bool := !(p.2.2.2.1 == p.2.2.1 + 1)

/-- A return pair is `tau`-inverting when the later `tau` carries the smaller rank. -/
def inv (p : Nat × Nat × Nat × Nat × Int × Int) : Bool := p.2.2.1 > p.2.2.2.1

theorem rets_length : rets.length = 30 := by decide +kernel

/-- Each listed pair really is the `(tau, rank)` order of its cell. -/
theorem rets_tau_consistent :
    rets.all (fun p => (tauOf p.1 p.2.1 p.2.2.1 == p.2.2.2.2.1) &&
      (tauOf p.1 p.2.1 p.2.2.2.1 == p.2.2.2.2.2)) = true := by decide +kernel

/-- 30 consecutive return pairs, ranked by `tau`, span the 44 events (each cell of
word length `n` contributes `n-1` pairs; `44 - 14 = 30`). -/
theorem bad_count : (rets.filter bad).length = 14 := by decide +kernel

/-- No depth-strict return pair is bad: every strict first return increases the
rank by exactly one. -/
theorem strict_bad_count : (rets.filter (fun p => bad p && kindOf p == 0)).length = 0 := by
  decide +kernel

/-- The Round 65 `classify` census of this witness: 5 strict, 1 weak-only,
24 two-sided. -/
theorem kind_census :
    (rets.filter (fun p => kindOf p == 0)).length = 5 ∧
    (rets.filter (fun p => kindOf p == 1)).length = 1 ∧
    (rets.filter (fun p => kindOf p == 2)).length = 24 := by
  decide +kernel

/-- Eight return pairs invert the `tau` order of ranks. -/
theorem inversion_count : (rets.filter inv).length = 8 := by decide +kernel

/-- The eight inversions, explicitly. -/
theorem inversion_list :
    rets.filter inv =
      [(2,0,2,0,-8,20), (2,1,4,3,62,94), (3,1,1,0,63,95), (3,1,2,1,31,63),
       (4,0,2,0,24,56), (4,1,3,2,66,98), (5,0,2,0,29,57), (5,1,3,1,67,99)] := by
  decide +kernel

/-- Does the recorded return re-occupy its own lifted cell (same depth at the same
lifted `x`) strictly inside the interval?  A pair with `hasHit p = true` is a
`tau`-consecutive rank pair but *not* a genuine physical first return. -/
def hasHit (p : Nat × Nat × Nat × Nat × Int × Int) : Bool :=
  ((List.range (p.2.2.2.2.2 - p.2.2.2.2.1 - 1).toNat).any fun k =>
    decide (depthAt (p.2.2.2.2.1 + ((k : Nat) : Int) + 1) == p.1) &&
    decide (xliftAt (p.2.2.2.2.1 + ((k : Nat) : Int) + 1) == xliftAt p.2.2.2.2.1))

/-- 27 of the 30 `tau`-consecutive pairs are genuine physical first returns. -/
theorem genuine_first_return_count : (rets.filter (fun p => !hasHit p)).length = 27 := by
  decide +kernel

/-- Exactly 3 pairs are `tau`-consecutive but not first returns: their interval
re-enters the same lifted cell (two of them span more than one period). -/
theorem first_return_exceptions_count : (rets.filter hasHit).length = 3 := by decide +kernel

theorem first_return_exceptions :
    rets.filter hasHit = [(1,0,2,3,1,49), (1,1,0,1,-9,39), (2,1,4,3,62,94)] := by
  decide +kernel

/-- The flagship inversion: at cell `(2,0)` rank `2` sits at `tau = -8` while rank
`0` sits at `tau = 20`, so `tau` reverses the rank order. -/
theorem tau_inversion_witness :
    tauOf 2 0 2 = -8 ∧ tauOf 2 0 0 = 20 ∧ tauOf 2 0 2 < tauOf 2 0 0 ∧ (2 : Nat) > 0 := by
  refine ⟨?_, ?_, ?_, by decide⟩ <;> decide +kernel

/-- Some cell of the witness carries a `tau`-inverting rank pair. -/
theorem exists_tau_inversion : ∃ d x r j : Nat, r > j ∧ tauOf d x r < tauOf d x j :=
  ⟨2, 0, 2, 0, by decide, by decide +kernel⟩

/-- Honest form of the strict-return side condition: every *bad* pair of the
witness is non-strict (`weak_only` or `two_sided`), i.e. no bad pair is strict. -/
theorem no_bad_strict_pair {p : Nat × Nat × Nat × Nat × Int × Int} (hp : p ∈ rets)
    (hb : bad p = true) : kindOf p ≠ 0 := by
  intro hk
  have hempty : rets.filter (fun p => bad p && kindOf p == 0) = [] :=
    List.eq_nil_of_length_eq_zero strict_bad_count
  have hmem : p ∈ rets.filter (fun p => bad p && kindOf p == 0) :=
    List.mem_filter.mpr ⟨hp, by simp [hb, hk]⟩
  rw [hempty] at hmem
  exact absurd hmem (List.not_mem_nil)

/-! ## 8. Summary -/

/-- The witness, in one statement: 44 events forming a single closed cycle with
winding number one, primitive lanes, every depth-strict first return
rank-increasing, and yet eight `tau` inversions.  Hence "strict first returns
satisfy rank + 1" does not force a `tau`-monotone rank layout. -/
theorem witness_certificate :
    nodes.length = 44 ∧
    xpos per - xpos 0 = 2 ∧
    word 1 0 ≠ word 1 1 ∧
    rets.length = 30 ∧
    (rets.filter bad).length = 14 ∧
    (rets.filter (fun p => bad p && kindOf p == 0)).length = 0 ∧
    (rets.filter inv).length = 8 ∧
    (rets.filter (fun p => !hasHit p)).length = 27 ∧
    (rets.filter hasHit).length = 3 ∧
    tauOf 2 0 2 = -8 ∧ tauOf 2 0 0 = 20 :=
  ⟨nodes_length, winding_one, lane_words_differ, rets_length, bad_count,
   strict_bad_count, inversion_count, genuine_first_return_count,
   first_return_exceptions_count, tau_inversion_witness.1, tau_inversion_witness.2.1⟩

end BP66Witness44

#print axioms BP66Witness44.trajectory
#print axioms BP66Witness44.step_all
#print axioms BP66Witness44.period_point
#print axioms BP66Witness44.winding_one_all
#print axioms BP66Witness44.succ_total
#print axioms BP66Witness44.succ_images_nodup
#print axioms BP66Witness44.orbit_eq_nodes
#print axioms BP66Witness44.state_inj
#print axioms BP66Witness44.primitive
#print axioms BP66Witness44.rets_eq_computed
#print axioms BP66Witness44.rets_tau_consistent
#print axioms BP66Witness44.bad_count
#print axioms BP66Witness44.strict_bad_count
#print axioms BP66Witness44.kind_census
#print axioms BP66Witness44.inversion_count
#print axioms BP66Witness44.inversion_list
#print axioms BP66Witness44.tau_inversion_witness
#print axioms BP66Witness44.exists_tau_inversion
#print axioms BP66Witness44.no_bad_strict_pair
#print axioms BP66Witness44.succ_closed
#print axioms BP66Witness44.covers_unique
#print axioms BP66Witness44.minimal_period
#print axioms BP66Witness44.genuine_first_return_count
#print axioms BP66Witness44.first_return_exceptions_count
#print axioms BP66Witness44.first_return_exceptions
#print axioms BP66Witness44.witness_certificate

/-
  Front B' / Round 67.  Advance the pure-kernel port/voltage framework *beyond*
  the primitive 44-event witness certificate of `BP66Witness44.lean`.

  `BP66Witness44` establishes, by kernel evaluation, that the Round 63 port
  table at m = 2 is a single 44-cycle with winding number one, and that exactly
  27 of its 30 `tau`-consecutive return pairs are genuine physical first returns
  (3 are virtual, i.e. their interior re-enters the same lifted cell).

  This file proves *structural* theorems on top of that witness, with no
  `sorry`, no `axiom`, no `native_decide`:

    1. General port parity laws (hold for every depth/lane/rank, not just the
       witness): the outgoing port of an event has the parity of its depth, the
       incoming port has the opposite parity, hence the two ports of an event
       always have opposite parity.
    2. Voltage flux conservation: the per-step lane voltage `vstep` telescopes
       over any number of steps, and over one fundamental period the total lane
       voltage equals the winding number (here 1).  Equivalently, the lifted
       displacement of one period equals `2 * (total voltage)`.
    3. Port flux conservation: for a finite port system whose successor is a
       port-preserving permutation of the events, every port carries equally
       many outgoing and incoming events.  This is proved as a *general* list
       lemma and instantiated to the BP66 witness.
    4. Return-pair structure: the 27/3 genuine/virtual classification is
       re-derived from a general partition identity, and the virtual returns are
       structurally classified (2 span more than one fundamental period, 1 does
       not).

  Every theorem with hypotheses is instantiated against `BP66Witness44`
  (non-vacuity), and `#print axioms` on the main theorems is reported at the
  bottom of the file.
-/
import BP66Witness44
import Round64Core
import Lean.Elab.Tactic.Omega

namespace LangtonsAnt.BP67

open BP66Witness44

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! ## 1. General port parity laws -/

/-- The outgoing port of an event carries the parity of its depth: the
`2 * (...)` summand is even.  Holds for *every* `d x k`. -/
theorem outp_parity (d x k : Nat) : outp d x k % 2 = d % 2 := by
  unfold outp
  omega

/-- The incoming port of an event carries the opposite parity: `inp` is
`1 - d % 2 + 2 * bit`, so mod 2 it is `1 - d % 2`.  Holds for every `d x k`. -/
theorem inp_parity (d x k : Nat) : inp d x k % 2 = 1 - d % 2 := by
  unfold inp
  omega

/-- Outgoing and incoming ports of one event always have opposite parity. -/
theorem port_parity_opposite (d x k : Nat) : outp d x k % 2 + inp d x k % 2 = 1 := by
  unfold outp inp
  omega

/-- Consequently the two ports of an event are never of the same parity. -/
theorem port_parity_ne (d x k : Nat) : outp d x k % 2 ≠ inp d x k % 2 := by
  have h := port_parity_opposite d x k
  omega

/-- The outgoing port is always one of `{0,1,2,3}`. -/
theorem outp_lt_four (d x k : Nat) : outp d x k < 4 := by
  unfold outp
  omega

/-! ## 2. Voltage flux conservation -/

/-- The lane voltage transported by the step from time `t` to `t+1`. -/
def vstep (t : Nat) : Int :=
  match succOf (dep t) (lane t) (rnk t) with
  | some p => p.2.2.2
  | none => 0

/-- Total lane voltage of the first `n` steps. -/
def vsum : Nat → Int
  | 0 => 0
  | n + 1 => vsum n + vstep n

/-- One transport step advances the lifted horizontal coordinate by the lane
change plus twice the transported lane voltage. -/
theorem step_voltage (t : Nat) :
    xpos (t + 1) - xpos t = ((lane (t + 1) : Int) - (lane t : Int)) + 2 * vstep t := by
  have h := trajectory t
  obtain ⟨v, hs, hx⟩ := h
  unfold vstep
  rw [hs]
  exact hx

/-- Telescoping: the total lifted displacement over `n` steps equals the net lane
change plus twice the total transported lane voltage. -/
theorem voltage_telescope (n : Nat) :
    xpos n - xpos 0 = ((lane n : Int) - (lane 0 : Int)) + 2 * vsum n := by
  induction n with
  | zero => simp [vsum]
  | succ n ih =>
      rw [vsum]
      have hs := step_voltage n
      omega

/-- Over one fundamental period the net lane change is zero, so the winding
displacement equals twice the total voltage. -/
theorem winding_voltage_flux : xpos per - xpos 0 = 2 * vsum per := by
  have htel := voltage_telescope per
  have hl : (lane per : Int) = (lane 0 : Int) := by
    simpa using (congrArg (fun n : Nat => (n : Int)) (lane_add 0))
  rw [hl] at htel
  omega

/-- The total lane voltage over one fundamental period is `1` (the winding
number of the 44-cycle). -/
theorem total_voltage_one : vsum per = 1 := by
  have hf := winding_voltage_flux
  have hw : xpos per - xpos 0 = 2 := winding_one
  rw [hw] at hf
  omega

/-! ## 3. Port flux conservation -/

/-- The outgoing port of a port event. -/
def outPort (u : Nat × Nat × Nat) : Nat := outp u.1 u.2.1 u.2.2

/-- The incoming port of a port event. -/
def inPort (u : Nat × Nat × Nat) : Nat := inp u.1 u.2.1 u.2.2

/-- Every element of `inRanks d x q` has incoming port `q` (by construction of
the filter). -/
theorem inRanks_mem_inp {d x q j : Nat} (h : j ∈ inRanks d x q) : inp d x j = q := by
  unfold inRanks at h
  rw [List.mem_filter] at h
  exact beq_iff_eq.mp h.2

/-- The successor of a port event always lands on an event whose *incoming* port
equals the source's *outgoing* port: transport preserves the port label. -/
theorem succ_preserves_port (d x k : Nat) :
    match succOf d x k with
    | some p => inp p.1 p.2.1 p.2.2.1 = outp d x k
    | none => True := by
  cases h : succOf d x k with
  | none => trivial
  | some p =>
      unfold succOf at h
      dsimp at h
      cases h_E : (inRanks ((d : Int) + dDep.getD (outp d x k) 0).toNat
          ((x : Int) + dLane.getD (outp d x k) 0 - 2 * (((x : Int) + dLane.getD (outp d x k) 0) / 2)).toNat
          (outp d x k))[occ d x k (outp d x k)]? with
      | none =>
          rw [h_E] at h
          cases h
      | some j =>
          rw [h_E] at h
          cases h
          dsimp
          apply inRanks_mem_inp
          apply List.mem_of_getElem?
          exact h_E

/-- General list lemma: if `f` permutes `S` and `h ∘ f = g` on `S`, then for
every `q` the lists `S` filtered by `g = q` and by `h = q` have equal length.
This is the abstract form of port flux conservation. -/
theorem count_eq_of_map_perm {α : Type} (S : List α) (f : α → α) (g h : α → Nat)
    (hperm : (S.map f).Perm S)
    (hport : S.all (fun a => h (f a) == g a) = true) (q : Nat) :
    (S.filter (fun a => g a == q)).length = (S.filter (fun a => h a == q)).length := by
  have hp : ((S.map f).filter (fun b => h b == q)).Perm (S.filter (fun b => h b == q)) :=
    List.Perm.filter (fun b => h b == q) hperm
  have hfilter : (S.filter (fun a => h (f a) == q)) = (S.filter (fun a => g a == q)) := by
    apply List.filter_congr
    intro a ha
    have hfa : (h (f a) == g a) = true := List.all_eq_true.mp hport a ha
    have heq : h (f a) = g a := beq_iff_eq.mp hfa
    rw [heq]
  have hm : ((S.map f).filter (fun b => h b == q)) = (S.filter (fun a => g a == q)).map f := by
    rw [List.filter_map]
    change List.map f (List.filter (fun a => h (f a) == q) S) = (S.filter (fun a => g a == q)).map f
    rw [hfilter]
  have hp2 : ((S.filter (fun a => g a == q)).map f).Perm (S.filter (fun b => h b == q)) := by
    rw [← hm]
    exact hp
  have hlen := List.Perm.length_eq hp2
  rw [List.length_map] at hlen
  exact hlen

/-- The event-successor map, totalised by the identity. -/
def succNode (u : Nat × Nat × Nat) : Nat × Nat × Nat :=
  match succOf u.1 u.2.1 u.2.2 with
  | some p => (p.1, p.2.1, p.2.2.1)
  | none => u

/-- Non-vacuity: `succNode` really is a permutation of the 44 events. -/
theorem succNode_perm : (nodes.map succNode).Perm nodes := by
  decide +kernel

/-- Non-vacuity: the port-preservation premise holds for the BP66 witness. -/
theorem succNode_preserves_port :
    nodes.all (fun u => inPort (succNode u) == outPort u) = true := by
  decide +kernel

/-- Port flux conservation for the witness: for every port `q`, the number of
events with outgoing port `q` equals the number with incoming port `q`. -/
theorem port_flux (q : Nat) :
    (nodes.filter (fun u => outPort u == q)).length =
    (nodes.filter (fun u => inPort u == q)).length := by
  exact count_eq_of_map_perm nodes succNode outPort inPort succNode_perm succNode_preserves_port q

/-! ## 4. Return-pair structure -/

/-- General partition identity: the lengths of a list filtered by `p` and by its
negation sum to the length of the list. -/
theorem filter_not_length_add {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun a => !(p a))).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases hpa : p a
      · simp [hpa]
        omega
      · simp [hpa]
        omega

/-- The 27 genuine and 3 virtual returns partition the 30 return pairs. -/
theorem return_partition :
    (rets.filter (fun p => !hasHit p)).length + (rets.filter hasHit).length = rets.length :=
  filter_not_length_add hasHit rets

/-- `30 = 27 + 3`: the genuine/virtual split is exhaustive. -/
theorem genuine_virtual_split :
    (rets.filter (fun p => !hasHit p)).length = 27 ∧
    (rets.filter hasHit).length = 3 :=
  ⟨BP66Witness44.genuine_first_return_count, BP66Witness44.first_return_exceptions_count⟩

/-- Return events (44) minus cells (14) equals return pairs (30): a structural
balance of the `tau`-consecutive return enumeration. -/
theorem return_cell_event_balance : rets.length + cells.length = nodes.length := by
  have h1 : rets.length = 30 := BP66Witness44.rets_length
  have h2 : cells.length = 14 := by decide +kernel
  have h3 : nodes.length = 44 := BP66Witness44.nodes_length
  rw [h1, h2, h3]

/-- The lifted-time span of a return pair. -/
def spanOf (p : Nat × Nat × Nat × Nat × Int × Int) : Int := p.2.2.2.2.2 - p.2.2.2.2.1

/-- Among the 3 virtual returns, exactly 2 span more than one fundamental
period. -/
theorem virtual_long_span :
    (rets.filter (fun p => hasHit p && decide (spanOf p > (per : Int)))).length = 2 := by
  decide +kernel

/-- Among the 3 virtual returns, exactly 1 spans no more than one fundamental
period (it re-enters its lifted cell inside a single period). -/
theorem virtual_short_span :
    (rets.filter (fun p => hasHit p && decide (spanOf p ≤ (per : Int)))).length = 1 := by
  decide +kernel

/-- Every genuine physical first return spans at most one fundamental period;
the two pairs that wrap around a period are necessarily virtual. -/
theorem genuine_span_bound :
    (rets.filter (fun p => !hasHit p && decide (spanOf p ≤ (per : Int)))).length = 27 := by
  decide +kernel

/-- The primitive witness carries at least (in fact exactly) 27 genuine physical
first returns.  This is the return-count lower bound for the primitive port
witness, tied to its primitivity. -/
theorem primitive_has_27_genuine_first_returns :
    (∃ d x, x < nX ∧ word d x ≠ word d ((x + 1) % nX)) ∧
    (rets.filter (fun p => !hasHit p)).length = 27 :=
  ⟨BP66Witness44.primitive 1 (by decide) (by decide),
   BP66Witness44.genuine_first_return_count⟩

/-! ## 5. Non-vacuity of every hypothesis -/

/-- Every structural law of this file is demonstrably inhabited by the BP66
primitive 44-event witness: the successor is a port-preserving permutation,
port flux holds for every port, and the return structure splits 27/3. -/
theorem nonvacuous :
    (nodes.map succNode).Perm nodes ∧
    nodes.all (fun u => inPort (succNode u) == outPort u) = true ∧
    (∀ q, (nodes.filter (fun u => outPort u == q)).length =
          (nodes.filter (fun u => inPort u == q)).length) ∧
    (rets.filter (fun p => !hasHit p)).length = 27 ∧
    (rets.filter hasHit).length = 3 :=
  ⟨succNode_perm, succNode_preserves_port, port_flux,
   BP66Witness44.genuine_first_return_count,
   BP66Witness44.first_return_exceptions_count⟩

end LangtonsAnt.BP67

#print axioms LangtonsAnt.BP67.outp_parity
#print axioms LangtonsAnt.BP67.inp_parity
#print axioms LangtonsAnt.BP67.port_parity_opposite
#print axioms LangtonsAnt.BP67.port_parity_ne
#print axioms LangtonsAnt.BP67.outp_lt_four
#print axioms LangtonsAnt.BP67.step_voltage
#print axioms LangtonsAnt.BP67.voltage_telescope
#print axioms LangtonsAnt.BP67.winding_voltage_flux
#print axioms LangtonsAnt.BP67.total_voltage_one
#print axioms LangtonsAnt.BP67.succ_preserves_port
#print axioms LangtonsAnt.BP67.count_eq_of_map_perm
#print axioms LangtonsAnt.BP67.succNode_perm
#print axioms LangtonsAnt.BP67.succNode_preserves_port
#print axioms LangtonsAnt.BP67.port_flux
#print axioms LangtonsAnt.BP67.filter_not_length_add
#print axioms LangtonsAnt.BP67.return_partition
#print axioms LangtonsAnt.BP67.return_cell_event_balance
#print axioms LangtonsAnt.BP67.virtual_long_span
#print axioms LangtonsAnt.BP67.virtual_short_span
#print axioms LangtonsAnt.BP67.genuine_span_bound
#print axioms LangtonsAnt.BP67.primitive_has_27_genuine_first_returns
#print axioms LangtonsAnt.BP67.nonvacuous

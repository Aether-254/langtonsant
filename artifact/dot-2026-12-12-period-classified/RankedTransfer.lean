import RankedClocks

/-!
# Ordered port transfer for consecutive layers

A departure is matched to the arrival of the same rank **in that
directed port**. This is a list equality, not just a count identity.
It also transports the full clock, including around the temporal seam.
-/

namespace LangtonsAnt.RankPorts
open TwoCellDiagonal

/-- If `p` holds, the forward edge is horizontal. `r` is its source lane. -/
def edgeShift (side p r : Bool) : Int :=
  if p then
    if side then (if r then 1 else 105) else (if r then -103 else 1)
  else 1

def previousLane (p arr r : Bool) := r ^^ (if arr then p else !p)

def offset (side p arr r : Bool) : Int :=
  if arr then edgeShift side p (r ^^ p) else -edgeShift (!side) (!p) r

def transfer (side p : Bool) (f : Ports Int) : Ports Int :=
  fun arr r => (f (!arr) (previousLane p arr r)).map (· + offset side p arr r)

theorem parity_step (t : Int) (s : Bool) : parity (t - sign s) = !(parity t) := by
  by_cases h : t % 2 = 0
  · simp [parity, h, show (t - sign s) % 2 ≠ 0 by cases s <;> simp [sign] <;> omega]
  · simp [parity, h, show (t - sign s) % 2 = 0 by cases s <;> simp [sign] <;> omega]

namespace Word104

variable (w : Word104)

def pins (s : Bool) (t : Int) : Ports Int := ports true (w.row s t)

theorem opposite (s : Bool) (t : Int) :
    ports false (w.row s t) = w.pins (!s) t := by
  funext a r
  simp only [ports, pins, port, row, List.filter_map, List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i _
  simp only [Function.comp_apply, event]
  cases a <;> cases s <;> cases alpha w.read i <;> cases beta w.read i <;> rfl

def towards (s p : Bool) : Direction :=
  if p then (if s then .west else .east) else (if s then .south else .north)

private def link (s p : Bool) (t : Int) (r : Bool) : GEdge :=
  if p then
    if s then ⟨t-1, !r, .W⟩ else ⟨t-1, !r, .E⟩
  else
    if s then ⟨t-2, r, .S⟩ else ⟨t, r, .N⟩

private theorem link_src (s p : Bool) (t : Int) (r : Bool) :
    (link s p t r).srcLayer = t ∧ (link s p t r).srcLane = r ∧
      (link s p t r).dir = towards s p := by
  cases s <;> cases p <;>
    simp [link, GEdge.srcLayer, GEdge.srcLane, GEdge.dir, towards] <;> omega

private theorem link_dst (s p : Bool) (t : Int) (r : Bool) :
    (link s p t r).dstLayer = t - sign s ∧ (link s p t r).dstLane = (r ^^ p) := by
  cases s <;> cases p <;>
    simp [link, GEdge.dstLayer, GEdge.dstLane, sign] <;> omega

private theorem edge_shift (s p : Bool) (t : Int) (r : Bool) :
    1 - 104 * Drift.liftStep (2,-2) (classRep t r) (towards s p) =
      edgeShift s p r := by
  cases s <;> cases p <;> cases r <;> rfl

private theorem block (e : GEdge) :
    (arrBlock 104 w.read e).map w.clock =
      ((depBlock 104 w.read e).map w.clock).map (· +
        (1 - 104 * Drift.liftStep (2,-2) (classRep e.srcLayer e.srcLane) e.dir)) := by
  rw [← depBlock_map_succ_eq_arrBlock w.ok.1 w.drift, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  obtain ⟨hi, ho⟩ := List.mem_filter.mp hi
  obtain ⟨hi, hc⟩ := Drift.mem_classPhases.mp (w.mem_ranked hi)
  have he := Drift.successor_stableTime_of_class w.drift drift_two_negTwo_ne_zero
    hi hc (of_decide_eq_true ho)
  simp only [Function.comp_apply, clock]
  rw [he]
  omega

private theorem pin_in (s : Bool) (t : Int) (r : Bool) :
    w.pins s t true r = ((rankedClassPhases 104 w.read t r).filter
      fun i => decide (inDir w.read i = towards s (!(parity t)))).map w.clock := by
  simp only [pins, ports, port, row, List.filter_map, List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i hi
  have hi := w.mem_ranked hi
  change ((alpha w.read i == s) == true) = _
  by_cases h : t % 2 = 0
  · rcases (even_layer_dirs h hi).1 with hh|hh <;> cases s <;>
      simp [alpha, hh, parity, h, towards]
  · rcases (odd_layer_dirs (by omega) hi).1 with hh|hh <;> cases s <;>
      simp [alpha, hh, parity, h, towards]

theorem pin_out (s : Bool) (t : Int) (r : Bool) :
    w.pins (!s) t false r = ((rankedClassPhases 104 w.read t r).filter
      fun i => decide (outDir w.read i = towards s (parity t))).map w.clock := by
  simp only [pins, ports, port, row, List.filter_map, List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i hi
  have hi := w.mem_ranked hi
  change ((beta w.read i == !s) == true) = _
  by_cases h : t % 2 = 0
  · rcases (even_layer_dirs h hi).2 with hh|hh <;> cases s <;>
      simp [beta, hh, parity, h, towards]
  · rcases (odd_layer_dirs (by omega) hi).2 with hh|hh <;> cases s <;>
      simp [beta, hh, parity, h, towards]

private theorem forward (s : Bool) (t : Int) (r : Bool) :
    w.pins s (t - sign s) true (r ^^ parity t) =
      (w.pins (!s) t false r).map (· + edgeShift s (parity t) r) := by
  have h := w.block (link s (parity t) t r)
  obtain ⟨h₁, h₂, h₃⟩ := link_src s (parity t) t r
  obtain ⟨h₄, h₅⟩ := link_dst s (parity t) t r
  simp only [arrBlock, depBlock, h₁, h₂, h₃, h₄, h₅, edge_shift] at h
  rw [pin_in, pin_out, parity_step, Bool.not_not]
  exact h

theorem step (s : Bool) (t : Int) :
    w.pins s (t - sign s) = transfer s (parity t) (ports false (w.row s t)) := by
  rw [opposite]
  funext a r
  cases a
  · have h := w.forward (!s) (t - sign s) r
    have hs : t - sign s - sign (!s) = t := by cases s <;> simp [sign] <;> omega
    rw [hs, parity_step, Bool.not_not] at h
    simp only [transfer, previousLane, offset, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, h, List.map_map]
    symm
    have eq (d : Int) : ((fun x => x + -d) ∘ (fun x => x + d)) = id := by
      funext x; simp only [Function.comp_apply, id_eq]; omega
    rw [eq, List.map_id]
  · have h := w.forward s t (r ^^ parity t)
    have he : ((r ^^ parity t) ^^ parity t) = r := by cases parity t <;> cases r <;> rfl
    rw [he] at h
    exact h

end Word104
end LangtonsAnt.RankPorts

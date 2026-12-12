import PaddedClock

/-!
# The single defective interface

Counts transfer across every cut, but clock equalities are only
imposed when neither incident layer contains the padding seam.
-/

namespace LangtonsAnt.RankPorts.ShortWord
open TwoCellDiagonal Word104
variable (w : ShortWord)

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
    1 - w.horizon.ticks * Drift.liftStep (2,-2) (classRep t r) (towards s p) =
      w.horizon.shift s p r := by
  cases s <;> cases p <;> cases r <;>
    simp [Drift.liftStep, Drift.base, Drift.lift, classRep, towards, Horizon.shift,
      move, addPoint, scalePoint] <;> omega

private theorem block (e : GEdge) :
    ((arrBlock w.P w.read e).map w.clock).length =
      ((depBlock w.P w.read e).map w.clock).length ∧
    (e.dstLayer ≠ w.cutLayer →
    (arrBlock w.P w.read e).map w.clock =
      ((depBlock w.P w.read e).map w.clock).map (· +
        (1 - w.horizon.ticks * Drift.liftStep (2,-2) (classRep e.srcLayer e.srcLane) e.dir))) := by
  have hf := depBlock_map_succ_eq_arrBlock w.ok.1 w.drift e
  constructor
  · simp only [← hf, List.length_map]
  intro hcut
  rw [← hf, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hj : Drift.succ w.P i ∈ arrBlock w.P w.read e := by
    rw [← hf]
    exact List.mem_map_of_mem hi
  have hj' := (mem_classPhases2.mp (w.mem_ranked (List.mem_filter.mp hj).1)).2.1
  have hne : Drift.succ w.P i ≠ w.cut := by
    intro h
    rw [h] at hj'
    exact hcut hj'.symm
  obtain ⟨hi, ho⟩ := List.mem_filter.mp hi
  obtain ⟨hi, hc⟩ := Drift.mem_classPhases.mp (w.mem_ranked hi)
  have he := w.successor hi hc (of_decide_eq_true ho) hne
  simp only [Function.comp_apply]
  rw [he]
  omega

private theorem pin_in (s : Bool) (t : Int) (r : Bool) :
    w.pins s t true r = ((rankedClassPhases w.P w.read t r).filter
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
    w.pins (!s) t false r = ((rankedClassPhases w.P w.read t r).filter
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
    (w.pins s (t - sign s) true (r ^^ parity t)).length =
      (w.pins (!s) t false r).length ∧
    (t - sign s ≠ w.cutLayer →
      w.pins s (t - sign s) true (r ^^ parity t) =
        (w.pins (!s) t false r).map (· + w.horizon.shift s (parity t) r)) := by
  have h := w.block (link s (parity t) t r)
  obtain ⟨h₁, h₂, h₃⟩ := link_src s (parity t) t r
  obtain ⟨h₄, h₅⟩ := link_dst s (parity t) t r
  simp only [arrBlock, depBlock, h₁, h₂, h₃, h₄, h₅, w.edge_shift] at h
  rw [pin_in, pin_out, parity_step, Bool.not_not]
  exact h

theorem counts (s : Bool) (t : Int) (a r : Bool) :
    (w.pins s (t - sign s) a r).length =
      ((ports false (w.row s t)) (!a) (previousLane (parity t) a r)).length := by
  rw [opposite]
  cases a
  · have h := (w.forward (!s) (t-sign s) r).1
    have hs : t - sign s - sign (!s) = t := by cases s <;> simp [sign] <;> omega
    rw [hs, parity_step, Bool.not_not] at h
    exact h.symm
  · have h := (w.forward s t (r ^^ parity t)).1
    have he : ((r ^^ parity t) ^^ parity t) = r := by cases parity t <;> cases r <;> rfl
    rw [he] at h
    exact h

theorem step (s : Bool) (t : Int) (ht : t ≠ w.cutLayer) (ht' : t - sign s ≠ w.cutLayer) :
    w.pins s (t - sign s) = w.horizon.send s (parity t) (ports false (w.row s t)) := by
  rw [opposite]
  funext a r
  cases a
  · have h := (w.forward (!s) (t - sign s) r).2
    have hs : t - sign s - sign (!s) = t := by cases s <;> simp [sign] <;> omega
    rw [hs, parity_step, Bool.not_not] at h
    specialize h ht
    simp only [Horizon.send, previousLane, Horizon.lag, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, h, List.map_map]
    symm
    have eq (d : Int) : ((fun x => x + -d) ∘ (fun x => x + d)) = id := by
      funext x; simp only [Function.comp_apply, id_eq]; omega
    rw [eq, List.map_id]
  · have h := (w.forward s t (r ^^ parity t)).2 ht'
    have he : ((r ^^ parity t) ^^ parity t) = r := by cases parity t <;> cases r <;> rfl
    rw [he] at h
    exact h

end LangtonsAnt.RankPorts.ShortWord

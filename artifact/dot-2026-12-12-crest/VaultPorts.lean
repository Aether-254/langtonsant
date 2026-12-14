import VaultRows

/-! # Time transport only between retained rows. Counts hold everywhere. -/
namespace LangtonsAnt.RankPorts.Vault
open Triad (Rail vector nz rail rail_eq same_cell jump jump_back)
open Word104

namespace Word
variable (w : Word)

def pins (s : Bool) (t : Int) : Triad.Ports Int := Triad.ports true (w.row s t)

theorem opposite (s : Bool) (t : Int) :
    Triad.ports false (w.row s t) = w.pins (!s) t := by
  funext a r
  simp only [Triad.ports, pins, port, row, List.filter_map, List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i _
  simp only [Function.comp_apply, event]
  cases a <;> cases s <;> cases alpha w.read i <;> cases beta w.read i <;> rfl

private theorem cell_step (a : Rail) (s p : Bool) (t : Int) (r : Rail) :
    Drift.SameClass vector (move (Triad.cell a t r) (towards s p))
      (Triad.cell a (t-sign s) (jump s p r)) := by
  rw [same_cell, rail_eq]
  cases s <;> cases p <;> cases r <;>
    simp [move, layer, weight, Triad.cell, towards, Rail.val, jump, Rail.next, Rail.prev, sign] <;> omega

private theorem advance (s p : Bool) (r : Rail) {i : Nat}
    (hr : rail w.anchor (wordPos w.read i) = r) (ho : outDir w.read i = towards s p) :
    w.lift (wordPos w.read (i+1)) = w.lift (wordPos w.read i) +
        (r.val - (if p then sign s else 0))/3 ∧
    layer (wordPos w.read (i+1)) = layer (wordPos w.read i) - sign s := by
  have hn : wordPos w.read (i+1) = move (wordPos w.read i) (outDir w.read i) := rfl
  rw [hn, ho]
  rw [rail_eq] at hr
  cases s <;> cases p <;>
    simp [move, layer, weight, towards, sign, lift] <;> omega

private theorem successor (s p : Bool) (r : Rail) {i : Nat}
    (hi : i ∈ w.window.live) (hj : Drift.succ w.P i ∈ w.window.live)
    (hr : rail w.anchor (wordPos w.read i) = r) (ho : outDir w.read i = towards s p) :
    w.clock (Drift.succ w.P i) = w.clock i + Triad.shift s p r := by
  let d := (r.val - (if p then sign s else 0))/3
  obtain ⟨he,hl⟩ := w.advance s p r hr ho
  have hd : -1 ≤ d ∧ d ≤ 1 := by
    unfold d
    cases r <;> cases p <;> cases s <;> decide
  have hp := (w.live_iff.mp hi).1
  have hm : w.axis (w.window.next i) + w.window.wrap i = w.axis i+d ∧
      w.gauge (w.window.next i) - w.gauge i = -(12*sign s) := by
    change w.axis ((i+1)%w.P) + (if i+1=w.P then (1 : Int) else 0) = w.axis i+d ∧
      w.gauge ((i+1)%w.P) - w.gauge i = -(12*sign s)
    unfold axis gauge d
    by_cases h : i+1 < w.P
    · rw [Nat.mod_eq_of_lt h,ite_eq_right (by omega : i+1 ≠ w.P),he,hl];omega
    · have hf : i+1 = w.P := by omega
      have ha : wordPos w.read (i+1) = vector := hf.symm ▸ w.drift
      have hb : wordPos w.read 0 = (0,0) := rfl
      rw [ha] at he hl
      have hh : w.lift vector = w.lift (0,0) + 1 := by
        unfold vector lift;simp only;omega
      have hz : layer vector = layer (0,0) := rfl
      rw [hh] at he
      rw [hz] at hl
      rw [ite_eq_left hf,hf,Nat.mod_self,hb]
      omega
  have hc := w.window.step 134 w.axis w.gauge hi hj hm.1 hd
  rw [hm.2] at hc
  change w.clock (Drift.succ w.P i) = w.clock i + (1 - 134*d + -(12*sign s)) at hc
  rw [hc]
  unfold Triad.shift d
  omega

private theorem block (s p : Bool) (t : Int) (r : Rail) :
    let ins := Delay.arrive vector w.P w.read (Triad.cell w.anchor (t-sign s) (jump s p r)) (towards s p)
    let outs := Delay.depart vector w.P w.read (Triad.cell w.anchor t r) (towards s p)
    (ins.map w.clock).length = (outs.map w.clock).length ∧
    (w.active t → w.active (t-sign s) → ins.map w.clock = (outs.map w.clock).map (· + Triad.shift s p r)) := by
  have hf := Delay.matched w.ok.1 w.drift nz (cell_step w.anchor s p t r)
  dsimp only
  constructor
  · simp only [← hf, List.length_map]
  intro ha hb
  rw [← hf, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hj : Drift.succ w.P i ∈ Delay.arrive vector w.P w.read
      (Triad.cell w.anchor (t-sign s) (jump s p r)) (towards s p) := by
    rw [← hf]
    exact List.mem_map_of_mem hi
  have hj' := (w.ids_iff (t:=t-sign s) (r:=jump s p r) |>.mp (List.mem_filter.mp hj).1).2.1
  obtain ⟨hi, ho⟩ := List.mem_filter.mp hi
  obtain ⟨hi, hti, hr⟩ := (w.ids_iff (t:=t) (r:=r)).mp hi
  have hiw : i ∈ w.window.live := w.live_iff.mpr ⟨hi,hti.symm ▸ ha⟩
  have hjw : Drift.succ w.P i ∈ w.window.live :=
    w.live_iff.mpr ⟨(w.ids_iff (t:=t-sign s) (r:=jump s p r) |>.mp
      (List.mem_filter.mp hj).1).1,hj'.symm ▸ hb⟩
  exact w.successor s p r hiw hjw hr (of_decide_eq_true ho)

private theorem axes (i : Nat) (t : Int) (ht : layer (wordPos w.read i) = t) :
    (inDir w.read i).horizontal = !(parity t) ∧ (outDir w.read i).horizontal = parity t := by
  have ho : (outDir w.read i).horizontal = !(inDir w.read i).horizontal := by
    unfold outDir
    cases inDir w.read i <;> cases w.read i <;> rfl
  rw [ho, inDir_horizontal_eq, ht]
  by_cases h : t%2=0
  · simp [parity,h]
  · simp [parity,show t%2=1 by omega]

private theorem pin_in (s : Bool) (t : Int) (r : Rail) :
    w.pins s t true r = ((w.ids t r).filter
      fun i => decide (inDir w.read i = towards s (!(parity t)))).map w.clock := by
  simp only [pins, Triad.ports, port, row, List.filter_map, List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i hi
  change ((alpha w.read i == s) == true) = _
  rw [← (w.axes i t (w.ids_iff.mp hi).2.1).1]
  cases h : inDir w.read i <;> cases s <;> simp [alpha,h,Direction.horizontal,towards]

theorem pin_out (s : Bool) (t : Int) (r : Rail) :
    w.pins (!s) t false r = ((w.ids t r).filter
      fun i => decide (outDir w.read i = towards s (parity t))).map w.clock := by
  simp only [pins, Triad.ports, port, row, List.filter_map, List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i hi
  change ((beta w.read i == !s) == true) = _
  rw [← (w.axes i t (w.ids_iff.mp hi).2.1).2]
  cases h : outDir w.read i <;> cases s <;> simp [beta,h,Direction.horizontal,towards]

private theorem forward (s : Bool) (t : Int) (r : Rail) :
    (w.pins s (t - sign s) true (jump s (parity t) r)).length =
      (w.pins (!s) t false r).length ∧
    (w.active t → w.active (t - sign s) →
      w.pins s (t - sign s) true (jump s (parity t) r) =
        (w.pins (!s) t false r).map (· + Triad.shift s (parity t) r)) := by
  rw [pin_in, pin_out, parity_step, Bool.not_not]
  exact w.block s (parity t) t r

theorem counts (s : Bool) (t : Int) (a : Bool) (r : Rail) :
    (w.pins s (t - sign s) a r).length =
      ((Triad.ports false (w.row s t)) (!a) (Triad.previous s (parity t) a r)).length := by
  rw [opposite]
  cases a
  · have h := (w.forward (!s) (t-sign s) r).1
    have hs : t - sign s - sign (!s) = t := by cases s <;> simp [sign] <;> omega
    rw [hs, parity_step, Bool.not_not] at h
    exact h.symm
  · have h := (w.forward s t (jump (!s) (parity t) r)).1
    rw [jump_back] at h
    exact h

theorem step (s : Bool) (t : Int) (ht : w.active t) (ht' : w.active (t - sign s)) :
    w.pins s (t - sign s) = Triad.send s (parity t) (Triad.ports false (w.row s t)) := by
  rw [opposite]
  funext a r
  cases a
  · have h := (w.forward (!s) (t - sign s) r).2
    have hs : t - sign s - sign (!s) = t := by cases s <;> simp [sign] <;> omega
    rw [hs, parity_step, Bool.not_not] at h
    specialize h ht' ht
    simp only [Triad.send, Triad.previous, Triad.lag, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, h, List.map_map]
    symm
    have eq (d : Int) : ((fun x => x + -d) ∘ (fun x => x + d)) = id := by
      funext x; simp only [Function.comp_apply, id_eq]; omega
    rw [eq, List.map_id]
  · have h := (w.forward s t (jump (!s) (parity t) r)).2 ht ht'
    rw [jump_back] at h
    exact h

end Word
end LangtonsAnt.RankPorts.Vault

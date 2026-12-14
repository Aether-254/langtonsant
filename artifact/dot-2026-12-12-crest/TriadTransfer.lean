import TriadRank

/-!
# Directed incidence matching on the three-lane cylinder

The full translation-class matching result carries complete ordered
lists of clocks. The count equations still hold across the time seam.
-/
namespace LangtonsAnt.RankPorts.Triad
open Word104

def jump (s p : Bool) (r : Rail) : Rail :=
  if p then (if s then r.prev else r.next) else r

def previous (s p a : Bool) (r : Rail) : Rail :=
  jump (!s) (if a then p else !p) r

theorem jump_back (s p : Bool) (r : Rail) : jump s p (jump (!s) p r) = r := by
  cases s <;> cases p <;> cases r <;> rfl

def shift (s p : Bool) (r : Rail) : Int :=
  1 - 134 * ((r.val - (if p then sign s else 0))/3) - 12*sign s

def lag (s p a : Bool) (r : Rail) : Int :=
  if a then shift s p (jump (!s) p r) else -shift (!s) (!p) r

theorem lag_bound (s p a : Bool) (r : Rail) : -128 ≤ lag s p a r ∧ lag s p a r ≤ 128 := by
  cases s <;> cases p <;> cases a <;> cases r <;> decide

def send (s p : Bool) (f : Ports Int) : Ports Int :=
  fun a r => (f (!a) (previous s p a r)).map (· + lag s p a r)

namespace Word
variable (w : Word)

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

private theorem cell_step (a : Rail) (s p : Bool) (t : Int) (r : Rail) :
    Drift.SameClass vector (move (cell a t r) (towards s p))
      (cell a (t-sign s) (jump s p r)) := by
  rw [same_cell, rail_eq]
  cases s <;> cases p <;> cases r <;>
    simp [move, layer, weight, cell, towards, Rail.val, jump, Rail.next, Rail.prev, sign] <;> omega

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

private theorem successor (s p : Bool) (r : Rail) {i : Nat} (hi : i < w.P)
    (hr : rail w.anchor (wordPos w.read i) = r) (ho : outDir w.read i = towards s p)
    (hk : Drift.succ w.P i ≠ w.cut) :
    w.clock (Drift.succ w.P i) = w.clock i + shift s p r := by
  obtain ⟨he, hl⟩ := w.advance s p r hr ho
  have lim := w.cap
  have cut := w.cut_lt
  by_cases h : i+1 < w.P
  · have hs : Drift.succ w.P i = i+1 := Nat.mod_eq_of_lt h
    rw [hs] at hk ⊢
    unfold clock aliasTime
    split <;> split <;> rw [he,hl] <;> unfold shift <;> omega
  · have hp : i+1 = w.P := by omega
    have hs : Drift.succ w.P i = 0 := by
      change (i+1)%w.P = 0
      rw [hp, Nat.mod_self]
    rw [hs] at hk ⊢
    have ha : wordPos w.read (i+1) = vector := hp.symm ▸ w.drift
    have hb : wordPos w.read 0 = (0,0) := rfl
    rw [ha] at he hl
    have hlift : w.lift vector = w.lift (0,0) + 1 := by
      unfold vector lift
      simp only
      omega
    have hz : layer vector = layer (0,0) := rfl
    rw [hlift] at he
    rw [hz] at hl
    unfold clock aliasTime
    rw [hb]
    split <;> split <;> unfold shift <;> omega

private theorem block (s p : Bool) (t : Int) (r : Rail) :
    let ins := Delay.arrive vector w.P w.read (cell w.anchor (t-sign s) (jump s p r)) (towards s p)
    let outs := Delay.depart vector w.P w.read (cell w.anchor t r) (towards s p)
    (ins.map w.clock).length = (outs.map w.clock).length ∧
    (t-sign s ≠ w.cutLayer → ins.map w.clock = (outs.map w.clock).map (· + shift s p r)) := by
  have hf := Delay.matched w.ok.1 w.drift nz (cell_step w.anchor s p t r)
  dsimp only
  constructor
  · simp only [← hf, List.length_map]
  intro hcut
  rw [← hf, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hj : Drift.succ w.P i ∈ Delay.arrive vector w.P w.read
      (cell w.anchor (t-sign s) (jump s p r)) (towards s p) := by
    rw [← hf]
    exact List.mem_map_of_mem hi
  have hj' := (w.ids_iff (t:=t-sign s) (r:=jump s p r) |>.mp (List.mem_filter.mp hj).1).2.1
  have hne : Drift.succ w.P i ≠ w.cut := by
    intro h
    rw [h] at hj'
    exact hcut hj'.symm
  obtain ⟨hi, ho⟩ := List.mem_filter.mp hi
  obtain ⟨hi, _, hr⟩ := (w.ids_iff (t:=t) (r:=r)).mp hi
  exact w.successor s p r hi hr (of_decide_eq_true ho) hne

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
  simp only [pins, ports, port, row, List.filter_map, List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i hi
  change ((alpha w.read i == s) == true) = _
  rw [← (w.axes i t (w.ids_iff.mp hi).2.1).1]
  cases h : inDir w.read i <;> cases s <;> simp [alpha,h,Direction.horizontal,towards]

theorem pin_out (s : Bool) (t : Int) (r : Rail) :
    w.pins (!s) t false r = ((w.ids t r).filter
      fun i => decide (outDir w.read i = towards s (parity t))).map w.clock := by
  simp only [pins, ports, port, row, List.filter_map, List.map_map]
  apply congrArg (List.map w.clock)
  apply List.filter_congr
  intro i hi
  change ((beta w.read i == !s) == true) = _
  rw [← (w.axes i t (w.ids_iff.mp hi).2.1).2]
  cases h : outDir w.read i <;> cases s <;> simp [beta,h,Direction.horizontal,towards]

private theorem forward (s : Bool) (t : Int) (r : Rail) :
    (w.pins s (t - sign s) true (jump s (parity t) r)).length =
      (w.pins (!s) t false r).length ∧
    (t - sign s ≠ w.cutLayer →
      w.pins s (t - sign s) true (jump s (parity t) r) =
        (w.pins (!s) t false r).map (· + shift s (parity t) r)) := by
  rw [pin_in, pin_out, parity_step, Bool.not_not]
  exact w.block s (parity t) t r

theorem counts (s : Bool) (t : Int) (a : Bool) (r : Rail) :
    (w.pins s (t - sign s) a r).length =
      ((ports false (w.row s t)) (!a) (previous s (parity t) a r)).length := by
  rw [opposite]
  cases a
  · have h := (w.forward (!s) (t-sign s) r).1
    have hs : t - sign s - sign (!s) = t := by cases s <;> simp [sign] <;> omega
    rw [hs, parity_step, Bool.not_not] at h
    exact h.symm
  · have h := (w.forward s t (jump (!s) (parity t) r)).1
    rw [jump_back] at h
    exact h

theorem step (s : Bool) (t : Int) (ht : t ≠ w.cutLayer) (ht' : t - sign s ≠ w.cutLayer) :
    w.pins s (t - sign s) = send s (parity t) (ports false (w.row s t)) := by
  rw [opposite]
  funext a r
  cases a
  · have h := (w.forward (!s) (t - sign s) r).2
    have hs : t - sign s - sign (!s) = t := by cases s <;> simp [sign] <;> omega
    rw [hs, parity_step, Bool.not_not] at h
    specialize h ht
    simp only [send, previous, lag, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, h, List.map_map]
    symm
    have eq (d : Int) : ((fun x => x + -d) ∘ (fun x => x + d)) = id := by
      funext x; simp only [Function.comp_apply, id_eq]; omega
    rw [eq, List.map_id]
  · have h := (w.forward s t (jump (!s) (parity t) r)).2 ht'
    rw [jump_back] at h
    exact h

end Word
end LangtonsAnt.RankPorts.Triad

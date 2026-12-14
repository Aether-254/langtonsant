import QuarterTurns

/-!
# Charging the visible ports and unseen turns

Use the larger of the horizontal and vertical residue sums. A
nominal charge of 2 or 3 concentrated on a single port in each
axis cannot be the true count: that would repeat the same corner
without alternating. In that case charge the next residue lift.
-/
namespace LangtonsAnt.ReadClock.Quadrant
open BoardTrace AxialCurrent DiagonalStrip

def price (r : Direction → Nat) : Nat :=
  let k := paired r
  if 2 ≤ k ∧ k < 4 ∧ (r .west = 0 ∨ r .east = 0) ∧ (r .south = 0 ∨ r .north = 0)
  then k+4 else k

private theorem concentrated {s : State} {n : Nat} {p : Point}
    (hm : (port s p .west n % 4 = 0 ∨ port s p .east n % 4 = 0))
    (hv : (port s p .south n % 4 = 0 ∨ port s p .north n % 4 = 0))
    (hc : 2 ≤ (visitTimes s p n).length) :
    4 ≤ (visitTimes s p n).length := by
  apply Classical.byContradiction
  intro hn
  have := port_axes s p n
  obtain ⟨i,hi⟩ : ∃ i, port s p (hdg i) n = 0 := by
    rcases hm with hm|hm
    · exact ⟨false,show port s p .west n = 0 by omega⟩
    · exact ⟨true,show port s p .east n = 0 by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, port s p (vdg j) n = 0 := by
    rcases hv with hv|hv
    · exact ⟨false,show port s p .south n = 0 by omega⟩
    · exact ⟨true,show port s p .north n = 0 by omega⟩
  have := empty_pair s p i j n hi hj
  omega

def fee (s : State) (c : Board) (xs : List Point) (p : Point) : Nat :=
  price (readPort p s (frame s c xs) xs)

theorem fee_run (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) (p : Point) :
    let k := fee s (run s n).board xs p
    localReading s (run s n).board xs p ≤ k ∧ k ≤ (visitTimes s p n).length ∧
    k%4 = (visitTimes s p n).length%4 := by
  have h := paired_bounds p s n hd hc
  dsimp only [fee,price]
  split
  · rename_i hx
    obtain ⟨ha,hb,hm,hv⟩ := hx
    rw [port_run .west _ s n hd hc,port_run .east _ s n hd hc] at hm
    rw [port_run .south _ s n hd hc,port_run .north _ s n hd hc] at hv
    have hh := concentrated hm hv (Nat.le_trans ha h.1)
    omega
  · exact ⟨h.2.2,h.1,h.2.1⟩

def portDebt (s : State) (c : Board) (xs ys : List Point) : Nat :=
  (ys.map (fee s c xs)).sum

def portLower (s : State) (c : Board) (xs ys : List Point) : Nat :=
  let k := portDebt s c xs ys
  k + ((elapsed s c xs + 16 - k%16)%16)

theorem port_sum (s : State) (n : Nat) {xs ys : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) :
    debt s (run s n).board xs ys ≤ portDebt s (run s n).board xs ys ∧
    portDebt s (run s n).board xs ys ≤ (ys.map fun p => (visitTimes s p n).length).sum := by
  unfold debt portDebt
  induction ys with
  | nil => simp
  | cons p ys ih =>
    have hp := fee_run s n hd hc p
    simp only [List.map_cons,List.sum_cons]
    exact ⟨Nat.add_le_add hp.1 ih.1,Nat.add_le_add hp.2.1 ih.2⟩

theorem portLower_run (s : State) (n : Nat) {xs ys : List Point}
    (hd : xs.Nodup) (hc : Covers s.board (run s n).board xs) (hy : ys.Nodup) :
    let k := portLower s (run s n).board xs ys
    lowerTime s (run s n).board xs ys ≤ k ∧ k ≤ n ∧ k%16 = n%16 := by
  have h := port_sum (ys := ys) s n hd hc
  have := probe_bound s n hy
  dsimp only [portLower,lowerTime]
  rw [elapsed_run s n hd hc]
  omega

end LangtonsAnt.ReadClock.Quadrant

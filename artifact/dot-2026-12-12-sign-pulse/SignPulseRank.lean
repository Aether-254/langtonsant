import OnsetTable

/-!
# A small upper barrier for the contact cutoff

Only the published guide coordinates are used. Rank 288 is a
sentinel, not a bound on when the ant might visit that site.
-/

namespace LangtonsAnt.SignTrace.Pulse
open LangtonsAnt.Onset (guide rowX rowY phase_digits coordinate)

def point (i k : Nat) : Point :=
  ((rowX i:Int)-4-2*k,(rowY i:Int)-8-2*k)

def pos (j : Nat) := point (j%104) (j/104)

def rank (q : Point) : Nat :=
  if 0≤q.1 then 0
  else if q.1= -1 then
    if q.2= -3 then 183 else if q.2= -4 then 182 else 0
  else if q.1= -2 then
    if q.2= -3 then 184 else if q.2= -4 then 185
    else if q.2= -6 then 285 else if q.2= -7 then 284 else 0
  else if q.1= -3 ∧ q.2= -5 then 287
  else if q.1= -3 ∧ q.2= -6 then 286
  else if -4≤q.1 ∧ -3≤q.2 then 0 else 288

theorem site (j : Nat) : (run guide j).pos=pos j := by
  have he := coordinate (j:=j%104) (Nat.mod_lt _ (by decide)) (j/104)
  rw [Nat.mul_comm,Nat.mod_add_div] at he
  exact he

theorem far (i k : Nat) (hi : i<104) (hk : 4≤k) : rank (point i k)=288 := by
  have he : rowX i≤6 := (phase_digits ⟨i,hi⟩).2
  have hw : (point i k).1< -4 := by unfold point;dsimp only;omega
  rw [rank]
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  split
  · omega
  rfl

end LangtonsAnt.SignTrace.Pulse

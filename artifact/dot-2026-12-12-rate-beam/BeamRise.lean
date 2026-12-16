import BeamClock

/-!
# A repeated untagged phase locks to one moving side without a second-axis premise
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

/-- Marks every 2q ticks, not necessarily all the marks of the view. -/
def Spokes (v : View) (t q N : Nat) := ∀ i≤N, v.front (t+tick q i)

def launch (t q : Nat) := t+tick q q+1

variable {v : View} {t q N i : Nat}

theorem Spokes.yaw (h : Spokes v t q N) : Spokes v.yaw t q N :=
  fun i hi => (v.yaw_front _).mpr (h i hi)

theorem same_axis (v : View) (t q i : Nat) :
    (v.facing (t+tick q i)).horizontal=(v.facing t).horizontal := by
  have h := (paired_travel v.s (t+1) (q*i)).1
  rw [←Nat.mul_assoc,Nat.add_right_comm] at h
  exact h

theorem Spokes.gain (h : Spokes v t q N) (hq : 0<q)
    (hd : (v.facing t).horizontal=true) (hi : i≤N) :
    i≤v.spanX (t+tick q i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have he := v.progress_step (h i (by omega)) ((same_axis v t q i).trans hd)
    have hh := ih (by omega)
    rw [tick_succ]
    exact Nat.le_trans (by omega : i+1≤v.spanX (t+tick q i+1)) (v.span_mono (by omega))

/-- Switching from east to west would cross the old width plus two
new exterior cells in only q horizontal steps. -/
theorem persist (hw : q≤v.spanX t) (h : v.front t) (h' : v.front (t+2*q))
    (hd : v.facing t=.east) : v.facing (t+2*q)=.east := by
  have hh := (paired_travel v.s (t+1) q).1
  rw [Nat.add_right_comm t 1] at hh
  change (v.facing (t+2*q)).horizontal=(v.facing t).horizontal at hh
  rw [hd] at hh
  have hx := v.travel_x (show t+1≤t+2*q+1 by omega)
  have hl := v.nested (show t≤t+2*q by omega)
  have he := (v.east_at h hd).1
  have hn := v.head_in t
  rw [View.span_eq] at hw
  have aux (d : Direction) (ha : d.horizontal=true) : d=.east ∨ d=.west := by
    cases d <;> simp [Direction.horizontal] at *
  rcases aux _ hh with hc|hc
  · exact hc
  have hb := (v.west_at h' hc).1
  omega

theorem Spokes.facing (h : Spokes v t q N) (hq : 0<q)
    (hd : v.facing (t+tick q q)=.east) (hi : q+i≤N) :
    v.facing (t+tick q (q+i))=.east := by
  have ha : (v.facing t).horizontal=true := by rw [←same_axis v t q q,hd];rfl
  induction i with
  | zero => exact hd
  | succ i ih =>
    rw [←Nat.add_assoc,tick_succ,←Nat.add_assoc]
    have hm := h (q+i+1) (by omega)
    rw [tick_succ,←Nat.add_assoc] at hm
    exact persist (Nat.le_trans (by omega : q≤q+i) (h.gain hq ha (by omega)))
      (h (q+i) (by omega)) hm (ih (by omega))

theorem Spokes.posts (h : Spokes v t q (q+N)) (hq : 0<q) (hl : v.Legit)
    (hd : v.facing (t+tick q q)=.east) :
    Posts (run v.s (launch t q)) q N := by
  have hs (i : Nat) : run (run v.s (launch t q)) (tick q i) =
      run v.s (t+tick q (q+i)+1) := by
    rw [←run_add,launch,tick_add];congr 1;omega
  have hx (i : Nat) (hi : i≤N) :=
    v.east_at (h (q+i) (by omega)) (h.facing hq hd (i:=i) (by omega))
  constructor
  · intro i hi
    rw [hs]
    exact h.facing hq hd (by omega)
  · intro i hi p hp
    rw [hs] at hp ⊢
    apply View.blank_corner hl
    left
    rwa [←(hx i hi).1]
  intro i hi
  rw [hs,hs]
  change v.x (t+tick q (q+i)+1)<v.x (t+tick q (q+(i+1))+1)
  have hm := v.nested (show t+tick q (q+i)+1≤t+tick q (q+(i+1)) by
    rw [←Nat.add_assoc q,tick_succ];omega)
  have ha := (hx i (by omega)).2.1
  have hb := (hx (i+1) hi).1
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.yaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.same_axis
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.gain
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.persist
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.facing
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.posts

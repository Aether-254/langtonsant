import BeamForever

/-!
# How a single historical wall delays a translating scalar trajectory
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

/-- Maximum on the closed interval of state times [t,t+P]. -/
def crown (x : Nat → Int) (t P : Nat) : Int :=
  edge (fun i => x (t+i)) (x t) P

variable {x : Nat → Int} {m b : Int} {U t P : Nat}

theorem edge_crown (x : Nat → Int) (b : Int) (t P : Nat) :
    edge x b (t+P)=max (edge x b t) (crown x t P) := by
  induction P with
  | zero =>
    have := edge_ge x b t
    simp only [crown,edge,Nat.add_zero]
    omega
  | succ p ih =>
    unfold crown at *
    rw [←Nat.add_assoc,edge,ih,edge,Nat.add_assoc]
    omega

theorem crown_attained (x : Nat → Int) (t P : Nat) :
    ∃ i≤P, crown x t P=x (t+i) := by
  induction P with
  | zero => exact ⟨0,by omega,by simp [crown,edge]⟩
  | succ p ih =>
    obtain ⟨i,hi,he⟩ := ih
    unfold crown at *
    rw [edge,he]
    by_cases h : x (t+i)≤x (t+(p+1))
    · exact ⟨p+1,by omega,by omega⟩
    exact ⟨i,by omega,by omega⟩

theorem under_crown (x : Nat → Int) (t : Nat) {i : Nat} (hi : i≤P) :
    x (t+i)≤crown x t P :=
  Int.le_trans (edge_ge (fun j => x (t+j)) (x t) i) (edge_mono _ _ hi)

theorem crown_next (h : ∀ j≥U, x (j+P)=x j+m) (ht : U≤t) :
    crown x (t+P) P=crown x t P+m := by
  obtain ⟨i,hi,he⟩ := crown_attained x t P
  obtain ⟨j,hj,hf⟩ := crown_attained x (t+P) P
  have ha := under_crown x t hj
  have hb := under_crown x (t+P) hi
  rw [Nat.add_right_comm,h _ (by omega)] at hf hb
  omega

/-- On this axis a nonpositive drift is always ready. A positive drift
requires that the previous translated block already reached the wall. -/
def Ready (x : Nat → Int) (b : Int) (t P : Nat) (m : Int) :=
  0<m → edge x b t≤crown x t P

theorem ready_iff_touch : Ready x b t P m ↔
    (0<m → ∃ i≤P, x (t+i)=edge x b (t+P)) := by
  unfold Ready
  rw [edge_crown]
  constructor
  · intro h hm
    obtain ⟨i,hi,he⟩ := crown_attained x t P
    have := h hm
    exact ⟨i,hi,by omega⟩
  rintro h hm
  obtain ⟨i,hi,he⟩ := h hm
  have := under_crown x t hi
  omega

theorem edge_gain (h : ∀ j≥U, x (j+P)=x j+m) (ht : U≤t) (b : Int) :
    edge x b (t+P+P)≤edge x b (t+P)+max m 0 ∧
    (edge x b (t+P+P)=edge x b (t+P)+max m 0 ↔ Ready x b t P m) := by
  rw [edge_crown x b (t+P),crown_next h ht,edge_crown x b t]
  unfold Ready
  omega

theorem advance_edge (h : ∀ j≥U, x (j+P)=x j+m) (hp : 0<P) (ht : U+P≤t)
    (he : edge x b (t+P)=edge x b t+max m 0) :
    ∀ n≥t, edge x b (n+P)=edge x b n+max m 0 := by
  intro n hn
  induction hn with
  | refl => exact he
  | @step n hn ih =>
    have hs : t≤n := hn
    have hh := Int.le_trans (edge_ge x b (n+1-P)) (edge_mono x b (show n+1-P≤n by omega))
    have hx := h (n+1-P) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hx
    rw [show n+1+P=n+P+1 by omega,edge,ih,show n+P+1=n+1+P by omega,h _ (by omega),edge]
    omega

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.edge_crown
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.crown_attained
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.under_crown
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.crown_next
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.ready_iff_touch
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.edge_gain
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.advance_edge

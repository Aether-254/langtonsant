import BeamCrown

/-!
# Exact visible displacement by axis, including the first possible full block
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

open Span

def Reached (s : State) (a b : Int) (t P : Nat) (m : Int) :=
  Ready (fun j => (run s j).pos.1) b t P m ∧
  Ready (fun j => -(run s j).pos.1) (-a) t P (-m)

variable {s : State} {U t P : Nat} {w : Point} {a b : Int}

theorem shifts (h : HighwayFrom s U P w) :
    (∀ n≥U, (run s (n+P)).pos.1=(run s n).pos.1+w.1) ∧
    ∀ n≥U, -(run s (n+P)).pos.1= -(run s n).pos.1+ -w.1 := by
  have hx (n : Nat) (hn : U≤n) : (run s (n+P)).pos.1=(run s n).pos.1+w.1 :=
    congrArg Prod.fst (h n hn).1
  exact ⟨hx,fun n hn => by rw [hx n hn];omega⟩

theorem growth (h : HighwayFrom s U P w) (ht : U≤t) (a b : Int) :
    rise s a b (t+P) P≤w.1.natAbs ∧
    (rise s a b (t+P) P=w.1.natAbs ↔ Reached s a b t P w.1) := by
  have he := edge_gain (x:=fun j => (run s j).pos.1) (shifts h).1 ht b
  have hw := edge_gain (x:=fun j => -(run s j).pos.1) (shifts h).2 ht (-a)
  have hx := head s a b (t+P)
  have h1 := edge_mono (fun j => (run s j).pos.1) b (Nat.le_add_right (t+P) P)
  have h2 := edge_mono (fun j => -(run s j).pos.1) (-a) (Nat.le_add_right (t+P) P)
  unfold Reached
  rw [←he.2,←hw.2]
  unfold rise width eastEnd westEnd at *
  omega

theorem full_growth (h : HighwayFrom s U P w) (hp : 0<P) (ht : U≤t)
    (hr : Reached s a b t P w.1) :
    ∀ n≥t+P, width s a b (n+P)=width s a b n+w.1.natAbs := by
  have he := edge_gain (x:=fun j => (run s j).pos.1) (shifts h).1 ht b
  have hw := edge_gain (x:=fun j => -(run s j).pos.1) (shifts h).2 ht (-a)
  intro n hn
  have h₁ := advance_edge (shifts h).1 hp (by omega) (he.2.mpr hr.1) n hn
  have h₂ := advance_edge (shifts h).2 hp (by omega) (hw.2.mpr hr.2) n hn
  have hx := head s a b n
  unfold width eastEnd westEnd at *
  omega

theorem axis_period (h : HighwayFrom s U P w) (hp : 0<P) (ht : U≤t)
    (hr : Reached s a b t P w.1) : AxisClock s a b (t+P) P := by
  intro n hn
  have hh := full_growth h hp ht hr
  have hv := hh (n+1) (by omega)
  rw [Nat.add_right_comm,width_step,width_step,hh n hn] at hv
  cases hc : newColumn s a b n <;> cases hd : newColumn s a b (n+P) <;>
    simp [hc,hd] at hv <;> first | rfl | omega

theorem reached_of_growth (h : HighwayFrom s U P w) (ht : U+P≤t)
    (hr : 0<rise s a b t P) : Reached s a b t P w.1 := by
  have he := edge_gain (x:=fun j => (run s j).pos.1) (shifts h).1 (t:=t-P) (by omega) b
  have hw := edge_gain (x:=fun j => -(run s j).pos.1) (shifts h).2 (t:=t-P) (by omega) (-a)
  rw [Nat.sub_add_cancel (by omega)] at he hw
  have hh := edge_crown (fun j => (run s j).pos.1) b t P
  have hj := edge_crown (fun j => -(run s j).pos.1) (-a) t P
  unfold rise width eastEnd westEnd at hr
  constructor <;> intro hm <;> omega

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.shifts
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.growth
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.full_growth
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.axis_period
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.reached_of_growth

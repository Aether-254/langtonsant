import SillGate

/-!
# Immediate two-mark launch at a clear pivot
-/
namespace LangtonsAnt.Pigment.Sill
open Palette Ledger Bight
open Buoy (place)
set_option maxHeartbeats 770000
variable {f g : FiniteState} {r : Direction} {o : Point} {T N R : Nat}

theorem Echo.clock (e : Echo g T r o) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom g.toState (T+290) 104 v ∧
      StandardHighwayFrom g.toState (T+392) v := by
  apply Keel.clocked
  intro k
  have p := Kite.signal Kite.checked.2.1 k
  have u := e (290+k+1) (290+k) (by omega)
  rw [view,normalize_readColor] at u
  unfold readColor at p u ⊢
  rw [←run_add] at p u
  rw [←run_add,Nat.add_assoc]
  exact u.trans p

theorem Hinge.flight (z : Hinge f T r o) (e : Echo (Bight.add f r o) T r o) (k : Nat) :
    (run (Bight.add f r o).toState (T+k)).pos=place r o (run Kite.starter.toState k).pos := by
  rw [depart r o (Bight.add f r o).toState T k,(Fuse.route z.copied.1 z.copied.2 (e k)).1]

theorem Hinge.stays (z : Hinge f T r o) (e : Echo (Bight.add f r o) T r o) (k : Nat) :
    Bight.level r o≤Bight.level r (run (Bight.add f r o).toState (T+k)).pos := by
  rw [z.flight e,shifted]
  have h := Kite.protected_run Kite.checked.1 Kite.checked.2.1 k
  omega

theorem Hinge.exposed (z : Hinge f T r o) (e : Echo (Bight.add f r o) T r o) :
    (run (Bight.add f r o).toState (T+3)).pos=place r o (1,0) ∧
    (run (Bight.add f r o).toState (T+39)).pos=place r o (1,2) := by
  have a := Kite.checked.2.2.2.2
  rw [z.flight e,z.flight e,placed a.1,placed a.2.1]
  exact ⟨rfl,rfl⟩

theorem Hinge.extension (z : Hinge f T r o) (e : Echo (Bight.add f r o) T r o)
    (b : 2*(radius f:Int)<Bight.level r o) (n : N≤T) (a : 2*(R:Int)≤Bight.level r o) :
    Dock.Extension f (Bight.add f r o) N R 2 := by
  obtain ⟨v,d,_,s⟩ := e.clock
  refine ⟨⟨Bight.patch r o,rfl,rfl,Bight.unique ..,?_⟩,
    by simp [Bight.add,Bight.patch,pair],Bight.distinct b,
    ⟨rfl,rfl,shorten z.same.reads n⟩,⟨_,v,d,s⟩⟩
  intro p h
  refine ⟨absent b (Int.le_of_lt (beyond h)),outer h a,?_⟩
  obtain ⟨q,y,rfl⟩ := List.mem_map.mp h
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at y
  rcases y with rfl|rfl
  · exact ⟨T+3,by omega,(z.exposed e).1⟩
  exact ⟨T+39,by omega,(z.exposed e).2⟩

theorem Hinge.install (z : Hinge f T r o) (h : Probe) (c : Clear f T r o)
    (b : 2*(radius f:Int)<Bight.level r o) (n : N≤T) (a : 2*(R:Int)≤Bight.level r o) :
    Dock.Extension f (Bight.add f r o) N R 2 :=
  z.extension ((z.exact b h).mpr c) b n a

#print axioms Echo.clock
#print axioms Hinge.flight
#print axioms Hinge.stays
#print axioms Hinge.exposed
#print axioms Hinge.extension
#print axioms Hinge.install
end LangtonsAnt.Pigment.Sill

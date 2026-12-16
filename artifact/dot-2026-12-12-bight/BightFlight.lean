import BightPair

/-!
# Handoff to KITE, with all subsequent queries protected

A charged view can be supplied by the eight-step return. The
transfer lemmas do not require the flight to be a first highway.
-/
namespace LangtonsAnt.Pigment.Bight
open Palette Ledger
open Buoy (place)
set_option maxHeartbeats 770000
variable {f g : FiniteState} {r : Direction} {o p : Point} {t T N R : Nat}

structure Charged (g : FiniteState) (T : Nat) (r : Direction) (o : Point) : Prop where
  origin : (view r o g.toState T).pos=(0,0)
  facing : (view r o g.toState T).dir=.east
  half : ∀ p, 0≤weight p →
    (view r o g.toState T).board p=Kite.starter.toState.board p

theorem Edge.charge (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o) :
    Charged (add f r o) (t+8) r o :=
  ⟨(e.returned b).1,(e.returned b).2,fun _ w => e.half b w⟩

theorem Charged.trace (c : Charged g T r o) (k : Nat) :
    Fuse.Same (view r o g.toState T) Kite.starter.toState k := by
  apply (Fuse.cylinder (s:=view r o g.toState T) (t:=Kite.starter.toState)
    c.origin c.facing).mpr
  exact fun i _ => c.half _ (Kite.protected_run Kite.checked.1 Kite.checked.2.1 i)

theorem Charged.location (c : Charged g T r o) (k : Nat) :
    (run g.toState (T+k)).pos=place r o (run Kite.starter.toState k).pos := by
  rw [depart r o g.toState T k,(Fuse.route c.origin c.facing (c.trace k)).1]

theorem Charged.stays (c : Charged g T r o) (k : Nat) :
    level r o≤level r (run g.toState (T+k)).pos := by
  have h := Kite.protected_run Kite.checked.1 Kite.checked.2.1 k
  rw [c.location,shifted]
  omega

theorem Charged.timing (c : Charged g T r o) :
    (run g.toState (T+3)).pos=place r o (1,0) ∧
    (run g.toState (T+39)).pos=place r o (1,2) := by
  have h := Kite.checked.2.2.2.2
  rw [c.location,c.location,←FiniteState.toState_run,←FiniteState.toState_run]
  exact ⟨congrArg (place r o) h.1,congrArg (place r o) h.2.1⟩

theorem Charged.colors (c : Charged g T r o) (k : Nat) :
    readColor g.toState (T+k)=readColor Kite.starter.toState k := by
  have h := c.trace (k+1) k (by omega)
  rw [view,normalize_readColor] at h
  unfold readColor at h ⊢
  rwa [run_add]

theorem Charged.clock (c : Charged g T r o) :
    ∃ v, DiagonalDrift v ∧ HighwayFrom g.toState (T+290) 104 v ∧
      StandardHighwayFrom g.toState (T+392) v := by
  apply Keel.clocked
  intro k
  have p := Kite.signal Kite.checked.2.1 k
  have h := c.colors (290+k)
  unfold readColor at p h ⊢
  rw [←run_add] at p
  rw [←run_add,Nat.add_assoc]
  exact h.trans p

theorem Charged.ext (c : Charged (add f r o) T r o)
    (m : Match f (add f r o) T) (b : 2*(radius f:Int)<level r o)
    (n : N≤T) (a : 2*(R:Int)≤level r o) :
    Dock.Extension f (add f r o) N R 2 := by
  obtain ⟨v,d,_,z⟩ := c.clock
  refine ⟨⟨patch r o,rfl,rfl,unique ..,?_⟩,
    by simp [add,patch,pair],distinct b,⟨rfl,rfl,shorten m.reads n⟩,⟨_,v,d,z⟩⟩
  intro p h
  refine ⟨absent b (Int.le_of_lt (beyond h)),outer h a,?_⟩
  obtain ⟨q,y,rfl⟩ := List.mem_map.mp h
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at y
  rcases y with rfl|rfl
  · exact ⟨T+3,by omega,c.timing.1⟩
  exact ⟨T+39,by omega,c.timing.2⟩

theorem Edge.flight (e : Edge f.toState t r o) (b : 2*(radius f:Int)<level r o) :
    (run (add f r o).toState (t+11)).pos=place r o (1,0) ∧
    (run (add f r o).toState (t+47)).pos=place r o (1,2) ∧
    ∃ v, DiagonalDrift v ∧ HighwayFrom (add f r o).toState (t+298) 104 v ∧
      StandardHighwayFrom (add f r o).toState (t+400) v := by
  have c := e.charge b
  exact ⟨c.timing.1,c.timing.2,c.clock⟩

#print axioms Edge.charge
#print axioms Charged.trace
#print axioms Charged.location
#print axioms Charged.stays
#print axioms Charged.timing
#print axioms Charged.colors
#print axioms Charged.clock
#print axioms Charged.ext
#print axioms Edge.flight
end LangtonsAnt.Pigment.Bight

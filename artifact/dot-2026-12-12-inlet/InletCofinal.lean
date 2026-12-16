import InletBridge

/-!
# Cofinal position witnesses and the exclusion alternative

No hypothesis of eventual standardness is used. This is not a
proof that records of the indicated kind exist cofinally.
-/
namespace LangtonsAnt.Pigment.Inlet
open Palette Bight
open Buoy (place)
set_option maxHeartbeats 770000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {t i N R : Nat}

def Seen (s : State) (t : Nat) (r : Direction) (o : Point) :=
  ∃ i, i+4<t ∧ (run s i).pos=place r o (-2,0)

def Frequent (s : State) :=
  ∀ K : Nat, ∃ t r o, (K:Int)<Bight.level r o ∧ Record s t r o ∧ Seen s t r o

theorem Record.install (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o)
    (u : Seen f.toState t r o) (n : N≤t+8) (a : 2*(R:Int)≤Bight.level r o) :
    Dock.Extension f (Bight.add f r o) N R 2 :=
  ((z.trigger b).mpr u).install (by omega) n a

theorem cofinal : Frequent f.toState ↔ Cofinal f.toState := by
  constructor
  · intro a K
    obtain ⟨t,r,o,b,z,u⟩ := a (K+2*radius f+2)
    exact ⟨t,r,o,by omega,(z.trigger (by omega)).mpr u⟩
  intro a K
  obtain ⟨t,r,o,b,e⟩ := a (K+2*radius f+2)
  have p : norm f.pos≤radius f := norm_le (s:=f) (List.mem_cons_self ..)
  have z := Edge.record e (e.late (N:=0) (by omega))
  exact ⟨t,r,o,by omega,z,(z.trigger (by omega)).mp e⟩

theorem Frequent.direct (a : Frequent f.toState) : Quay.Direct f 2 :=
  (cofinal.mp a).direct

theorem Frequent.crest (a : Frequent f.toState) (h : Quay.Live f) :
    Tide.crest (Strata.trace f)≤f.black.length+2 := a.direct.bound h

theorem Arrival.delay (e : Arrival s t) (l : i<t) (h : (run s i).pos=(-2,0)) :
    i+4≤t := by
  obtain ⟨n,q⟩ := Nat.le.dest e.late
  rw [Nat.add_comm] at q
  subst t
  have x : i≠n := by intro v;rw [v,e.back_three.1] at h;contradiction
  have y : i≠n+1 := by intro v;rw [v,e.back_two.1] at h;contradiction
  have z : i≠n+2 := by intro v;rw [v,e.back_one.1] at h;contradiction
  omega

theorem exclusion (a : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ t r o, (K:Int)<Bight.level r o → Record f.toState t r o →
      ∀ i<t, (run f.toState i).pos=place r o (-2,0) → i+4=t := by
  obtain ⟨K,h⟩ := obstructed a
  refine ⟨K+2*radius f+2,?_⟩
  intro t r o b z i l p
  have d : 2*(radius f:Int)+2<Bight.level r o := by omega
  have g := (z.arrival d).delay l ((here ..).mp p)
  have u : ¬i+4<t := fun v => h t r o (by omega) ((z.trigger d).mpr ⟨i,v,p⟩)
  omega

#print axioms Record.install
#print axioms cofinal
#print axioms Frequent.direct
#print axioms Frequent.crest
#print axioms Arrival.delay
#print axioms exclusion
end LangtonsAnt.Pigment.Inlet

import GraftRing
import GraftSchedule

/-!
# Every added mark is active

The last first use occurs exactly 77 steps after departure, so
78 additional reads suffice and 77 do not.
-/
namespace LangtonsAnt.Pigment.Graft
open Palette Fourteen Seal Ledger
set_option maxHeartbeats 850000
variable {s : State} {K t i k N : Nat} {r : Direction} {Y : Int} {f : FiniteState}
  {u : Nat × Nat}

theorem queries (a : Exit s K t r Y) (h : Track (rotateState r (run s t))) :
    (run s (t+i)).pos=mark K r Y u ↔ (puppet i).1=Seal.offset u.1 u.2 := by
  have b := (h.follows i).1
  rw [rotate_run] at b
  change rotatePoint r (run (run s t) i).pos=addPoint (rotatePoint r (run s t).pos) _ at b
  rw [a.edge] at b
  have e : ∀ p q : Point, p=q ↔ rotatePoint r p=rotatePoint r q := by
    intro p q
    exact ⟨congrArg _,fun v => by simpa using congrArg (rotatePoint (inverseRotation r)) v⟩
  rw [e,run_add,b,forward]
  simp only [addPoint,site,seedPoint,Seal.offset,Prod.mk.injEq]
  constructor
  · intro z
    apply Prod.ext <;> simp only <;> omega
  intro z
  rw [z]
  omega

def First (s : State) (p : Point) (k : Nat) :=
  (run s k).pos=p ∧ ∀ j<k, (run s j).pos≠p

theorem Installation.first (a : Installation f K t r Y) (m : (u,k)∈schedule) :
    First (plant f K r Y).toState (mark K r Y u) (t+k) := by
  obtain ⟨_,v,b⟩ := at_schedule m
  refine ⟨(queries a.patched a.future).mpr v,?_⟩
  intro j z
  by_cases e : j<t
  · exact a.patched.clear (right_of ..) _ e
  obtain ⟨l,rfl⟩ := Nat.le.dest (show t≤j by omega)
  exact fun q => b l (by omega) ((queries a.patched a.future).mp q)

theorem Installation.used (a : Installation f K t r Y) :
    ∀ p∈extra K r Y, Seen (plant f K r Y) (t+78) p := by
  intro p h
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
  rw [←schedule_ok.1] at m
  obtain ⟨⟨u,k⟩,z,rfl⟩ := List.mem_map.mp m
  have d := (at_schedule z).1
  exact ⟨_,Nat.add_lt_add_left d t,(a.first z).1⟩

theorem Installation.last (a : Installation f K t r Y) :
    ∃ p∈extra K r Y, ¬Seen (plant f K r Y) (t+77) p := by
  have e : ((0,3),77)∈schedule := by decide
  refine ⟨mark K r Y (0,3),member.mpr (by decide),?_⟩
  rintro ⟨k,l,m⟩
  exact (a.first e).2 k l m

theorem Installation.coverage (a : Installation f K t r Y) (p : Covered f N) (u : N≤t) :
    Covered (plant f K r Y) (t+78) := by
  intro x h
  rcases List.mem_append.mp h with b|b
  · obtain ⟨k,l,e⟩ := p x b
    exact ⟨k,by omega,(a.preserved.pose (by omega : k≤t)).1.trans e⟩
  exact a.used _ b

#print axioms queries
#print axioms Installation.first
#print axioms Installation.used
#print axioms Installation.last
#print axioms Installation.coverage
end LangtonsAnt.Pigment.Graft

import SkiffFlight
import SkiffData

/-!
# Verified fixed edit

At a fresh first record the three measured counts are equivalent
to matching this particular local start for the first 54 reads,
or forever. No assertion is made about other launches.
-/
namespace LangtonsAnt.Pigment.Skiff
open Palette Ledger Inlet Sluice
open Buoy (place)
set_option maxHeartbeats 890000
variable {f : FiniteState} {r : Direction} {o : Point} {t N R : Nat}

theorem High.exact_tape (z : High f t r o) :
    Need (profile f.toState t r o) ↔ Running f t r o :=
  z.criterion checked

theorem High.exact_window (z : High f t r o) :
    Need (profile f.toState t r o) ↔
      Fuse.Same (localState f t r o) starter.toState 54 :=
  z.exact_tape.trans (test_iff checked z.frame)

theorem High.separate (z : High f t r o) (h : Need (profile f.toState t r o)) :
    ¬Seen f.toState t r o ∧ ¬Sill.Vacant f.toState t r o := by
  have u := fun a => disjoint h ((open_iff z.record z.margin).mpr a)
  exact ⟨fun v => u (.inl v),fun v => u (.inr v)⟩

theorem High.flight (z : High f t r o) (h : Need (profile f.toState t r o)) :
    Match f (edit f r o) (t+20) ∧
    readColor f.toState (t+20)=false ∧ readColor (edit f r o).toState (t+20)=true ∧
    FirstAt (edit f r o) (t+20) (place r o (0,2)) ∧
    FirstAt (edit f r o) (t+110) (place r o (-3,5)) ∧
    ∃ v, DiagonalDrift v ∧ HighwayFrom (edit f r o).toState (t+255) 104 v ∧
      StandardHighwayFrom (edit f r o).toState (t+357) v := by
  have e := z.exact_tape.mp h
  have v := z.visits checked e
  have c := z.changed checked e
  exact ⟨z.preserved checked e,c.1,c.2,v.1,v.2,phase checked e⟩

theorem High.install (z : High f t r o) (h : Need (profile f.toState t r o))
    (n : N≤t+20) (b : 2*(R:Int)<Bight.level r o+2) :
    Dock.Extension f (edit f r o) N R 2 := by
  obtain ⟨m,_,_,u,v,w,d,_,q⟩ := z.flight h
  refine ⟨⟨patch r o,rfl,rfl,Skiff.unique ..,?_⟩,by simp [edit,patch,pair],z.unique,
    ⟨rfl,rfl,shorten m.reads n⟩,⟨_,w,d,q⟩⟩
  intro p a
  have x := level a
  have y := Bight.bounded r p
  refine ⟨z.unused a,by omega,?_⟩
  obtain ⟨p,l,rfl⟩ := List.mem_map.mp a
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl
  · exact ⟨t+20,by omega,u.1⟩
  exact ⟨t+110,by omega,v.1⟩

#print axioms High.exact_tape
#print axioms High.exact_window
#print axioms High.separate
#print axioms High.flight
#print axioms High.install
end LangtonsAnt.Pigment.Skiff

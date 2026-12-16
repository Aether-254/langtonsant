import HarborPrefix
import HarborData

/-!
# Verified finite-rim pivot launch

No restriction is imposed on distant points of the pivot's
boundary line. The height margin includes the original head.
-/
namespace LangtonsAnt.Pigment.Harbor
open Palette
open Buoy (place)
open Inlet (Record)
set_option maxHeartbeats 820000
variable {f : FiniteState} {r : Direction} {o : Point} {t N R : Nat}

theorem protected_run (j : Nat) : 0≤weight (run starter.toState j).pos := by
  rcases (checked.safe j).1.region with h|h|h|h
  · omega
  all_goals rw [h];decide

theorem anchor : StandardHighwayFrom starter.toState 1095 (2,2) := by
  obtain ⟨g,v,q⟩ := checked
  have h := (Keel.entered q.2.2).1
  rw [←v.out] at h
  exact Graft.exact_anchor h

theorem active : Quay.Live starter := by
  refine ⟨by decide,37,?_⟩
  intro p m
  simp only [starter,pair,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨3,by decide,checked.marks.1⟩
  exact ⟨36,by decide,checked.marks.2.1⟩

theorem price : Strata.Minimal 3 (Strata.trace starter) := active.min

theorem differs : ¬Fuse.Same Kite.starter.toState starter.toState 37 := by
  intro v
  have y := (Fuse.cylinder (s:=Kite.starter.toState) (t:=starter.toState) rfl rfl).mp
    v 36 (by decide)
  rw [checked.marks.2.1] at y
  exact (by decide : Kite.starter.toState.board (2,4)≠starter.toState.board (2,4)) y

theorem exact_record (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+2<Bight.level r o) :
    Echo (edited f r o) (t-2) r (Sill.pivot r o) ↔ Free f.toState t r o :=
  checked.record z b

theorem flight (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o)
    (u : Free f.toState t r o) :
    Ledger.Match f (edited f r o) (t+1) ∧
    readColor f.toState (t+1)=false ∧ readColor (edited f r o).toState (t+1)=true ∧
    First (edited f r o) (t+1) (place r o (0,-1)) ∧
    First (edited f r o) (t+34) (place r o (1,3)) ∧
    ∃ v, DiagonalDrift v ∧ HighwayFrom (edited f r o).toState (t+991) 104 v ∧
      StandardHighwayFrom (edited f r o).toState (t+1093) v :=
  checked.flight z b u

theorem install (z : Record f.toState t r o) (b : 2*(radius f:Int)+2<Bight.level r o)
    (u : Free f.toState t r o) (n : N≤t+1) (v : 2*(R:Int)+2≤Bight.level r o) :
    Dock.Extension f (edited f r o) N R 2 :=
  checked.install z b u n v

#print axioms protected_run
#print axioms anchor
#print axioms active
#print axioms price
#print axioms differs
#print axioms exact_record
#print axioms flight
#print axioms install
end LangtonsAnt.Pigment.Harbor

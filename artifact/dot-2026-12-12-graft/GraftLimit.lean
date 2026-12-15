import GraftDensity
import ChronicleTopology

/-!
# Unrestricted finite standard streams are dense among all physical tapes

The topology fixes a finite initial segment of reads. No universal
standardness conclusion is needed.
-/
namespace LangtonsAnt.Pigment.Graft
open Ledger Strata Chronicle
set_option maxHeartbeats 700000
variable {x : Stream} {C N : Nat}

def Roads : Family := Good (fun y => ∃ d, Cap d y)

theorem words (p : Physical x) (h : price x N≤C) : Local x N C :=
  local_cap.mpr ⟨_,⟨board x N,h,rfl⟩,physical_iff.mp p N⟩

theorem at_price (p : Physical x) (N : Nat) :
    ∃ z, Good (Exact (price x N+14)) z ∧ Near z x N :=
  local_extension (words p (Nat.le_refl _))

theorem roads_dense : closure Roads=Physical := by
  funext x
  apply propext
  constructor
  · intro h
    apply physical_iff.mpr
    intro n
    obtain ⟨_,⟨⟨_,f,_,rfl⟩,_⟩,b⟩ := h n
    exact valid_of_near (s:=f.toState) b
  intro p n
  obtain ⟨z,⟨⟨g,_,_,e,v⟩,a⟩,u⟩ := at_price p n
  exact ⟨z,⟨⟨_,g,Nat.le_of_eq e,v⟩,a⟩,u⟩

theorem roads_perfect_limit : derive Roads=Physical := by
  funext x
  apply propext
  constructor
  · intro h
    have a := adherent h
    rwa [roads_dense] at a
  intro h n
  have a : derive Physical x := by rwa [perfect]
  obtain ⟨y,p,k,b⟩ := a n
  obtain ⟨i,d⟩ : ∃ i, y i≠x i := by
    apply Classical.byContradiction
    exact fun u => b (funext fun i => Classical.byContradiction fun e => u ⟨i,e⟩)
  obtain ⟨z,q,w⟩ := (show closure Roads y by rwa [roads_dense]) (n+i+1)
  exact ⟨z,q,(w.short (by omega)).trans k,
    fun e => d ((w i (by omega)).symm.trans (congrFun e i))⟩

#print axioms words
#print axioms at_price
#print axioms roads_dense
#print axioms roads_perfect_limit
end LangtonsAnt.Pigment.Graft

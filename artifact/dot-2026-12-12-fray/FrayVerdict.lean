import FraySparse
import FrayPadding

/-!
# Dense factor or prefix coverage is impossible for a sound CFG

A single missed collision-free balanced word makes every longer
physical realization containing that word impossible for the
grammar to spell. In particular, the failure persists at every
longer horizon with enough initial marks.
-/
namespace LangtonsAnt.Pigment.Wicker.Fray
open Ledger
set_option maxHeartbeats 700000
variable {α : Type} {g : Grammar α} {P : List Bool → Prop} {w : List Bool}

theorem missing (ok : Sound g.spells) :
    ∃ w : List Bool, w.length=144*reach g.weight+32 ∧
      SimpleHalf w ∧ ¬Factor g.spells w := by
  obtain ⟨x,_,m⟩ := omitted ok
  exact ⟨_,length ..,payload_good ..,m⟩

theorem factor_obstruction (ok : Sound P)
    (dense : ∀ w, SimpleHalf w → Factor P w) : ¬ContextFree P := by
  rintro ⟨α,g,p⟩
  obtain ⟨x,_,u,v⟩ := missing (g:=g) (fun y e => ok _ ((p y).mp e))
  obtain ⟨a,b,t⟩ := dense x u
  exact v ⟨a,b,(p _).mpr t⟩

theorem prefix_obstruction (ok : Sound P)
    (dense : ∀ w, SimpleHalf w → ∃ z, P (w++z)) : ¬ContextFree P := by
  apply factor_obstruction ok
  intro w t
  obtain ⟨z,p⟩ := dense w t
  exact ⟨[],z,p⟩

theorem rejected {M c : Nat} {f : FiniteState}
    (b : ¬Factor P w) (p : Padded w M c f) : ¬P (tape f.toState M) := by
  obtain ⟨z,e⟩ := p.extends_word
  rw [e]
  exact fun v => b ⟨[],z,v⟩

theorem forever (ok : Sound g.spells) :
    ∃ w : List Bool, w.length=144*reach g.weight+32 ∧ SimpleHalf w ∧
      ∀ M c : Nat, w.length≤M → w.length≤2*c →
        ∃ f, Padded w M c f ∧ ¬g.spells (tape f.toState M) := by
  obtain ⟨w,l,t,u⟩ := missing ok
  refine ⟨w,l,t,?_⟩
  intro M c e d
  obtain ⟨f,h⟩ := pad (within t d) e
  exact ⟨f,h,rejected u h⟩

theorem roadblock (ok : Sound g.spells) :
    ∃ f : FiniteState, f.black.Nodup ∧ frame f ∧ f.black.length=72*reach g.weight+16 ∧
      ∀ M≥144*reach g.weight+32, ¬g.spells (tape f.toState M) := by
  obtain ⟨w,e,h,d⟩ := missing ok
  have a := (Gloss.sound h.1).1
  refine ⟨model w,distinct _,⟨rfl,rfl⟩,?_,?_⟩
  · change Prism.dark w=_
    have t := h.2.2
    omega
  intro M v
  obtain ⟨k,rfl⟩ := Nat.le.dest (show w.length≤M by omega)
  rw [Gloss.split_tape,a]
  exact fun t => d ⟨[],_,t⟩

#print axioms missing
#print axioms factor_obstruction
#print axioms prefix_obstruction
#print axioms rejected
#print axioms forever
#print axioms roadblock
end LangtonsAnt.Pigment.Wicker.Fray

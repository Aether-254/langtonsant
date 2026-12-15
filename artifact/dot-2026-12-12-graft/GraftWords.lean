import GraftLimit

/-!
# Any physical read prefix also has a finite standard completion
-/
namespace LangtonsAnt.Pigment.Graft
open Ledger Strata
set_option maxHeartbeats 600000
variable {w : List Bool} {N C R : Nat}

theorem budgeted (h : w∈Gloss.dictionary N C) :
    ∃ g : FiniteState, frame g ∧ g.black.Nodup ∧ g.black.length=C+14 ∧
      tape g.toState N=w ∧ EventuallyStandard g.toState := by
  obtain ⟨f,d,l,x,y,t⟩ := Gloss.exact_count.mp h
  obtain ⟨g,p⟩ := distant f N 0
  refine ⟨g,⟨p.agreement.pos.trans x,p.agreement.dir.trans y⟩,p.cleanList d,
    ?_,(tape_eq.mpr p.agreement.reads).trans t,p.result⟩
  rw [p.exactPrice,l]

theorem unrestricted :
    (∃ s : State, tape s N=w) ↔
    ∃ g : FiniteState, frame g ∧ g.black.Nodup ∧
      g.black.length=(model w).black.length+14 ∧
      tape g.toState N=w ∧ EventuallyStandard g.toState := by
  constructor
  · rintro ⟨s,rfl⟩
    have h := Chronicle.valid_of_near (s:=s) (Near.refl _ N)
    exact budgeted (Gloss.at_most.mpr ⟨model (tape s N),Nat.le_refl _,word_eq.mpr h⟩)
  rintro ⟨g,_,_,_,e,_⟩
  exact ⟨g.toState,e⟩

theorem only_read {P : List Bool → Prop}
    (h : ∀ g : FiniteState, frame g → g.black.Nodup →
      EventuallyStandard g.toState → ∀ n, P (tape g.toState n)) (s : State) (n : Nat) :
    P (tape s n) := by
  obtain ⟨g,f,d,_,a,b⟩ := (unrestricted (N:=n) (w:=tape s n)).mp ⟨s,rfl⟩
  exact a ▸ h g f d b n

#print axioms budgeted
#print axioms unrestricted
#print axioms only_read
end LangtonsAnt.Pigment.Graft

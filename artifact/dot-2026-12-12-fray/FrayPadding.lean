import WickerCaps

/-!
# One extension horizon, padding outside its entire query set

Extra marks are absent from every query at times 0 through M−1
on both the least realization and the padded one. No claim is made
about queries at or after time M.
-/
namespace LangtonsAnt.Pigment.Wicker.Fray
open Ledger
set_option maxHeartbeats 800000
variable {w : List Bool} {M c : Nat} {f : FiniteState}

structure Padded (w : List Bool) (M c : Nat) (f : FiniteState) : Prop where
  horizon : w.length≤M
  nodup : f.black.Nodup
  price : f.black.length=c
  origin : frame f
  initial : tape f.toState w.length=w
  full : Match (model w) f M
  retains : (model w).black ⊆ f.black
  hidden : ∀ p∈f.black, p∉(model w).black → ¬Seen f M p ∧ ¬Seen (model w) M p

theorem pad (good : w∈Gloss.dictionary w.length c) (enough : w.length≤M) :
    ∃ f, Padded w M c f := by
  obtain ⟨r,d⟩ := Gloss.sound good
  obtain ⟨f,u,v,h⟩ := Scribe.fill (distinct w) M d
  have start : frame f := ⟨h.pos,h.dir⟩
  have e : tape f.toState w.length=w :=
    (tape_eq.mpr (shorten h.reads enough)).trans r
  refine ⟨f,enough,u,v,start,e,h,?_,?_⟩
  · intro p t
    have a := on_frame start w.length p
    rw [e] at a
    exact (a.mp t).2
  intro p a b
  have dark : ¬Seen (model w) M p := by
    rintro ⟨k,y,rfl⟩
    have z := (Fuse.cylinder (s:=f.toState) (t:=(model w).toState)
      h.pos h.dir).mp h.reads k y
    exact b ((decide_eq_decide.mp z).mp a)
  refine ⟨?_,dark⟩
  rintro ⟨k,y,t⟩
  exact dark ⟨k,y,(h.pose (Nat.le_of_lt y)).1.symm.trans t⟩

theorem Padded.full_tape (p : Padded w M c f) :
    tape f.toState M=tape (model w).toState M := tape_eq.mpr p.full.reads

theorem Padded.extends_word (p : Padded w M c f) :
    ∃ z, tape f.toState M=w++z := by
  obtain ⟨k,e⟩ := Nat.le.dest p.horizon
  subst M
  exact ⟨_,by rw [Gloss.split_tape,p.initial]⟩

#print axioms pad
#print axioms Padded.full_tape
#print axioms Padded.extends_word
end LangtonsAnt.Pigment.Wicker.Fray

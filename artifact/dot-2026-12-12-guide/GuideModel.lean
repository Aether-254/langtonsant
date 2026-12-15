import ScribeMinimax

/-!
# A finite-injury reconstruction of the complete read stream

The changing model uses the north-facing frame at the origin.
Equality of models below concerns states, not a particular list order.
-/
namespace LangtonsAnt.Pigment.Guide
open Ledger Scribe Fuse
set_option maxHeartbeats 0
variable {n k : Nat} {f : FiniteState}

def draft (f : FiniteState) (n : Nat) := model (tape f.toState n)
def errors (f : FiniteState) (n : Nat) := loss online f.toState n

theorem stable_cost (h : n≤k) (u : errors f k≤errors f n) :
    (draft f k).toState=(draft f n).toState := by
  obtain ⟨p,_,a⟩ := least f n
  obtain ⟨q,_⟩ := least f k
  apply a.fixed (distinct _) (g:=draft f k)
  · unfold draft;rw [realized,realized];exact u
  · rfl
  · rfl
  intro i l
  exact (q i (Nat.lt_of_lt_of_le l h)).trans (p i l).symm

theorem next (f : FiniteState) (n : Nat) :
    (draft f (n+1)).toState=(draft f n).toState ↔ online f.toState n=readColor f.toState n := by
  constructor
  · intro e
    have a : readColor (draft f (n+1)).toState n=readColor f.toState n :=
      (least f (n+1)).1 n (Nat.lt_succ_self n)
    rw [e] at a
    unfold online guess
    rw [show (tape f.toState n).length=n by simp [tape]]
    exact a
  intro h
  apply stable_cost (Nat.le_succ n)
  simp [errors,loss,h]

theorem capped (f : FiniteState) (k : Nat) : errors f k≤f.black.length :=
  Scribe.upper _ _

theorem eventual (f : FiniteState) :
    ∃ n, ∀ k≥n, (draft f k).toState=(draft f n).toState := by
  let spare (d : Nat) := ∃ m, errors f m+d=f.black.length
  obtain ⟨d,⟨n,e⟩,a⟩ := exists_first_nat spare ⟨f.black.length,0,Nat.zero_add _⟩
  refine ⟨n,fun k h => stable_cost h ?_⟩
  have u := capped f k
  have i : ¬f.black.length-errors f k<d :=
    fun l => a _ l ⟨k,by omega⟩
  omega

theorem identified (f : FiniteState) :
    ∃ n, EqualReads (draft f n).toState f.toState ∧
      ∀ k≥n, (draft f k).toState=(draft f n).toState := by
  obtain ⟨n,e⟩ := eventual f
  refine ⟨n,?_,e⟩
  intro i
  rw [←e (n+i+1) (by omega)]
  exact (least f (n+i+1)).1 i (by omega)

#print axioms stable_cost
#print axioms next
#print axioms capped
#print axioms eventual
#print axioms identified
end LangtonsAnt.Pigment.Guide

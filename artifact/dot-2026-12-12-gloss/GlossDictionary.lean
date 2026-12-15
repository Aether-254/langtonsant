import GlossWords
import GlossVolume

/-!
# Exact finite dictionaries of physically attainable color words

Enumerate exception patterns and filter by one deterministic replay.
The dictionary has no walls, pose range, period or support-radius bound.
The same dictionary works for at most C and exactly C black cells.
-/
namespace LangtonsAnt.Pigment.Gloss
open Ledger Scribe
set_option maxHeartbeats 0
variable {n C : Nat} {xs : List Bool}

def legal (xs : List Bool) : Bool := tape (model xs).toState xs.length == xs

def dictionary (n C : Nat) := (book guess n C).filter legal

theorem sound (h : xs∈dictionary n C) :
    tape (model xs).toState n=xs ∧ (model xs).black.length≤C := by
  obtain ⟨p,l⟩ := List.mem_filter.mp h
  unfold legal at l
  rw [beq_iff_eq,width p] at l
  refine ⟨l,?_⟩
  have q := realized (model xs) n
  rw [l] at q
  rw [q,←mem_tape,l]
  exact p

theorem completeness (f : FiniteState) (u : f.black.length≤C) (n : Nat) :
    tape f.toState n∈dictionary n C := by
  apply List.mem_filter.mpr
  refine ⟨(mem_tape _ _ _).mpr (Nat.le_trans (Scribe.upper _ _) u),?_⟩
  unfold legal
  rw [beq_iff_eq,show (tape _ n).length=n by simp [tape]]
  exact tape_eq.mpr (least f n).1

theorem at_most :
    xs∈dictionary n C ↔ ∃ f : FiniteState, f.black.length≤C ∧ tape f.toState n=xs := by
  constructor
  · intro h
    obtain ⟨m,p⟩ := sound h
    exact ⟨model xs,p,m⟩
  rintro ⟨f,u,rfl⟩
  exact completeness f u n

theorem exact_count :
    xs∈dictionary n C ↔ ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=C ∧
      f.pos=(0,0) ∧ f.dir=.north ∧ tape f.toState n=xs := by
  constructor
  · intro h
    obtain ⟨m,p⟩ := sound h
    obtain ⟨f,d,c,k⟩ := fill (distinct xs) n p
    exact ⟨f,d,c,k.pos,k.dir,(tape_eq.mpr k.reads).trans m⟩
  rintro ⟨f,_,c,_,_,rfl⟩
  exact completeness f (Nat.le_of_eq c) n

theorem unique (n C : Nat) : (dictionary n C).Nodup :=
  (nodup guess n C).filter _

theorem ceiling (n C : Nat) : (dictionary n C).length≤volume n C := by
  rw [←length guess]
  exact (unique n C).length_le_of_subset (fun _ h => (List.mem_filter.mp h).1)

theorem polynomial (n C : Nat) : (dictionary n C).length≤(n+1)^C :=
  Nat.le_trans (ceiling _ _) (Gloss.upper _ _)

#print axioms sound
#print axioms completeness
#print axioms at_most
#print axioms exact_count
#print axioms unique
#print axioms ceiling
#print axioms polynomial
end LangtonsAnt.Pigment.Gloss

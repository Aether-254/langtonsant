import GlossDictionary

/-!
# A local degree bound after any observed history

With d initially black sites discovered by the history, the number
of distinct possible continuations over the next k reads is bounded by
the Pascal volume of radius C−d. Histories need not be shown realizable.
-/
namespace LangtonsAnt.Pigment.Gloss
open Ledger Scribe
set_option maxHeartbeats 0
variable {n k C : Nat} {xs ys : List Bool}

def following (xs : List Bool) (ys : List Bool) := guess (xs++ys)
def cost (xs : List Bool) := (model xs).black.length

theorem split_tape (s : State) (n k : Nat) :
    tape s (n+k)=tape s n ++ tape (run s n) k := by
  induction k with
  | zero => simp [tape]
  | succ k ih =>
    rw [←Nat.add_assoc,tape_succ,ih,tape_succ,List.append_assoc]
    unfold readColor
    rw [←run_add]

theorem continued (f : FiniteState) (n k C : Nat) :
    tape (run f.toState n) k ∈ book (following (tape f.toState n)) k C ↔
      loss online f.toState (n+k)≤cost (tape f.toState n)+C := by
  unfold cost
  rw [realized]
  induction k generalizing C with
  | zero => simp [book,tape]
  | succ k ih =>
    rw [tape_succ,←Nat.add_assoc,loss,online,split_tape f.toState n k]
    have e : readColor (run f.toState n) k=readColor f.toState (n+k) := by
      unfold readColor
      rw [←run_add]
    rw [e,←following]
    cases C with
    | zero =>
      rw [book,ending,ih]
      have inc := Scribe.mono online f.toState (Nat.le_add_right n k)
      cases r : readColor f.toState (n+k) <;>
        cases p : following (tape f.toState n) (tape (run f.toState n) k) <;> simp <;> omega
    | succ c =>
      rw [book,List.mem_append,ending,ending,ih,ih]
      cases r : readColor f.toState (n+k) <;>
        cases p : following (tape f.toState n) (tape (run f.toState n) k) <;> simp <;> omega

def after_ (xs : List Bool) (k C : Nat) :=
  (book (following xs) k (C-cost xs)).filter fun ys =>
    decide (xs++ys ∈ dictionary (xs.length+k) C)

theorem extension :
    ys∈after_ xs k C ↔ ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=C ∧
      f.pos=(0,0) ∧ f.dir=.north ∧ tape f.toState xs.length=xs ∧
      tape (run f.toState xs.length) k=ys := by
  rw [after_,List.mem_filter,decide_eq_true_eq,exact_count]
  constructor
  · rintro ⟨_,f,d,u,p,a,t⟩
    rw [split_tape] at t
    have l := congrArg (List.take xs.length) t
    have r := congrArg (List.drop xs.length) t
    have q : (tape f.toState xs.length).length=xs.length := by simp [tape]
    rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at l
    rw [l] at r
    refine ⟨f,d,u,p,a,l,?_⟩
    simpa using r
  rintro ⟨f,d,u,p,a,l,r⟩
  refine ⟨?_,f,d,u,p,a,by rw [split_tape,l,r]⟩
  rw [←r]
  have t := (continued f xs.length k (C-cost xs)).mpr
    (by have b := Scribe.upper f (xs.length+k);rw [l];omega)
  rw [l] at t
  exact t

theorem distinct_after (xs : List Bool) (k C : Nat) : (after_ xs k C).Nodup :=
  (nodup _ _ _).filter _

theorem budget (xs : List Bool) (k C : Nat) : (after_ xs k C).length≤volume k (C-cost xs) := by
  rw [←length (following xs)]
  exact (distinct_after xs k C).length_le_of_subset (fun _ h => (List.mem_filter.mp h).1)

theorem degree (xs : List Bool) (k C : Nat) : (after_ xs k C).length≤(k+1)^(C-cost xs) :=
  Nat.le_trans (budget _ _ _) (Gloss.upper _ _)

#print axioms continued
#print axioms extension
#print axioms distinct_after
#print axioms budget
#print axioms degree
end LangtonsAnt.Pigment.Gloss

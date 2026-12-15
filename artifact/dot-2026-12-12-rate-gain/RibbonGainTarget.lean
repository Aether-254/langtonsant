import RibbonErrors
import RecordRigidity

/-!
# All-zero baseline and disjoint translates of the target

A phase-p comparison of length n has M=marks p n target events,
so M is the Hamming loss of an all-zero word. The second result
uses only the four residues, not a physical ant assumption.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain

open Signal

variable {P Q K : Nat}

def marks : Nat → Nat → Nat := count pulse

theorem count_cycle (f : Nat → Bool) (h : ∀ i, f (i+K)=f i) (p : Nat) :
    count f p K=count f 0 K := by
  have hx : count f K p=count f 0 p := by
    unfold count
    congr 1
    apply List.filter_congr
    intro j _
    rw [Nat.zero_add,Nat.add_comm,h]
  have hh := count_add f 0 p K
  rw [Nat.add_comm p K,count_add,Nat.zero_add,Nat.zero_add,hx,Nat.add_comm (count f 0 K)] at hh
  exact Nat.add_left_cancel hh.symm

theorem full (p : Nat) : marks p 104=4 := by
  unfold marks
  rw [count_cycle pulse (by intro i;simp only [pulse,show (i+104)%104=i%104 by omega])]
  decide +kernel

theorem marks_add (p n m : Nat) : marks p (n+m)=marks p n+marks (p+n) m :=
  count_add pulse p n m

theorem marks_bound (p n : Nat) : n≤26*marks p n+103 ∧ 26*marks p n≤n+103 := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hl : 104≤n
    · have hh := ih (n-104) (by omega) (p+104)
      rw [show n=104+(n-104) by omega,marks_add,full]
      omega
    by_cases he : n=0
    · subst n;rw [show marks p 0=0 from rfl];omega
    have hx := marks_add p n (104-n)
    rw [show n+(104-n)=104 by omega,full] at hx
    omega

def Apart (Q : Nat) := ∀ i, beat i → ¬ beat (i+Q)

private def offset (P : Nat) : Prop :=
  P%104=0 ∨ P%104=10 ∨ P%104=14 ∨ P%104=33 ∨ P%104=43 ∨ P%104=47 ∨
  P%104=57 ∨ P%104=61 ∨ P%104=71 ∨ P%104=90 ∨ P%104=94

private theorem paired {i : Nat} (hi : beat i) (hj : beat (i+P)) : offset P := by
  have he : P%104=(((i+P)%104+104-i%104)%104) := by omega
  rcases hi with a|a|a|a <;> rcases hj with b|b|b|b
  all_goals
    rw [b,a] at he
    unfold offset
    rw [he]
    decide

theorem apart (hp : ¬104∣P) : Apart P ∨ Apart (3*P) := by
  by_cases hd : offset P
  · right
    intro i hi hj
    have ht := paired hi hj
    rw [Nat.dvd_iff_mod_eq_zero] at hp
    rcases hd with h|h|h|h|h|h|h|h|h|h|h
    · exact hp h
    all_goals
      unfold offset at ht
      rw [Nat.mul_mod,h] at ht
      exact (by decide : ¬_) ht
  left
  exact fun _ hi hj => hd (paired hi hj)

theorem apart_shift (hp : ¬104∣P) : ∃ Q≤3*P, P∣Q ∧ Apart Q := by
  rcases apart hp with h|h
  · exact ⟨P,by omega,Nat.dvd_refl _,h⟩
  exact ⟨3*P,Nat.le_refl _,Nat.dvd_mul_left _ _,h⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.count_cycle
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.full
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.marks_add
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.marks_bound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.apart
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.apart_shift

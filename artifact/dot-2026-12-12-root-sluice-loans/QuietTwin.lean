import QuietLoan

/-!
# Two simultaneous white-to-black queries with equal time residues

The signed checkerboard stripe invariant supplies two black
points at a crossed, initially white stripe. The cases where
they stay untouched and where both must return are separated.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Loans
open Scars (Scar Anchor Pale)
open BoardTrace (coord Between)
open RangePower.Root.Phase (hue same_hue)
open RangePower.Root.Duo.HueClock (congruent)

def Fresh (s : State) (b : Bool) (X : Int) := ∀ p, coord b p=X → s.board p=false
def Cross (s : State) (b : Bool) (X : Int) (n : Nat) :=
  Between X (coord b s.pos) (coord b (run s n).pos)

structure Pair (s : State) (b : Bool) (X : Int) (i k : Nat) : Prop where
  distinct : (run s i).pos≠(run s k).pos
  left : coord b (run s i).pos=X
  right : coord b (run s k).pos=X
  checker : checkerSign (run s i).pos=checkerSign (run s k).pos
  residue : i%4=k%4

structure Returns (s : State) (b : Bool) (X : Int) (n i k j l : Nat) : Prop where
  earlier : Pair s b X i k
  later : Pair s b X j l
  first : Loan s n i j
  second : Loan s n k l

variable {s : State} {b : Bool} {X : Int} {n i k j l : Nat}

theorem along {p q : Point} (hx : coord b p=coord b q)
    (he : checkerSign p=checkerSign q) : hue p=hue q := by
  apply (same_hue p q).mpr
  unfold checkerSign at he
  cases b <;> simp only [coord,ite_true,Bool.false_eq_true,ite_false] at hx <;>
    split at he <;> split at he <;> omega

theorem equal_phase (hx : coord b (run s i).pos=coord b (run s k).pos)
    (he : checkerSign (run s i).pos=checkerSign (run s k).pos) : i%4=k%4 := by
  have hh := along hx he
  rcases Nat.le_total i k with h|h
  · have ht : (k-i)%4=0 := by
      apply congruent (s:=run s i)
      rw [←run_add,Nat.add_sub_of_le h,hh]
    omega
  · have ht : (i-k)%4=0 := by
      apply congruent (s:=run s k)
      rw [←run_add,Nat.add_sub_of_le h,hh]
    omega

theorem pair (hf : Fresh s b X) (hc : Cross s b X n) :
    ∃ i k, Pair s b X i k ∧ Outstanding s n i ∧ Outstanding s n k := by
  obtain ⟨p,q,hpq,hp,hq,ha,hb,he⟩ := BoardTrace.crossed_white_pair b X s n hc hf
  obtain ⟨i,hi,rfl⟩ := origin (hf p hp) ha
  obtain ⟨k,hk,rfl⟩ := origin (hf q hq) hb
  exact ⟨i,k,⟨hpq,hp,hq,he,equal_phase (hp.trans hq.symm) he⟩,hi,hk⟩

theorem remote (hc : Cross s b X n) (hi : coord b (run s i).pos=X) :
    (run s n).pos≠(run s i).pos := by
  intro he
  unfold Cross Between at hc
  rw [he] at hc
  omega

theorem matching (hp : Pair s b X i k) (hi : Loan s n i j) (hk : Loan s n k l) :
    Pair s b X j l := by
  have he := hi.2.2.2.2.1
  have hu := hk.2.2.2.2.1
  exact ⟨by rw [he,hu];exact hp.distinct,
    by rw [he];exact hp.left,by rw [hu];exact hp.right,
    by rw [he,hu];exact hp.checker,
    (duration hi).symm.trans (hp.residue.trans (duration hk))⟩

theorem returns (h : Pale s) (hf : Fresh s b X) (hc : Cross s b X n) :
    ∃ i k j l, Returns s b X n i k j l := by
  obtain ⟨i,k,hp,hi,hk⟩ := pair hf hc
  obtain ⟨j,hj⟩ := return_of hi (remote hc hp.left) (clears h _)
  obtain ⟨l,hl⟩ := return_of hk (remote hc hp.right) (clears h _)
  exact ⟨i,k,j,l,hp,matching hp hj hl,hj,hl⟩

theorem lasting (hi : Outstanding s n i)
    (ht : ∀ m≥n, (run s m).pos≠(run s i).pos) : Scar s i := by
  refine ⟨hi.2.1,?_⟩
  intro k hk
  by_cases hm : k<n
  · exact hi.2.2 k hk hm
  exact ht k (by omega)

theorem frozen (hf : Fresh s b X) (hc : Cross s b X n)
    (ht : ∀ m≥n, coord b (run s m).pos≠X) :
    ∃ i k, Pair s b X i k ∧ i<n ∧ k<n ∧ Scar s i ∧ Scar s k := by
  obtain ⟨i,k,hp,hi,hk⟩ := pair hf hc
  refine ⟨i,k,hp,hi.1,hk.1,lasting hi ?_,lasting hk ?_⟩
  · exact fun m hm he => ht m hm ((congrArg (coord b) he).trans hp.left)
  · exact fun m hm he => ht m hm ((congrArg (coord b) he).trans hp.right)

end LangtonsAnt.BlackCountBound.Sluice.Loans

import QuietBallotLegal

/-!
# An enumerative code for arbitrary bracket lengths

Order all schedules beginning with an increase before all which
begin with a decrease. At the next step the split is recomputed
from the remaining slots and target counts. The message is a
single ordinal for the whole bracket, not a new answer per time.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot
open HueDecode (Clock Counts channel)

def encode (o : Clock) (B : Counts) (V : Schedule) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let C := channel o a
    let v := encode o B V (a+1) n
    if V (a+1) C=V a C+1 then v else splitAt o (V a) B a n+v

def read (o : Clock) (A B : Counts) (a : Nat) : Nat → Nat → Schedule
  | 0,_,_ => A
  | n+1,v,i =>
    let C := channel o a
    let m := splitAt o A B a n
    if i≤a then A
    else if v<m then read o (up A C) B (a+1) n v i
    else read o (down A C) B (a+1) n (v-m) i

def answer (o : Clock) (A B : Counts) (a n v i : Nat) :=
  HueDecode.sum (read o A B a n v i)

variable {o : Clock} {V : Schedule} {B : Counts} {a n : Nat}

theorem fits (h : Legal o V a n) (hb : V (a+n)=B) :
    encode o B V a n<budget o (V a) B a n := by
  induction n generalizing a with
  | zero =>
    rw [←hb,Nat.add_zero,encode,cost_zero]
    decide
  | succ n ih =>
    have hc := ih h.tail (by rw [show a+1+n=a+(n+1) by omega,hb])
    rw [encode,bill]
    rcases h.head with hu|⟨hp,hd⟩
    · have hh : V (a+1) (channel o a)=V a (channel o a)+1 := by rw [hu];simp [up,put]
      have ht : encode o B V (a+1) n<splitAt o (V a) B a n := by
        rw [splitAt,←hu]
        exact hc
      rw [ite_eq_left hh]
      omega
    have hh : V (a+1) (channel o a)≠V a (channel o a)+1 := by
      rw [hd]
      simp [down,put]
    rw [ite_eq_right hh,ite_eq_right (by omega : V a (channel o a)≠0),←hd]
    omega

theorem recovers (h : Legal o V a n) (hb : V (a+n)=B) (i : Nat) (ha : a≤i) (hz : i≤a+n) :
    read o (V a) B a n (encode o B V a n) i=V i := by
  induction n generalizing a with
  | zero => rw [read,show i=a by omega]
  | succ n ih =>
    rw [read,encode]
    by_cases he : i≤a
    · rw [ite_eq_left he,show i=a by omega]
    rw [ite_eq_right he]
    have hb' : V (a+1+n)=B := by rw [show a+1+n=a+(n+1) by omega,hb]
    have hr := ih h.tail hb' (by omega) (by omega)
    rcases h.head with hu|⟨hp,hd⟩
    · have hh : V (a+1) (channel o a)=V a (channel o a)+1 := by rw [hu];simp [up,put]
      have ht : encode o B V (a+1) n<splitAt o (V a) B a n := by
        rw [splitAt,←hu]
        exact fits h.tail hb'
      rw [ite_eq_left hh,ite_eq_left ht,←hu]
      exact hr
    have hh : V (a+1) (channel o a)≠V a (channel o a)+1 := by
      rw [hd]
      simp [down,put]
    rw [ite_eq_right hh,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left,←hd]
    exact hr

end LangtonsAnt.BlackCountBound.Sluice.HueBallot

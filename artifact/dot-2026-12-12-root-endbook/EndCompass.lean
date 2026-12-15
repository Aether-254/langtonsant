import EndBalance

/-!
# Equal terminal heading

A same-heading segment with nonzero signed turn balance has
absolute balance at least four. Hence it cannot be an unrestricted
maximum-duration segment at any of the site budgets through 18.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Endpoints
open Mouth.Pocket.Ten (rangeSize)

variable {s : State} {m n : Nat}

theorem compass_step (d : Direction) (b : Bool) :
    dirCode (turn b d)%4 = (dirCode d+turnSign b)%4 := by
  cases d <;> cases b <;> decide

theorem compass (s : State) (n : Nat) :
    dirCode (run s n).dir%4 = (dirCode s.dir+wordGrowthInt n (readColor s))%4 := by
  induction n with
  | zero => simp [wordGrowthInt,rightCount,leftCount]
  | succ n ih =>
    rw [run_succ,growth_step]
    have ht := compass_step (run s n).dir ((run s n).board (run s n).pos)
    change dirCode (turn ((run s n).board (run s n).pos) (run s n).dir)%4 = _
    omega

theorem code_inj (a b : Direction) (h : dirCode a%4 = dirCode b%4) : a=b := by
  cases a <;> cases b <;> first | rfl | contradiction | revert h;decide

theorem same (hc : Verified) (hm : m≤18) (ha : rangeSize s (cap m)≤m) :
    (run s (cap m)).dir=s.dir ↔ wordGrowthInt (cap m) (readColor s)=0 := by
  have ht := compass s (cap m)
  have hg := three hc hm ha
  constructor
  · intro he
    rw [he] at ht
    omega
  · intro he
    apply code_inj
    rwa [he,Int.add_zero] at ht

theorem nonzero (hc : Verified) (hm : m≤18)
    (ha : rangeSize s n≤m) (hd : (run s n).dir=s.dir)
    (hg : wordGrowthInt n (readColor s)≠0) :
    n<cap m ∧ n≤chart m ((m-4)/2) := by
  have ht := compass s n
  rw [hd] at ht
  have hx : 4≤(wordGrowthInt n (readColor s)).natAbs := by omega
  refine ⟨?_,Nat.le_trans (gain_clock hc hm ha) (cols hm (by omega))⟩
  apply Nat.lt_of_le_of_ne (range hc hm ha)
  intro he
  subst n
  exact hg ((same hc hm ha).mp hd)

end LangtonsAnt.RangePower.Root.TraceBook.Endpoints

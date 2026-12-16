import QuietMarksIndex

/-!
# Recover difference membership at every queried site

Relative to any one endpoint, XOR the parity of the visits to
the selected site between that endpoint and the desired time.
Each visit parity is computed on the replay, so absolute sites
and the reference colors themselves are unnecessary.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks
open XorArea (support)
open HueDecode (hit)

def toggles (s : State) (j : Nat) : Nat → Bool
  | 0 => false
  | k+1 => if (run s k).pos=(run s j).pos then !(toggles s j k) else toggles s j k

def queryBit (right : Bool) (w u : Word) (j i : Nat) :=
  (entry w u j ^^ toggles (replay w) j (anchor right w.length)) ^^ toggles (replay w) j i

def negative (right : Bool) (w u : Word) (j : Nat) := queryBit right w u j j

variable {s t : State} {a n j k i : Nat} {w : Word}

theorem parity (h : Pattern s t n) (hj : j<n) (hk : k≤n) :
    toggles s j k=toggles t j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [toggles,h k (by omega) j hj,ih (by omega)]

theorem progress (s : State) (k : Nat) (p : Point) :
    mark s (k+1) p=if (run s k).pos=p then !(mark s k p) else mark s k p := by
  by_cases he : (run s k).pos=p
  · subst p
    rw [Bool.eq_iff_iff]
    simp [mark,RankFive.changed]
  rw [ite_eq_right he,mark,mark,decide_eq_decide]
  exact RankFive.fixed (Ne.symm he)

theorem timeline (s : State) (a j i : Nat) :
    mark s (a+i) (run s (a+j)).pos=
      (mark s a (run s (a+j)).pos ^^ toggles (run s a) j i) := by
  induction i with
  | zero => simp [toggles]
  | succ i ih =>
    rw [←Nat.add_assoc,progress,ih,toggles,run_add,run_add]
    split
    · cases mark s a (run (run s a) j).pos <;> cases toggles (run s a) j i <;> rfl
    rfl

theorem membership (h : Pattern (replay w) (run s a) n) (hw : w.length=n)
    (hj : j<n) (hi : i≤n) (right : Bool) :
    queryBit right w (mask s a n right) j i=
      mark s (a+i) (run s (a+j)).pos := by
  have ha : anchor right n≤n := by unfold anchor;split <;> omega
  rw [queryBit,entry_eq h hw hj,hw,parity h hj ha,parity h hj hi,
    timeline s a j (anchor right n),timeline s a j i,
    Bool.xor_assoc (mark s a _) _ _,Bool.xor_self,Bool.xor_false]

theorem sign (h : Pattern (replay w) (run s a) n) (hw : w.length=n)
    (hj : j<n) (right : Bool) :
    negative right w (mask s a n right) j=hit s (a+j) :=
  membership h hw hj (Nat.le_of_lt hj) right

end LangtonsAnt.BlackCountBound.Sluice.HueMarks

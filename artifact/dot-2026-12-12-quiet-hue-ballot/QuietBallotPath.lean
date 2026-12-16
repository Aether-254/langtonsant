import QuietBallotCode

/-!
# No missing ordinals in the abstract counter model

Here a path is only an assignment of four natural counts at each
time subject to the ordered sign rule and its two endpoints.
Every in-range code yields such a path. Nothing requires the
result to come from an ant board.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot
open HueDecode (Clock Counts channel)

def Path (o : Clock) (A B : Counts) (a n : Nat) (V : Schedule) :=
  V a=A ∧ V (a+n)=B ∧ Legal o V a n

variable {o : Clock} {V W : Schedule} {A B D : Counts} {a n v i : Nat}

theorem build (h : Path o D B (a+1) n W) (ha : V a=A)
    (he : ∀ i, a+1≤i → V i=W i) (hd : Move (channel o a) A D) :
    Path o A B a (n+1) V := by
  refine ⟨ha,?_,?_⟩
  · rw [show a+(n+1)=a+1+n by omega,he _ (by omega),h.2.1]
  intro j hj hz
  by_cases ht : j=a
  · subst j
    rw [ha,he _ (by omega),h.1]
    exact hd
  rw [he _ (by omega),he _ (by omega)]
  exact h.2.2 j (by omega) (by omega)

theorem start (o : Clock) (A B : Counts) (a n v : Nat) : read o A B a n v a=A := by
  cases n <;> simp [read]

theorem early (hv : v<splitAt o A B a n) (hi : a+1≤i) :
    read o A B a (n+1) v i=read o (up A (channel o a)) B (a+1) n v i := by
  rw [read,ite_eq_right (by omega : ¬i≤a),ite_eq_left hv]

theorem late (hv : ¬v<splitAt o A B a n) (hi : a+1≤i) :
    read o A B a (n+1) v i=
      read o (down A (channel o a)) B (a+1) n (v-splitAt o A B a n) i := by
  rw [read,ite_eq_right (by omega : ¬i≤a),ite_eq_right hv]

theorem suffix (hv : v<budget o A B a (n+1)) (he : ¬v<splitAt o A B a n) :
    0<A (channel o a) ∧
      v-splitAt o A B a n<budget o (down A (channel o a)) B (a+1) n := by
  rw [bill] at hv
  split at hv <;> omega

theorem materialize (hv : v<budget o A B a n) :
    Path o A B a n (read o A B a n v) := by
  induction n generalizing A a v with
  | zero =>
    have he : A=B := target (Nat.lt_of_le_of_lt (Nat.zero_le _) hv)
    refine ⟨start _ _ _ _ _ _,?_,?_⟩
    · rw [read,he]
    intro j hj hz
    omega
  | succ n ih =>
    by_cases he : v<splitAt o A B a n
    · exact build (ih he) (start _ _ _ _ _ _) (fun _ => early he) (Or.inl rfl)
    have ht := suffix hv he
    exact build (ih ht.2) (start _ _ _ _ _ _) (fun _ => late he) (Or.inr ⟨ht.1,rfl⟩)

end LangtonsAnt.BlackCountBound.Sluice.HueBallot

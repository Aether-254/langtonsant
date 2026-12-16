import OddTwentyThree

/-!
# Every phase of the spacing-23 comparison has a finite obstruction.
-/
namespace LangtonsAnt.FinitePassage.Pulse.Odd

open Span
variable {v : View} {t p n : Nat}

/-- Hamming distance from a train of marks of spacing 23.
Offsets are departure ticks, with comparison phase p at tick t. -/
def errors (v : View) (t p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => errors v t p n + if record v.s v.a v.b v.c v.d (t+n) = decide ((p+n)%23=0)
                              then 0 else 1

theorem errors_add (v : View) (t p m n : Nat) :
    errors v t p (m+n)=errors v t p m+errors v (t+m) (p+m) n := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    rw [←Nat.add_assoc,errors,ih,errors]
    simp only [Nat.add_assoc]

theorem errors_zero :
    errors v t p n=0 ↔ ∀ i<n, v.front (t+i) ↔ (p+i)%23=0 := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    rw [errors,Nat.add_eq_zero_iff,ih]
    have eq : ((if record v.s v.a v.b v.c v.d (t+n)=decide ((p+n)%23=0) then 0 else 1):Nat)=0 ↔
        (v.front (t+n) ↔ (p+n)%23=0) := by
      unfold View.front
      cases hn : record v.s v.a v.b v.c v.d (t+n) <;>
        by_cases hm : (p+n)%23=0 <;> simp [hm]
    rw [eq]
    constructor
    · rintro ⟨h,g⟩ i hi
      by_cases he : i=n
      · rw [he];exact g
      exact h i (by omega)
    exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩

theorem matching_gaps {m : Nat} (h : errors v t p (23*(m+1))=0) :
    ∃ u<23, v.Gaps (t+u) 23 m := by
  let u := (23-p%23)%23
  have hu : u<23 := by unfold u;omega
  have hup : (p+u)%23=0 := by unfold u;omega
  have he := errors_zero.mp h
  refine ⟨u,hu,?_,?_⟩
  · intro i hi
    rw [Nat.add_assoc,he _ (by omega)]
    omega
  · intro i hi j hj
    rw [show t+u+23*i+1+j=t+(u+23*i+1+j) by omega,he _ (by omega)]
    omega

theorem Six.no_long (hc : Six) (hl : v.Legit) (t p : Nat) :
    0<errors v t p 1219 := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨_,_,hp⟩ := matching_gaps (m:=52) h
  exact hc.no_train hl hp

end LangtonsAnt.FinitePassage.Pulse.Odd

#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.errors_add
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.errors_zero
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.matching_gaps
#print axioms LangtonsAnt.FinitePassage.Pulse.Odd.Six.no_long

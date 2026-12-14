import CloudRecurrent
import PeakTogether

/-!
# Fixed connected upper-frequency witnesses, with line requests

Use a single subsequence both for a connected chain of witnesses at
subexponential relative cost, and for the earlier arbitrary line
requests at their own directional budgets.
-/

namespace LangtonsAnt.Occupation
open RangePower (visits)
open RangePower.Patch (Unbounded Rooted Samples visits_le_length toll)

variable {s : State} {p : Point} {L : Nat} {F : Nat → Nat → Prop}

theorem Frequent.unbounded (h : Frequent F s p L) :
    Unbounded (fun T n => F T n ∧ n < L * count s T n p) s p := by
  intro M
  obtain ⟨T,n,hn,hf,hp⟩ := h (L*M+1)
  exact ⟨T,n,⟨hf,hp⟩,Nat.lt_of_mul_lt_mul_left (Nat.lt_trans hn hp)⟩

private theorem mono {a : Nat → Nat} (h : ∀ k, a k < a (k+1)) {i j : Nat} (hi : i ≤ j) :
    a i ≤ a j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he];exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (h _))

private theorem at_least {a : Nat → Nat} (h : ∀ k, a k < a (k+1)) (k : Nat) : k ≤ a k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := h k;omega

theorem Frequent.connected (h : Frequent F s p L) :
    ∃ q : Nat → Point, Rooted p q ∧
      (∀ i, Frequent F s (q i) (L * toll i)) ∧
      ∃ T n : Nat → Nat, (∀ k, n k < n (k+1)) ∧
        ∀ k, F (T k) (n k) ∧ n k < L * count s (T k) (n k) p ∧
          ∀ i ≤ k, n k < L * toll i * count s (T k) (n k) (q i) := by
  obtain ⟨q,T,n,hs⟩ := h.unbounded.sample
  have hh (k i : Nat) (hi : i ≤ k) : n k < L * toll i * count s (T k) (n k) (q i) := by
    rw [Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (hs.member k).2 (Nat.mul_le_mul_left L (hs.compare k i hi))
  refine ⟨q,hs.rooted,?_,T,n,hs.longer,fun k => ⟨(hs.member k).1,(hs.member k).2,hh k⟩⟩
  intro i N
  exact ⟨T (N+i),n (N+i),Nat.le_trans (Nat.le_add_right _ _) (at_least hs.longer _),
    (hs.member _).1,hh _ i (by omega)⟩

theorem Frequent.connected_lines (h : Frequent F s p L) (f : Nat → Request) :
    ∃ (q z : Nat → Point) (T n : Nat → Nat), Rooted p q ∧
      (∀ i, line (f i).1 (z i) = (f i).2) ∧
      (∀ k, n k < n (k+1)) ∧
      ∀ k, F (T k) (n k) ∧ n k < L * count s (T k) (n k) p ∧
        ∀ i ≤ k, count s (T k) (n k) p ≤ toll i * count s (T k) (n k) (q i) ∧
          n k < L * toll i * count s (T k) (n k) (q i) ∧
          n k < budget p L (f i) * count s (T k) (n k) (z i) := by
  obtain ⟨z,U,m,hz,hm,hu⟩ := h.together f
  have ha : Frequent (fun T n => ∃ j, T = U j ∧ n = m j) s p L := by
    intro N
    exact ⟨U N,m N,at_least hm N,⟨N,rfl,rfl⟩,(hu N).2.1⟩
  obtain ⟨q,T,n,hs,hb⟩ := ha.unbounded.sample_above m
  refine ⟨q,z,T,n,hs.rooted,hz,hs.longer,?_⟩
  intro k
  obtain ⟨⟨j,hT,hn⟩,hp⟩ := hs.member k
  have hl : m k < m j := by
    rw [←hn]
    exact Nat.lt_of_lt_of_le (hb k 0 (Nat.zero_le _)) (visits_le_length _ _ _)
  have hj : k < j := Nat.lt_of_not_ge fun hj => Nat.not_le.mpr hl (mono hm hj)
  refine ⟨by rw [hT,hn];exact (hu j).1,hp,?_⟩
  intro i hi
  refine ⟨hs.compare k i hi,?_,?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_left L (hs.compare k i hi))
  · rw [hT,hn]
    exact (hu j).2.2 i (by omega)

end LangtonsAnt.Occupation

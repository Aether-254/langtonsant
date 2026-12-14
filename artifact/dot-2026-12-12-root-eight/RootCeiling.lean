import RootCredit

/-!
# Global bounds by cutting off nonpositive-credit prefixes

All paths with credit positive at every nonempty prefix obey the tested cap.
If an interval has a nonempty prefix carrying nonpositive credit, delete
that prefix and use the same estimate on a strictly shorter interval.
Thus a single root test covers arbitrary sites, times and boards.
-/

namespace LangtonsAnt.RangePower.Root

def Rising (s : State) (p : Point) (a b n : Nat) :=
  ∀ k, 0 < k → k ≤ n → b*k < a*visits s k p

variable {a b K m r c L n : Nat} {s : State} {p : Point}

theorem Rising.root (h : Rising s p a b n) (hn : 0 < n) : s.pos=p := by
  apply Classical.byContradiction
  intro he
  have hu := h 1 (Nat.zero_lt_succ _) hn
  have hz : visits s 1 p = 0 := by simp [visits,DiagonalStrip.visitTimes,List.range_succ,he]
  rw [hz,Nat.mul_zero] at hu
  omega

theorem Rising.bound (h : Rising s p a b n) (hc : rootTest a b K m r=true) :
    visits s n p ≤ r ∧ a*visits s n p ≤ b*n+K := by
  by_cases hn : 0 < n
  · have hs := normalized s p (h.root hn)
    have hl : Alive a b 0 (normalize s.dir p s) n := by
      intro k hk he
      rw [normalized_visits,Nat.zero_add]
      exact h _ hk he
    have ht := seal_bound hc hs hl
    rwa [normalized_visits] at ht
  · simp [show n=0 by omega,visits,DiagonalStrip.visitTimes]

def Covered (a b K r : Nat) :=
  ∀ s p n, Rising s p a b n → visits s n p ≤ r ∧ a*visits s n p ≤ b*n+K

theorem covered (hc : rootTest a b K m r=true) : Covered a b K r :=
  fun _ _ _ h => h.bound hc

theorem Covered.ceiling (hc : Covered a b K r) (s : State) (p : Point) (n : Nat) :
    a*visits s n p ≤ b*n+K := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases h : Rising s p a b n
    · exact (hc _ _ _ h).2
    simp only [Rising,Classical.not_forall,Nat.not_lt] at h
    obtain ⟨k,hk,he,hu⟩ := h
    have hv := ih (n-k) (by omega) (run s k)
    have hh := split s p k (n-k)
    rw [Nat.add_sub_of_le he] at hh
    have hw := Nat.mul_add b k (n-k)
    rw [Nat.add_sub_of_le he] at hw
    rw [hh,Nat.mul_add]
    omega

theorem ceiling (hc : rootTest a b K m r=true) (s : State) (p : Point) (n : Nat) :
    a*visits s n p ≤ b*n+K := (covered hc).ceiling s p n

theorem Through.rising (h : Through s p c L n) (hd : b*L < a*c) :
    Rising s p a b n := by
  intro k hk he
  have hu := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hd hk)
    (show a*c*k ≤ a*(L*visits s k p) by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left a (h k he))
  rw [show b*L*k=L*(b*k) by ac_rfl,
      show a*(L*visits s k p) = L*(a*visits s k p) by ac_rfl] at hu
  exact Nat.lt_of_mul_lt_mul_left hu

theorem Covered.cap (hc : Covered a b K r) (hd : b*L < a*c)
    (h : Through s p c L n) : c*n ≤ L*r :=
  Nat.le_trans (h _ (Nat.le_refl _)) (Nat.mul_le_mul_left L (hc _ _ _ (h.rising hd)).1)

theorem Through.cap (h : Through s p c L n) (hc : rootTest a b K m r=true)
    (hd : b*L < a*c) : c*n ≤ L*r :=
  (covered hc).cap hd h

theorem threshold (hc : rootTest a b K m r=true) (hd : b*L < a*c)
    (hn : L*r < c*n) (s : State) (p : Point) : ¬Through s p c L n := by
  intro h
  exact Nat.not_le_of_lt hn (h.cap hc hd)

theorem root_gap (hc : rootTest a b K m r=true) (hd : b*L < a*c) : UniformGap c L := by
  have hh : 0 < c := by
    by_cases he : c=0
    · rw [he,Nat.mul_zero] at hd
      omega
    · omega
  exact uniform_of_test (Nat.zero_lt_succ (L*r)) (threshold hc hd
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hh)))

end LangtonsAnt.RangePower.Root

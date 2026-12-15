import RippleVolume

/-!
# Sharp key budgets and the inverse range-growth clock

Once the actual support fits a budget, the first decisive prefix is
the inverse of the opposite charge. An affine clock in one variable
therefore gives an affine clock in the other, in both directions.
-/
namespace LangtonsAnt.Ripple.Fibre

def Threshold (a : State) (m N : Nat) :=
  ∀ i, identify (sample (signal a) i) m=some (key a) ↔ N≤i

def Turns (a : State) (m t : Nat) := rival a t≤m ∧ m<rival a (t+1)

def Clock (a : State) (P K : Nat) :=
  ∃ M, ∀ m, M≤m → ∃ N, Threshold a m N ∧ Threshold a (m+K) (N+P)

variable {a : State} {m n t N P K : Nat}

theorem mono (h : m≤n) : rival a m ≤ rival a n := bill_mono _ h

theorem fit {j : Nat} (h : Light a m) (hj : m≤j) : Light a j := by
  obtain ⟨L,hl,hL⟩ := h
  exact ⟨L,Nat.le_trans hl hj,hL⟩

theorem turn_exists (hf : FiniteSupport a.board) (m : Nat) : ∃ t, Turns a m t := by
  obtain ⟨N,hN⟩ := false_cost hf m
  have hh : m<rival a N := hN N (Nat.le_refl _)
  clear hN
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero m hh)
  | succ i ih =>
    by_cases h : m<rival a i
    · exact ih h
    · exact ⟨i,Nat.le_of_not_lt h,hh⟩

theorem Turns.compare (h : Turns a m t) (n : Nat) :
    rival a n≤m ↔ n≤t := by
  constructor
  · intro hn
    apply Nat.le_of_not_lt
    intro he
    exact Nat.not_lt_of_ge (Nat.le_trans (mono he) hn) h.2
  · exact fun hn => Nat.le_trans (mono hn) h.1

theorem Turns.threshold (h : Turns a m t) (ha : Light a m) : Threshold a m (t+3) := by
  intro i
  rw [identify_sample]
  by_cases hi : i<2
  · rw [no_short _ _ (by omega : i≤2)]
    simp;omega
  · have he := exact_stop ha (i-2)
    rw [show i-2+2=i by omega] at he
    rw [he]
    change m<rival a (i-2) ↔ _
    rw [←Nat.not_le,h.compare]
    omega

theorem Threshold.unique {R : Nat} (ha : Threshold a m N) (hb : Threshold a m R) : N=R :=
  Nat.le_antisymm ((ha R).mp ((hb R).mpr (Nat.le_refl _)))
    ((hb N).mp ((ha N).mpr (Nat.le_refl _)))

theorem threshold_exists (h : Light a m) : ∃ N, Threshold a m N := by
  obtain ⟨t,ht⟩ := turn_exists h.finite m
  exact ⟨_,ht.threshold h⟩

theorem Threshold.price (h : Threshold a m N) (ha : Light a m) (n : Nat) :
    m<rival a n ↔ N≤n+2 := by
  rw [←h,identify_sample,exact_stop ha]
  rfl

theorem orbit (hf : FiniteSupport a.board) (hg : Grows (rival a) P K) :
    ∃ M, ∀ m, M≤m → ∃ N, ∀ j, Threshold a (m+K*j) (N+P*j) := by
  obtain ⟨N,hN⟩ := hg
  obtain ⟨L,hL⟩ := hf
  have hl : Light a L.length := ⟨L,Nat.le_refl _,hL⟩
  refine ⟨L.length+rival a N,?_⟩
  intro m hm
  obtain ⟨t,ht⟩ := turn_exists hl.finite m
  have he := (ht.compare N).mp (by omega)
  have advance (j : Nat) : Turns a (m+K*j) (t+P*j) := by
    induction j with
    | zero => simpa using ht
    | succ j ih =>
      unfold Turns at *
      rw [Nat.mul_succ P,Nat.mul_succ K,←Nat.add_assoc t,←Nat.add_assoc m,
        show t+P*j+P+1=t+P*j+1+P by omega,hN (t+P*j) (by omega),hN (t+P*j+1) (by omega)]
      omega
  refine ⟨t+3,?_⟩
  intro j
  rw [show t+3+P*j=t+P*j+3 by omega]
  exact (advance j).threshold (fit hl (by omega))

theorem inverse (hf : FiniteSupport a.board) :
    Clock a P K ↔ Grows (rival a) P K := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨L,hL⟩ := hf
    have hl : Light a L.length := ⟨L,Nat.le_refl _,hL⟩
    obtain ⟨N,hN⟩ := false_cost hl.finite (M+L.length)
    refine ⟨N,?_⟩
    intro n hn
    have high : M+L.length<rival a n := hN n hn
    have transfer (m : Nat) (hm : M+L.length≤m) :
        m<rival a n ↔ m+K<rival a (n+P) := by
      obtain ⟨S,hs,ht⟩ := hM m (by omega)
      rw [hs.price (fit hl (by omega)),ht.price (fit hl (by omega))]
      omega
    have h₁ := transfer (rival a n) (by omega)
    have h₂ := transfer (rival a n-1) (by omega)
    omega
  · intro h
    obtain ⟨M,hM⟩ := orbit hf h
    refine ⟨M,?_⟩
    intro m hm
    obtain ⟨N,hN⟩ := hM m hm
    exact ⟨N,by simpa using hN 0,by simpa using hN 1⟩

theorem clock_iff (hf : FiniteSupport a.board) :
    Clock a P K ↔ Grows (volume (step a)) P K :=
  (inverse hf).trans (measured hf)

end LangtonsAnt.Ripple.Fibre

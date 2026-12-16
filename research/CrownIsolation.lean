import Init

namespace LangtonsAnt.Oblique.CrownIsolation

variable {e c W : Nat}

theorem multiple_gap {n k : Nat} (hd : c ∣ n) (hl : k*c < n) :
    (k+1)*c ≤ n := by
  obtain ⟨t,rfl⟩ := hd
  rw [Nat.mul_comm] at hl
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left c (Nat.lt_of_mul_lt_mul_left hl)

theorem splitDivisor {d : Nat} (hc : 0 < c) (hd : d ∣ c) :
    c = d ∨ c = 2*d ∨ 3*d ≤ c := by
  obtain ⟨t,rfl⟩ := hd
  rcases t with _ | _ | _ | t
  · simp at hc
  · simp
  · simp [Nat.mul_comm]
  · exact .inr (.inr (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d (by omega)))

theorem normalize (e c : Nat) : Nat.gcd (2*(e+c)) c = Nat.gcd (2*e) c := by
  rw [Nat.mul_add, Nat.gcd_add_mul_right_left]

/-- Shallow side: wall, inward gap and crown, with e=a, c=b-a. -/
theorem shallow (hc : 0 < c)
    (wall : 14*(e+c) ≤ W + 11*c + Nat.gcd (2*(e+c)) c)
    (gap : 16*(e+c) ≤ W + 23*c + Nat.gcd (2*(e+c)) c)
    (roof : 16*(e+c) ≤ W + 21*c + Nat.gcd (2*(e+c)) c + (2*(e+c)-12*c))
    (cap : 7*W ≤ 102*e) :
    e = 4*c ∨ (∃ m, e = 7*m ∧ c = 2*m ∧ W = 102*m) := by
  rw [normalize] at wall gap roof
  have hd := Nat.gcd_dvd_left (2*e) c
  rcases splitDivisor hc (Nat.gcd_dvd_right (2*e) c) with h | h | h
  · rw [← h] at hd wall gap roof
    by_cases hl : 7*c < 2*e
    · have hm := multiple_gap hd hl
      by_cases hu : 8*c < 2*e
      · have := multiple_gap hd hu
        omega
      · exact .inl (by omega)
    · exact .inr ⟨c/2, by omega, by omega, by omega⟩
  · omega
  · omega

/-- Steep side: first exit and inward gap, with e=b, c=a-b. -/
theorem steep (hc : 0 < c)
    (exitCost : 14*(e+c) ≤ W + 9*c + Nat.gcd (2*(e+c)) c)
    (gap : 16*e ≤ W + 11*c + Nat.gcd (2*e) c)
    (cap : 7*W ≤ 102*e) :
    e = 8*c ∨ (∃ m, e = 15*m ∧ c = 2*m ∧ 218*m ≤ W) ∨
      (e = 7*c ∧ W = 102*c) := by
  rw [normalize] at exitCost
  have hd := Nat.gcd_dvd_left (2*e) c
  rcases splitDivisor hc (Nat.gcd_dvd_right (2*e) c) with h | h | h
  · rw [← h] at hd exitCost gap
    by_cases hl : 15*c < 2*e
    · have hm := multiple_gap hd hl
      by_cases hu : 16*c < 2*e
      · have := multiple_gap hd hu
        omega
      · exact .inl (by omega)
    · by_cases hh : 14*c < 2*e
      · have := multiple_gap hd hh
        exact .inr (.inl ⟨c/2, by omega, by omega, by omega⟩)
      · exact .inr (.inr ⟨by omega, by omega⟩)
  · have ht : c ∣ 4*e := by
      obtain ⟨t,ht⟩ := hd
      exact ⟨t,by rw [h,Nat.mul_assoc,← ht]; omega⟩
    have hm := multiple_gap ht (k := 31) (by omega)
    by_cases hu : 32*c < 4*e
    · have := multiple_gap ht hu
      omega
    · exact .inl (by omega)
  · omega

/-- The four upstream price inequalities, without trajectory dependencies. -/
structure Costs (a b W : Nat) : Prop where
  wall : 14*max a b ≤ W + (if a < b then 11 else 10)*(max a b-min a b) +
    Nat.gcd (2*max a b) (max a b-min a b)
  gap : 16*b ≤ W + (if a < b then 23 else 11)*(max a b-min a b) +
    Nat.gcd (2*b) (max a b-min a b)
  crown : a < b → 16*b ≤ W + 21*(b-a) + Nat.gcd (2*b) (b-a) + (2*b-12*(b-a))
  exitCost : b < a → 14*a ≤ W + 9*(a-b) + Nat.gcd (2*a) (a-b)

theorem isolate {a b : Nat} (hn : a ≠ b) (h : Costs a b W)
    (cap : 7*W ≤ 102*min a b) :
    5*a = 4*b ∨ 8*a = 9*b ∨
    (∃ m, a = 17*m ∧ b = 15*m ∧ 218*m ≤ W) ∨
    (∃ m, a = 7*m ∧ b = 9*m ∧ W = 102*m) ∨
    (∃ m, a = 8*m ∧ b = 7*m ∧ W = 102*m) := by
  obtain ⟨wall,gap,roof,ex⟩ := h
  by_cases hab : a < b
  · have hl := Nat.le_of_lt hab
    simp only [ite_eq_left hab, Nat.max_eq_right hl, Nat.min_eq_left hl] at wall gap cap
    have he : a+(b-a) = b := by omega
    rcases shallow (e := a) (W := W) (by omega : 0 < b-a)
      (by rw [he]; exact wall) (by rw [he]; exact gap)
      (by rw [he]; exact roof hab) cap with h | ⟨m,hm⟩
    · exact .inl (by omega)
    · exact .inr (.inr (.inr (.inl ⟨m,by omega,by omega,by omega⟩)))
  · have hba : b < a := by omega
    have hl := Nat.le_of_lt hba
    simp only [ite_eq_right hab, Nat.max_eq_left hl, Nat.min_eq_right hl] at gap cap
    have he : b+(a-b) = a := by omega
    rcases steep (e := b) (W := W) (by omega : 0 < a-b)
      (by rw [he]; exact ex hba) gap cap with h | ⟨m,hm⟩ | h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl ⟨m,by omega,by omega,by omega⟩))
    · exact .inr (.inr (.inr (.inr ⟨a-b,by omega,by omega,by omega⟩)))

theorem next_floor {a b : Nat} (hn : a ≠ b) (h : Costs a b W)
    (h45 : 5*a ≠ 4*b) (h98 : 8*a ≠ 9*b) :
    218*min a b ≤ 15*W ∧
    (15*W = 218*min a b → ∃ m, a = 17*m ∧ b = 15*m ∧ W = 218*m) := by
  by_cases cap : 7*W ≤ 102*min a b
  · rcases isolate hn h cap with h | h | ⟨m,hm⟩ | ⟨m,hm⟩ | ⟨m,hm⟩
    · contradiction
    · contradiction
    · exact ⟨by omega,fun _ => ⟨m,by omega,by omega,by omega⟩⟩
    · omega
    · omega
  · omega

-- Arithmetic witnesses only; no orbit is asserted.
example : Costs 4 5 58 ∧ Costs 9 8 116 ∧ Costs 17 15 218 ∧
    Costs 7 9 102 ∧ Costs 8 7 102 := by
  repeat' first | decide +kernel | constructor

#print axioms shallow
#print axioms steep
#print axioms isolate
#print axioms next_floor

end LangtonsAnt.Oblique.CrownIsolation

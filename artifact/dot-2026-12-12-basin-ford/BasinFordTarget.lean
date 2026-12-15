import BasinFordTrace

/-!
# Prescribed attainable displacement

Choose a consecutive block of a north turns and m−a south turns.
The two boundaries give a primitive cyclic word when both blocks
are nonempty.
-/
namespace LangtonsAnt.Basin.Ford.Weave

def block (m a k : Nat) := decide (k%m<a)

def north (m : Nat) (y : Int) := ((m:Int)+y).toNat/2

variable {m a k d P : Nat} {y : Int} {v : Point}

theorem repeats (m a : Nat) : Repeats (block m a) m := by
  intro k
  simp [block]

theorem altitude (m a : Nat) (hk : k≤m) :
    level (block m a) k=2*(min a k:Int)-k := by
  induction k with
  | zero => simp [level]; omega
  | succ k ih =>
    have he : k%m=k := Nat.mod_eq_of_lt hk
    rw [level,ih (by omega)]
    unfold block
    simp only [decide_eq_true_eq]
    split <;> omega

theorem split (hm : y.natAbs≤m) (hp : (m:Int)%2=y%2) :
    north m y≤m ∧ 2*(north m y:Int)-m=y := by
  unfold north
  omega

theorem proper (hm : y.natAbs<m) (hp : (m:Int)%2=y%2) :
    0<north m y ∧ north m y<m := by
  have := split (Nat.le_of_lt hm) hp
  omega

theorem target (hm : y.natAbs≤m) (hp : (m:Int)%2=y%2) :
    HighwayFrom (seed (block m (north m y))) 0 (2*m) ((m:Int),y) := by
  obtain ⟨ha,hb⟩ := split hm hp
  have hh := (repeats m (north m y)).moves
  have hl : level (block m (north m y)) m=y := by
    rw [altitude _ _ (Nat.le_refl _),Int.min_eq_left (by omega)]
    exact hb
  rwa [hl] at hh

theorem period_even (b : Nat → Bool) (h : HighwayFrom (seed b) 0 P v) :
    ∃ d, P=2*d := by
  by_cases hz : P=2*(P/2)
  · exact ⟨_,hz⟩
  have hd := (h 0 (Nat.zero_le _)).2
  rw [Nat.zero_add,show P=2*(P/2)+1 by omega,(odd _ _).2,run_zero] at hd
  change turn (b (P/2)) .east=.east at hd
  cases hc : b (P/2) <;> rw [hc] at hd <;> contradiction

theorem primitive (ha : 0<a) (hb : a<m) (h : Repeats (block m a) d) : m∣d := by
  have hs := h 0
  have ht := h (m-1)
  simp only [block,Nat.zero_add,Nat.zero_mod,ha,decide_true,decide_eq_true_eq] at hs
  have hr : ¬(m-1)%m<a := by rw [Nat.mod_eq_of_lt (by omega)];omega
  simp only [block,hr,decide_false,decide_eq_false_iff_not] at ht
  apply Nat.dvd_of_mod_eq_zero
  by_cases h0 : d%m=0
  · exact h0
  have he : (m-1+d)%m=d%m-1 := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : m-1<m),
      show m-1+d%m=m+(d%m-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  omega

theorem least (ha : 0<a) (hb : a<m)
    (h : HighwayFrom (seed (block m a)) 0 P v) : 2*m∣P := by
  obtain ⟨d,rfl⟩ := period_even _ h
  exact Nat.mul_dvd_mul_left _ (primitive ha hb (moves_iff.mp h).1)

end LangtonsAnt.Basin.Ford.Weave

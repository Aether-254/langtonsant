import SignBlinkRule

/-!
# Equal-phase losses have no earlier gap

For a pair at separation d divisible by P, permanently coalescing
would trap the head at one site every d steps. Thus any coincidence
of such a pair pulls all the way back under common P-shifts.
-/

namespace LangtonsAnt.SignTrace.Grid.Blink

variable {s : State} {T P i j a d : Nat}

theorem trapped_pair (hd : 0<d) (hp : P∣d)
    (h : ∀ b, P∣b → Meets s (i+b) (i+d+b)) : False := by
  apply trap s i d hd
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := h _ (Nat.dvd_trans hp (Nat.dvd_mul_right d k))
    unfold Meets at hh
    rw [Nat.mul_succ,show i+(d*k+d)=i+d+d*k by omega,←hh,ih]

theorem pull_ordered (h : NoPulse s T P) (hi : T≤i) (hd : 0<d) (hp : P∣d)
    (ha : P∣a) (he : Meets s (i+a) (i+d+a)) : Meets s i (i+d) := by
  apply Classical.byContradiction
  intro hn
  apply trapped_pair (s:=s) (i:=i+a) hd hp
  intro b hb
  rw [show i+a+d+b=i+d+a+b by omega]
  exact h i _ hi (by omega) hn a b ha hb he

theorem pull (h : NoPulse s T P) (hi : T≤i) (hj : T≤j)
    (hm : i%P=j%P) (ha : P∣a) (he : Meets s (i+a) (j+a)) : Meets s i j := by
  by_cases hl : i<j
  · have hh := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm.symm)
    have hc : i+(j-i)=j := by omega
    have hx := pull_ordered h hi (by omega) hh ha (by rwa [hc])
    rwa [hc] at hx
  by_cases hr : j<i
  · have hh := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)
    have hc : j+(i-j)=i := by omega
    have hx := pull_ordered h hj (by omega) hh ha (by rw [hc];exact Eq.symm he)
    rw [hc] at hx
    exact Eq.symm hx
  rw [show i=j by omega]
  rfl

end LangtonsAnt.SignTrace.Grid.Blink

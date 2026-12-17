import BasinDeltaHits

/-!
# Removing the finite slab ends

Both errors are uniform in the copy count. Multiplying by a number
of copies larger than the error removes even a one-unit deficit.
-/
namespace LangtonsAnt.Basin.Delta
open Grid Gulf Pier Jetty Buoy Quay Marina

variable {s : State} {q : Bool} {r d X A B : Int} {P k n i b : Nat}

theorem uniform {a b c : Nat} (h : ∀ n, n*a≤n*b+c) : a≤b := by
  apply Nat.le_of_not_gt
  intro p
  have u := Nat.mul_le_mul_left (c+1) (show b+1≤a from p)
  rw [Nat.mul_add,Nat.mul_one] at u
  have := h (c+1)
  omega

theorem remove {a c : Nat}
    (h : ∀ n, Dam.count (n*k+2*P+1) (n*a)≤(b+n+2*P+3)*c) :
    8*a≤c ∧ 36*a≤3*c+8*k := by
  have u (n : Nat) := Dam.comparison (n*k+2*P+1) (n*a)
  have v (n : Nat) : Dam.count (n*k+2*P+1) (n*a)≤n*c+(b+2*P+3)*c := by
    rw [←Nat.add_mul,show n+(b+2*P+3)=b+n+2*P+3 by omega]
    exact h n
  constructor
  · apply uniform (c:=(b+2*P+3)*c)
    intro n
    rw [Nat.mul_left_comm n 8]
    exact Nat.le_trans (u n).1 (v n)
  · apply uniform (c:=3*((b+2*P+3)*c)+8*(2*P+2))
    intro n
    rw [Nat.mul_add,Nat.mul_left_comm n 36,Nat.mul_left_comm n 3,Nat.mul_left_comm n 8]
    have := (u n).2
    have := v n
    omega

theorem March.rate (h : March s q P k) (hc : Clear s X)
    (e : ∀ i, i<P → r≤rank s q i) :
    8*(phases s q P r 0).length≤(phases s q P r 3).length ∧
    36*(phases s q P r 0).length≤3*(phases s q P r 3).length+8*k := by
  obtain ⟨b,hs,hx⟩ := offset s X P h.speed
  exact remove (h.slab (h.floor e) hc hs hx)

end LangtonsAnt.Basin.Delta

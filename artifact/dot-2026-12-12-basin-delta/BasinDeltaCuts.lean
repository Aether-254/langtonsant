import BasinDeltaFrame

/-!
# Cutting a fresh slab along a translated trajectory

The n periods [bP,(b+n)P) fit in [west,east). The fence allowed by
Dam reaches one column further than east. Every one of its times
is strictly before (b+n+2P+3)P, including future returns.
-/
namespace LangtonsAnt.Basin.Delta
open Grid Gulf Pier Jetty Buoy Quay Marina

def west (s : State) (P k b : Nat) := s.pos.1-P+↑(b*k)
def east (s : State) (P k b n : Nat) := s.pos.1+P+↑((b+n)*k)+1

variable {s : State} {q : Bool} {r d X A B : Int} {P k n i b : Nat}

theorem width (s : State) (P k b n : Nat) :
    (east s P k b n - west s P k b).toNat = n*k + 2*P + 1 ∧
    west s P k b ≤ east s P k b n := by
  unfold east west
  rw [Nat.add_mul]
  omega

theorem offset (s : State) (X : Int) (P : Nat) (hk : 0<k) :
    ∃ b, s.pos.1<west s P k b-1 ∧ X≤west s P k b-1 := by
  let b := (X-s.pos.1).toNat+P+2
  have : (b:Int)≤((b*k:Nat):Int) := Int.ofNat_le.mpr (Nat.le_mul_of_pos_right b hk)
  refine ⟨b,?_⟩
  unfold west
  have hb : (b:Int) = ((X-s.pos.1).toNat:Int)+P+2 := by simp [b]
  omega

theorem March.fit (h : March s q P k) (b : Nat) (hi : i<n*P) :
    west s P k b ≤ (run s (b*P+i)).pos.1 ∧ (run s (b*P+i)).pos.1<east s P k b n := by
  obtain ⟨j,a,rfl,ha⟩ := split i h.length
  have hj : j≤n := by
    apply Nat.le_of_not_gt
    intro h'
    have := Nat.mul_le_mul_right P (show n≤j from by omega)
    omega
  have l := h.limits j ha
  have u := Nat.mul_le_mul_right k hj
  rw [(h.shift b (j*P+a)).1]
  unfold west east
  rw [Nat.add_mul]
  omega

theorem March.times (h : March s q P k)
    (hi : (run s i).pos.1 ≤ east s P k b n+1) : i < (b+n+2*P+3)*P := by
  obtain ⟨j,a,rfl,ha⟩ := split i h.length
  have hj : j+1≤b+n+2*P+3 := by
    apply Nat.le_of_not_gt
    intro h'
    have u := Nat.mul_le_mul_right k (show b+n+(2*P+3)≤j from by omega)
    rw [Nat.add_mul] at u
    have := Nat.le_mul_of_pos_right (2*P+3) h.speed
    have l := h.limits j ha
    unfold east at hi
    omega
  have := Nat.mul_le_mul_right P hj
  rw [Nat.succ_mul] at this
  omega

theorem March.fence (h : March s q P k) {c : Nat}
    (v : Credit c (Fence s q A (east s P k b n) r)) :
    c ≤ (b+n+2*P+3)*(phases s q P r 3).length := by
  obtain ⟨u,hu,rfl,m⟩ := v
  rw [←h.copies]
  apply hu.length_le_of_subset
  intro i hi
  have p := m i hi
  unfold Fence at p
  rw [mem]
  exact ⟨h.times (by omega : (run s i).pos.1 ≤ east s P k b n+1),by omega⟩

end LangtonsAnt.Basin.Delta

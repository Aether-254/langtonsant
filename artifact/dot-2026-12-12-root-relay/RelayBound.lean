import RelaySplit

/-!
# Charging two intercepts to one fast directed transition

The two sides may have different offsets H and K. If an ordered
segment is followed by a slow switch (more than d moves), the
unused queries before the target pay both offsets out of the
ordinary slope. Each fast switch is charged for at most H+K.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive.Relay
open Phase (inside)
noncomputable section

variable {A P Q : List Point} {s : State} {i j n d a b H K : Nat}

def Bound (P : List Point) (a b K : Nat) : Prop :=
  ∀ t n, a*inside P t n ≤ b*n+K

theorem Ordered.bound (h : Ordered P Q s n) (ha : Part A P Q)
    (hp : Bound P a b H) (hq : Bound Q a b K) :
    a*inside A s n ≤ b*n + (H+K) := by
  obtain ⟨i,hi,he⟩ := h.sum ha
  have hx := hq s i
  have hy := hp (run s i) (n-i)
  have ht := Nat.mul_add b i (n-i)
  rw [Nat.add_sub_of_le hi] at ht
  rw [he,Nat.mul_add]
  omega

theorem Arrow.slow (h : Arrow A P Q s i j) (ho : Ordered P Q s j)
    (ha : Part A P Q) (hp : Bound P a b H) (hq : Bound Q a b K)
    (hd : H+K≤b*d) (ht : i+d<j) :
    a*inside A s j ≤ b*j := by
  have hw := (ho.pre (i:=i+1) h.1).bound ha hp hq
  have hu := Nat.mul_le_mul_left b (show i+1+d≤j by omega)
  rw [Nat.mul_add] at hu
  rw [h.nohit]
  omega

theorem directed (ha : Part A P Q) (hp : Bound P a b H) (hq : Bound Q a b K)
    (hd : H+K≤b*d) (s : State) (n : Nat) :
    a*inside A s n ≤ b*n + (H+K)*(freq A P Q d s n+1) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases ho : Ordered P Q s n
    · exact Nat.le_trans (ho.bound ha hp hq)
        (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)
    obtain ⟨i,j,hj,he,hw⟩ := switch ha ho
    have hi := hw.1
    have ht := ih (n-j) (by omega) (run s j)
    have hh := Adaptive.split A s j (n-j)
    rw [Nat.add_sub_of_le (by omega : j≤n)] at hh
    have hx := Nat.mul_add b j (n-j)
    rw [Nat.add_sub_of_le (by omega : j≤n)] at hx
    rw [hh,Nat.mul_add]
    by_cases hu : j≤i+d
    · have hv := hw.pay hu (show 0<n-j by omega)
      rw [Nat.add_sub_of_le (by omega : j≤n)] at hv
      have hl := Nat.mul_le_mul_left (H+K) hv
      have := he.bound ha hp hq
      rw [Nat.mul_succ (H+K)]
      omega
    · have hv := freq_tail A P Q d s j (n-j)
      rw [Nat.add_sub_of_le (by omega : j≤n)] at hv
      have hl := Nat.mul_le_mul_left (H+K) (Nat.add_le_add_right hv 1)
      have := hw.slow he ha hp hq hd (by omega)
      omega

end
end LangtonsAnt.RangePower.Root.Adaptive.Relay

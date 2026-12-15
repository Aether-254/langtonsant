import AdaptiveSum

/-!
# Uniform occupation cap if every short block meets the patch

For m listed sites, write k=floor((m-1)/2) and r=m-2k. The cap
is m plus twice 3^(d/2) times the sum of two copies of 3^(jd)
for j<k and r copies at j=k. In particular the exponential term
in the simpler bound has a constant coefficient.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s : State} {n d m : Nat} {A : List Point}

def pairs (m : Nat) := (m-1)/2
def center (m : Nat) := m-2*pairs m
def cap (m d : Nat) := 2*3^(d/2)*expense d (center m) (pairs m)+m

theorem cap_bound (m : Nat) (hd : 0<d) :
    cap m d + 2*3^(d/2) ≤ 6*3^(height d (pairs m))+m := by
  have hc : center m + 1 ≤ 3 := by unfold center pairs;omega
  have ht := Nat.le_trans (expense_bound hd (center m) (pairs m))
    (Nat.mul_le_mul_right _ hc)
  have hh := Nat.mul_le_mul_left (2*3^(d/2)) ht
  rw [Nat.mul_add,Nat.mul_one] at hh
  rw [cap,height,Nat.pow_add]
  have he : 2*3^(d/2)*(3*3^(pairs m*d))=6*(3^(pairs m*d)*3^(d/2)) := by
    rw [show (6:Nat)=2*3 by rfl]
    ac_rfl
  rw [he] at hh
  omega

theorem Meets.bound (h : Meets A s n d) (hm : A.length≤m) :
    inside A s n ≤ cap m d := by
  have hr : center m ≤ 2 := by unfold center pairs;omega
  have ha : A.length ≤ 2*pairs m+center m := by unfold center;omega
  refine Nat.le_trans (sum hr ha (K:=2*3^(d/2)) (d:=d) ?_) (Nat.add_le_add_left hm _)
  intro p _
  have hp := h.point p
  rw [Shift.price,height,Nat.add_comm (rank A p*d),Nat.pow_add,←Nat.mul_assoc] at hp
  exact hp

theorem miss (h : ¬Meets A s n d) :
    ∃ i, i+d≤n ∧ inside A (run s i) d=0 := by
  simp only [Meets,Classical.not_forall,not_exists,not_and] at h
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,hi,?_⟩
  apply Picket.Time.empty
  intro j hj
  unfold Mouth.Pocket.Ten.trace
  rw [←run_add]
  exact he (i+j) (by omega) (by omega)

theorem empty (hm : A.length≤m) (hv : cap m d < inside A s n) :
    ∃ i, i+d≤n ∧ inside A (run s i) d=0 :=
  miss (fun h => Nat.not_lt_of_ge (h.bound hm) hv)

theorem split (A : List Point) (s : State) (i j : Nat) :
    inside A s (i+j) = inside A s i + inside A (run s i) j :=
  Picket.Mesh.tally_add _ _ _ _

end
end LangtonsAnt.RangePower.Root.Adaptive

import GapAffine
import PhaseMass

/-!
# A gap criterion for an arbitrary fixed patch

The patch may be chosen separately on every window. It is one list
throughout each window. The height of successive hit sites cannot
jump by more than the maximum gap between hits. Each strict record
a full gap higher must use another element of the list.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Cone (count cost)
noncomputable section

variable {s : State} {n m T d i r : Nat} {A : List Point} {p : Point} {z : Int}

def Meets (A : List Point) (s : State) (n d : Nat) : Prop :=
  ∀ i, i+d≤n → ∃ j, i≤j ∧ j<i+d ∧ (run s j).pos∈A

theorem Meets.cut (h : Meets A s n d) (ht : T+m≤n) : Meets A (run s T) m d := by
  intro i hi
  obtain ⟨j,h₁,h₂,hp⟩ := h (T+i) (by omega)
  refine ⟨j-T,by omega,by omega,?_⟩
  rw [←run_add,Nat.add_sub_of_le (by omega : T≤j)]
  exact hp

theorem Meets.prefix (h : Meets A s n d) (ht : m≤n) : Meets A s m d :=
  fun i hi => h i (Nat.le_trans hi ht)

theorem Meets.first (h : Meets A s n d) (hs : weight s.pos ≤ z)
    (hi : i<n) (hp : (run s i).pos∈A) (hu : z<weight (run s i).pos) :
    ∃ q ∈ A, z<weight q ∧ weight q≤z+d := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hd : i<d
    · have ht := (Shift.lipschitz s 0 i (Nat.zero_le _)).1
      rw [run_zero] at ht
      exact ⟨_,hp,hu,by omega⟩
    obtain ⟨j,h₁,h₂,hq⟩ := h (i-d) (by omega)
    by_cases hh : z<weight (run s j).pos
    · exact ih j (by omega) (by omega) hq hh
    have ht := (Shift.lipschitz s j i (by omega)).1
    exact ⟨_,hp,hu,by omega⟩

theorem Meets.reach (h : Meets A s n d) (hs : weight s.pos ≤ z)
    (hi : i<n) (hp : (run s i).pos∈A)
    (hr : count A (fun q => z<weight q) ≤ r) :
    weight (run s i).pos ≤ z + ↑(r*d) := by
  induction r generalizing z with
  | zero =>
    rw [Nat.zero_mul,Int.natCast_zero,Int.add_zero]
    apply Int.le_of_not_gt
    intro he
    have := cost (P:=fun _ => False) (R:=fun q => z<weight q) hp he
      (fun h => h) (fun _ ha => ha.elim)
    omega
  | succ r ih =>
    by_cases he : z<weight (run s i).pos
    · obtain ⟨q,hq,h₁,h₂⟩ := h.first hs hi hp he
      have ht := cost (P:=fun v => z+d<weight v) (R:=fun v => z<weight v)
        hq h₁ (by omega) (fun _ hu => by omega)
      have hu := ih (z:=z+d) (by omega) (by omega)
      rw [Nat.succ_mul]
      omega
    · omega

end
end LangtonsAnt.RangePower.Root.Adaptive

import ShiftCage
import ShiftCut

/-!
# A strict improvement below eleven percent

The endpoints of these deadlines count queries, not updates plus
the terminal site. No deadline for the weak threshold is claimed sharp.
-/

namespace LangtonsAnt.RangePower.Root.Shift

theorem ceiling (s : State) (p : Point) (n : Nat) :
    396831936*visits s n p ≤ 43651509*n+1353196779 :=
  surgery (L:=31) (by decide) (by decide) nine_ceiling confined s p n

theorem windows (s : State) (p : Point) (T n : Nat) :
    396831936*Occupation.count s T n p ≤ 43651509*n+1353196779 :=
  ceiling (run s T) p n

theorem point (s : State) (p : Point) (n : Nat) (hn : 341716355≤n) :
    100*visits s n p < 11*n := by
  have h := ceiling s p n
  apply Nat.lt_of_not_ge
  intro ht
  have : visits s n p ≤ 37588799 := by omega
  omega

theorem uniform : UniformGap 11 100 := by
  refine ⟨2000000,684871528,by decide,?_⟩
  intro s p n hn
  have := ceiling s p n
  omega

variable {s : State} {p : Point} {n : Nat}

theorem weak_bound (h : Through s p 11 100 n) : visits s n p ≤ 3968319 ∧ n≤36075627 := by
  have hm : Meets s n p 31 := through_meets (by decide) nine_ceiling h
  have hv := confined s n p hm
  have := h n (Nat.le_refl _)
  omega

theorem weak_deadline (s : State) (p : Point) :
    ∃ k, 0<k ∧ k≤36075628 ∧ 100*visits s k p < 11*k := by
  have h : ¬Through s p 11 100 36075628 := by
    intro hh
    have := weak_bound hh
    omega
  simp only [Through,Classical.not_forall,Nat.not_le] at h
  obtain ⟨k,hk,ht⟩ := h
  exact ⟨k,by omega,hk,ht⟩

end LangtonsAnt.RangePower.Root.Shift

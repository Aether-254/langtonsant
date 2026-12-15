import GuideLimit
import CanonicalClock

/-!
# The two temporal parameters are the canonical physical ones

Positive periods are compared across all possible starting times.
Any standard continuation forces least period exactly 104.
-/
namespace LangtonsAnt.Pigment.Guide
open Ledger
set_option maxHeartbeats 0
variable {s : State} {t p : Nat} {a : Pair}

theorem canonical :
    Earliest s (t,p) ↔ ∃ v, Oblique.Clock.Fundamental s t p v := by
  constructor
  · rintro ⟨⟨u,v,w⟩,h⟩
    exact ⟨v,u,w,fun i q z l j => (h (i,q) ⟨l,z,j⟩).1,
      fun i q z l j => (h (i,q) ⟨l,z,j⟩).2⟩
  rintro ⟨v,u,w,firstTime,leastPeriod⟩
  refine ⟨⟨u,v,w⟩,?_⟩
  rintro ⟨i,q⟩ ⟨l,z,j⟩
  exact ⟨firstTime i q z l j,leastPeriod i q z l j⟩

theorem reduced : Reduced := by
  rintro s ⟨_,u,v,h⟩
  obtain ⟨t,p,z,w⟩ := Oblique.Clock.fundamental_of h u
  exact ⟨(t,p),canonical.mpr ⟨z,w⟩⟩

theorem standard_min (h : Earliest s a) (e : EventuallyStandard s) : a.2=104 := by
  obtain ⟨T,v,_,b⟩ := e
  have u : a.2≤104 := (h.2 (T,104) ⟨show 0<104 from by decide,v,b.1⟩).2
  obtain ⟨j,z,w⟩ := h.1
  have c := Oblique.Clock.pull b.1 (by decide) w
  apply Nat.le_antisymm u
  apply Nat.le_of_not_lt
  intro bad
  apply blank_minimal_read_period _ j bad
  intro n
  have m := c.reads_periodic (Nat.le_add_right T n)
  rw [Nat.add_assoc,b.2,b.2] at m
  rw [Nat.add_assoc,blank_standard.2,blank_standard.2]
  exact m

theorem blank_min : ∃ t, Earliest blank (t,104) := by
  obtain ⟨⟨t,p⟩,h⟩ := reduced blank ⟨(12080,104),by decide,(-2,-2),blank_standard.1⟩
  have q : p=104 := standard_min h
    ⟨12080,(-2,-2),diagonal_rotated_southwest .north,blank_standard⟩
  subst p
  exact ⟨t,h⟩

#print axioms canonical
#print axioms reduced
#print axioms standard_min
#print axioms blank_min
end LangtonsAnt.Pigment.Guide

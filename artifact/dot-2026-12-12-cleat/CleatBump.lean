import CleatCount

/-!
# Appending a span counts exactly one new endpoint

The old and new records have the same kinetic parity.
No other high first east record lies strictly between them.
Equality of the ending record forces equality of the previous
record as well, regardless of which witness was supplied.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem separated (z : Span f r u v p q) (l : u<j) (m : j<v) :
    ¬Ends f r t k j := by
  rintro ⟨i,x,y,_,a,_⟩
  have c := a.last.past u l
  have e := z.last.past j m
  rw [z.first.site.endAt] at c
  rw [a.last.endAt,z.rise] at e
  have b := FinReach.aligned z.first
  have h := FinReach.aligned a.high
  omega

theorem finished (z : Span f r u v p q) (l : t≤u) : Ends f r t k v ↔ v=u+k := by
  constructor
  · rintro ⟨i,x,y,_,a,d⟩
    have c : y=q := a.last.endAt.symm.trans z.last.endAt
    have h := a.rise
    rw [c,z.rise] at h
    have b := (Tack.unique a.first.site z.first.site (by omega)).1
    omega
  exact fun d => ⟨u,p,q,l,z,d⟩

theorem bump (z : Span f r u v p q) (l : t≤u) (k : Nat) :
    count f r t k v=count f r t k u+(if v=u+k then 1 else 0) := by
  have x := z.eight
  cases v with
  | zero => omega
  | succ v =>
    rw [count]
    have y : count f r t k v=count f r t k u :=
      still (by omega) (fun j h m => separated z h (by omega))
    rw [y]
    by_cases h : v+1=u+k
    · rw [ite_eq_left h,ite_eq_left ((finished z l).mpr h)]
    rw [ite_eq_right h,ite_eq_right (fun b => h ((finished z l).mp b))]

#print axioms separated
#print axioms finished
#print axioms bump
end LangtonsAnt.Pigment.Cleat

import TillerHistogram

/-!
# A seven-visit fee on four contiguous positions

Every locked record pays in one of two fixed adjacent windows
on the Q-line. No distant outlier is needed in the witness.
-/
namespace LangtonsAnt.Pigment.Tiller
open Palette Sluice
open Inlet (Record)
set_option maxHeartbeats 835000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {t n : Nat}
  {q : Int → Nat}

def Seven (q : Int → Nat) :=
  7≤q 0+q 1+q 2+q 3 ∨ 7≤q 1+q 2+q 3+q 4

theorem toll (l : Locked q) (p : 1≤q 1)
    (a : 3≤q 1 → 1≤q 0) (b : q 2=2 → 1≤q 3)
    (c : 3≤q 3 → 1≤q 4) (d : q 2=3 → 1≤q 3 → 1≤q 4) :
    Seven q := by
  unfold Seven
  rcases l with ⟨x,u|u⟩|⟨x,⟨v,u⟩|⟨v,u⟩|v⟩
  · exact .inl (by have y := a u;have z := b x;omega)
  · exact .inr (by have y := c u;omega)
  · exact .inl (by have y := a u;omega)
  · exact .inr (by omega)
  exact .inr (by have y := d x (by omega);omega)

theorem paid (e : Fresh s n) (l : Locked (histogram s n)) :
    Seven (histogram s n) := by
  have h := row_sum e (by decide : (1:Int)≠2)
  have k := row_sum e (by decide : (3:Int)≠2)
  have x : upperHits s n 1=1 := e.fixed
  have y : upperHits s n 2≤1 := e.upper 2
  have z : histogram s n 2=3 ↔ upperHits s n 2=0 := e.three
  rw [show (1-1:Int)=0 by rfl,x] at h
  rw [show (3-1:Int)=2 by rfl] at k
  apply toll l (by omega)
  · intro m
    exact (e.pair (.inl rfl) (by omega)).1
  · intro m;omega
  · intro m
    exact (e.pair (i:=3) (.inr (by decide)) (by omega)).2
  intro m v
  exact (e.pair (i:=3) (.inr (by decide)) (by omega)).2

structure Toll (q : Int → Nat) : Prop where
  local_shape : Locked q
  prior : Skiff.Closed q
  amount : Seven q

theorem must_pay (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o)
    (h : ¬Pass (profile f.toState t r o)) : Toll (profile f.toState t r o) := by
  have g := (blocked z b).mp h
  refine ⟨g,Skiff.High.closed ⟨z,b⟩ (fun w => h (included w)),?_⟩
  obtain ⟨m,rfl,v⟩ := fresh z b
  rw [normalized] at g ⊢
  exact paid v g

#print axioms toll
#print axioms paid
#print axioms must_pay
end LangtonsAnt.Pigment.Tiller

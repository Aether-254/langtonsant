import TackRecord

/-!
# From height H to height H+2 in one fixed chart

A lower position at t+j bounds the arrival time only after we
know u≥t+j. The argument interleaves such bounds and the actual
positions in the sweep; it does not infer a gap from counts alone.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Palette
open Buoy (place)
set_option maxHeartbeats 770000
variable {f : FiniteState} {r : Direction} {o p z : Point} {t u j : Nat}

structure Span (f : FiniteState) (r : Direction) (t u : Nat) (o p : Point) : Prop where
  first : High f t r o
  last : Record f.toState u r p
  rise : Bight.level r p=Bight.level r o+2

theorem Span.high (v : Span f r t u o p) : High f u r p :=
  ⟨v.last,by have x := v.first.high;have y := v.rise;omega⟩

theorem Span.later (v : Span f r t u o p)
    (h : (run (viewed f.toState t r o) j).pos=z)
    (w : weight z= -2) (l : t+j≤u) : t+j+4≤u := by
  have a := Cairn.climb f.toState r l
  rw [v.last.endAt,step_back h,Bight.shifted,w,v.rise] at a
  omega

theorem Span.eight (v : Span f r t u o p) : t+8≤u := by
  have w := v.first.high
  have h := Cairn.gap v.first.site v.last (by omega) v.rise
  exact v.later v.first.first.turns.2.2.2.atP rfl (by omega)

theorem Span.eighteen (v : Span f r t u o p) (a : Ready f.toState t r o) : t+18≤u := by
  have z := v.first.second a
  have l₁ := v.eight
  have l₂ := v.later z.at8 rfl l₁
  have l₃ := v.later z.at12 rfl l₂
  exact v.later z.at14 rfl (by omega)

#print axioms Span.high
#print axioms Span.later
#print axioms Span.eight
#print axioms Span.eighteen
end LangtonsAnt.Pigment.Tack

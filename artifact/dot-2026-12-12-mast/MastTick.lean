import MastClock

/-!
# A strictly earlier pivot visit needs at least eight updates to return

The argument applies to all repeated sites; the credit theorem uses
the additional four-step exclusion already proved by WAKE.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Tack
open Wake (tax)
set_option maxHeartbeats 720000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {t u i j : Nat}

theorem equal (h : (run s i).pos=(run s j).pos) : i%4=j%4 := by
  have x := (axisParity_run s i).trans (axisParity_run s j).symm
  change (weight (run s i).pos+tax (run s i).dir)%2=
    (weight (run s j).pos+tax (run s j).dir)%2 at x
  rw [h] at x
  have bit (d : Direction) : 0≤tax d ∧ tax d≤1 := by unfold tax;split <;> omega
  have a := bit (run s i).dir
  have b := bit (run s j).dir
  have e : tax (run s i).dir=tax (run s j).dir := by omega
  clear x a b bit
  have u := clock s i
  have v := clock s j
  unfold tick at u v
  rw [h,e] at u
  omega

theorem credit (z : Span f r t u o p) :
    ∃ i, t≤i ∧ i+10≤u ∧ Bight.level r (run f.toState i).pos=Bight.level r o ∧
      (run f.toState i).pos=(run f.toState (u-2)).pos := by
  obtain ⟨i,b,l,h,e⟩ := Wake.credit z
  have w := equal e
  exact ⟨i,b,by omega,h,e⟩

theorem parity (z : Span f r t u o p) : t%2=u%2 := by
  have x := Wake.chess (normalize r o f.toState) t
  have y := Wake.chess (normalize r o f.toState) u
  have a := Inlet.offset r o f.toState t
  have b := Inlet.offset r o f.toState u
  rw [z.first.site.endAt] at a
  rw [z.last.endAt,z.rise] at b
  omega

#print axioms equal
#print axioms credit
#print axioms parity
end LangtonsAnt.Pigment.Mast

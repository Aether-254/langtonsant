import TackThree

/-!
# No repeated northeast increment inside a monotone block

For consecutive records the three increments below are local, in
the same quarter-turn chart. A diagonal increment puts the next
record in the long-sweep class unless INLET is already available.
In that class, another diagonal increment gives an INLET witness;
a vertical increment propagates long-sweep readiness or also opens.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet Palette
open Buoy (place)
set_option maxHeartbeats 770000
variable {f : FiniteState} {r : Direction} {o p q v : Point} {t u : Nat}

theorem chain (r : Direction) (o : Point) (h : p=addPoint v q) :
    place r o p=place r (place r o v) q := by
  subst p
  unfold place
  rw [rotatePoint_add]
  apply Prod.ext <;> simp only [addPoint] <;> omega

theorem diagonal (z : Span f r t u o (place r o (1,1))) :
    Ready f.toState u r (place r o (1,1)) ∨ Seen f.toState u r (place r o (1,1)) := by
  have b := step_back z.first.first.turns.2.2.1.atP
  have l := z.eight
  obtain ⟨j,w,y⟩ := z.first.site.last
  exact z.high.three (i:=j) (j:=t+3) (by omega) (by omega)
    (y.trans (chain _ _ rfl)) (b.trans (chain _ _ rfl))

theorem second_diagonal (z : Span f r t u o (place r o (1,1))) (a : Ready f.toState t r o) :
    Seen f.toState u r (place r o (1,1)) := by
  have l := z.eighteen a
  exact ⟨t+6,by omega,(step_back (z.first.second a).at6).trans (chain _ _ rfl)⟩

theorem vertical (z : Span f r t u o (place r o (0,2))) (a : Ready f.toState t r o) :
    Ready f.toState u r (place r o (0,2)) ∨ Seen f.toState u r (place r o (0,2)) := by
  have l := z.eighteen a
  have b := z.first.second a
  exact z.high.three (i:=t+5) (j:=t+13) (by omega) (by omega)
    ((step_back b.at5).trans (chain _ _ rfl)) ((step_back b.at13).trans (chain _ _ rfl))

def Forward (r : Direction) (o p : Point) :=
  p=place r o (0,2) ∨ p=place r o (1,1) ∨ p=place r o (2,0)

theorem Span.forward (z : Span f r t u o p) (a : Forward r o p)
    (cold : ¬Seen f.toState u r p) :
    (p=place r o (0,2) ∧ (Ready f.toState t r o → Ready f.toState u r p)) ∨
    (p=place r o (1,1) ∧ ¬Ready f.toState t r o ∧ Ready f.toState u r p) := by
  rcases a with rfl|rfl|rfl
  · exact .inl ⟨rfl,fun h => (vertical z h).resolve_right cold⟩
  · exact .inr ⟨rfl,fun h => cold (second_diagonal z h),(diagonal z).resolve_right cold⟩
  have b := z.first.high
  exact False.elim (cold (Cairn.pair z.first.site z.last (by omega)))

#print axioms chain
#print axioms diagonal
#print axioms second_diagonal
#print axioms vertical
#print axioms Span.forward
end LangtonsAnt.Pigment.Tack

import SkateBounds

/-!
# A first-passage train exists up to every aligned reached level

A high first east arrival sets the parity class, even when no
later record or unboundedness assumption is available. A *visit*
at a high enough level then supplies the whole train.
-/
namespace LangtonsAnt.Pigment.FinReach
open Palette Inlet Tack
open Cairn (chart chart_pos)
set_option maxHeartbeats 775000
variable {f : FiniteState} {r : Direction} {o p : Point}
  {t u v : Nat} {H : Int}

theorem direction (a : High f t r o) : (run (chart f.toState r) t).dir=.east := by
  have h := (a.site.arrival (by have b := a.high;omega)).east
  rw [normalize_run] at h
  rw [chart,rotate_run]
  exact h

theorem aligned (a : High f t r o) :
    (Bight.level r o+1)%2=axisParity (chart f.toState r) := by
  rw [←axisParity_run (chart f.toState r) t,axisParity,chart_pos,a.site.endAt,direction a]
  rfl

theorem floor (f : FiniteState) (r : Direction) :
    weight (chart f.toState r).pos≤2*(radius f:Int) := by
  have u : norm f.toState.pos≤radius f := norm_le (s:=f) (List.mem_cons_self ..)
  change Bight.level r f.toState.pos≤_
  have v := Bight.bounded r f.toState.pos
  omega

theorem pick (b : 2*(radius f:Int)<H)
    (a : (H+1)%2=axisParity (chart f.toState r))
    (h : H≤Bight.level r (run f.toState v).pos) :
    ∃ u p, u≤v ∧ Record f.toState u r p ∧ Bight.level r p=H := by
  obtain ⟨j,w,d,e⟩ := Cairn.upward (Int.lt_of_le_of_lt (floor f r) b) a
    ⟨v,by rw [chart_pos];exact h⟩
  rw [chart_pos] at w
  refine ⟨j+1,(run f.toState (j+1)).pos,?_,⟨rfl,⟨j,rfl,Cairn.arrival d⟩,?_⟩,w⟩
  · exact Nat.le_of_not_lt fun l => (Int.not_lt_of_ge h) (by rw [←chart_pos];exact e v l)
  intro k l
  rw [w,←chart_pos]
  exact e k l

theorem through (a : High f t r o) (n : Nat)
    (h : Bight.level r o+2*(n:Int)≤Bight.level r (run f.toState v).pos) :
    ∃ u p d, u≤v ∧ Train f.toState r t o u p d ∧
      Bight.level r p=Bight.level r o+2*(n:Int) := by
  have b := a.high
  induction n with
  | zero =>
    refine ⟨t,o,0,?_,.start a.site,by omega⟩
    exact Nat.le_of_not_lt fun l => by have w := a.site.past v l;omega
  | succ n ih =>
    obtain ⟨j,p,d,_,z,x⟩ := ih (by omega)
    have y := aligned a
    obtain ⟨k,q,g,m,w⟩ := pick (by omega) (by omega) h
    exact ⟨k,q,d+debt r p q,g,z.step m (by omega),w⟩

#print axioms direction
#print axioms aligned
#print axioms floor
#print axioms pick
#print axioms through
end LangtonsAnt.Pigment.FinReach

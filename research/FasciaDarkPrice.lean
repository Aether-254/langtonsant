import FasciaDarkRoster
import WallGeometry
import MirrorSteep

namespace LangtonsAnt.Oblique.Fascia.Dark
open WidthTen Mirror Tilt DiagonalStrip

variable {s : State} {D : Row → Prop} {k T a b W : Nat} {L : Int}

def Price (a b W : Nat) : Prop :=
  let c := a-b
  let g := Nat.gcd (2*a) c
  14*a ≤ W + 8*c + g ∨ 15*a ≤ W + 11*c + g

private theorem detector (htm : Wall.Timed D k) (hsafe : Safe k D) (hr : Table D)
    {d c w : Int} (hd : 0 < d) (hc : 0 < c) (hf : FiniteSupport s.board)
    (hu : Unbounded s true) (hs : Band s true d c L w)
    (h₁ : w+8*c+(Int.gcd (2*d) c : Int) < 14*d)
    (h₂ : w+11*c+(Int.gcd (2*d) c : Int) < 15*d) : False := by
  obtain ⟨A,h₀,hf'⟩ := fresh true hf
  obtain ⟨X,Y,hX,hY,hl,hg⟩ := place s A L hd (Int.le_of_lt hc)
  have zone := Wall.locked (cap:=5) hd hc hl hg (by omega) hs
  have hwhite : ∀ p, X-2 ≤ advance true p → s.board p = false := fun p hp => hf' p (by omega)
  have guard : Fascia.Guard X (Y+1) (view true s) true := by
    refine ⟨zone.guard hY (by omega) hwhite,?_,?_⟩
    · intro i _ hx
      rw [view_run,view_x] at hx
      rw [view_run,view_weight]
      have hy := (hs i).2
      by_cases hh : Y+14 ≤ level true (run s i).pos
      · have hv := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hd)
        have hz := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt hc)
        rw [Int.mul_add,Int.mul_comm d 14] at hv
        rw [Int.mul_add,Int.mul_comm c 9] at hz
        rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_comm c 2] at hl
        omega
      · omega
    · intro _ i hx
      rw [view_run,view_x] at hx
      rw [view_run,view_weight]
      have := zone i (by omega) (by omega)
      omega
  apply incompatible (Y:=Y+1) hd hc hu hs
  apply stable htm hsafe hr _ _ _ guard
  · obtain ⟨j,hj⟩ := hu (X+12)
    exact ⟨j,by rw [view_run,view_x]; omega⟩
  · rw [view_x]; omega
  · intro p hp
    exact view_fresh hwhite p (by omega)
  · change (Y+1)%2 = axisParity (oppositeView s)
    rw [opposite_axis]
    omega

private theorem east (htm : Wall.Timed D k) (hsafe : Safe k D)
    (hr : Table D) (h : Tube s 0 a b L W) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Price a b W := by
  have ht : Band s true a (a-b:Nat) (-L-W) W := by
    intro n
    have hh := h n (Nat.zero_le _)
    have hz : (a:Int)*level true (run s n).pos - ((a-b:Nat):Int)*advance true (run s n).pos =
        -linear a b (run s n).pos := by
      have hc : ((a-b:Nat):Int) = (a:Int)-b := by omega
      simp only [hc,level,advance,weight,linear,↓reduceIte,Int.mul_neg,Int.mul_add,Int.sub_mul]
      omega
    rw [hz]
    omega
  apply Classical.byContradiction
  intro hno
  unfold Price at hno
  dsimp only at hno
  apply detector htm hsafe hr (by omega) (by omega) hf (south_of_east h (by omega) he) ht
  all_goals
    rw [show 2*(a:Int) = ((2*a : Nat):Int) by omega,Int.gcd_natCast_natCast]
    omega

theorem price (htm : Wall.Timed D k) (hsafe : Safe k D) (hr : Table D)
    (h : Tube s T a b L W) (hb : 0 < b) (hab : b < a) (hf : FiniteSupport s.board) :
    Price a b W := by
  have ht : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized (by omega) hb).escapes with he | hw
  · exact east htm hsafe hr ht hb hab hf' he
  · apply east htm hsafe hr (half_tube ht) hb hab (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem Price.linear (h : Price a b W) (hab : b < a) :
    14*b + 3*(a-b) + min (2*(a-b)) b ≤ W := by
  have := Nat.gcd_le_right (2*a) (by omega : 0 < a-b)
  unfold Price at h
  dsimp only at h
  omega

theorem Price.combine (h : Price a b W) (hab : b < a) (hg : 16*b ≤ W + 12*(a-b)) :
    248*b ≤ 17*W ∧ (W ≤ 15*b → 5*(a-b) ≤ b) ∧
    (17*W ≤ 248*b → ∃ m : Nat, a = 19*m ∧ b = 17*m ∧ W = 248*m) := by
  have := h.linear hab
  refine ⟨by omega,by omega,fun _ => ⟨b-8*(a-b),by omega,by omega,by omega⟩⟩

#print axioms price
#print axioms Price.combine
end LangtonsAnt.Oblique.Fascia.Dark

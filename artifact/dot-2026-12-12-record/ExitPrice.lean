import ExitFirst
import GapCombined

namespace LangtonsAnt.Oblique.Exit
open WidthTen Mirror Tilt DiagonalStrip
variable {s : State} {d c L W : Int} {D : Row → Prop} {k : Nat}

theorem width (htm : Wall.Timed D k) (hsafe : Wall.Safe true 7 k D)
    (hr : Table D) (hd : 0 < d) (hc : 0 < c) (hf : FiniteSupport s.board)
    (hu : Unbounded s true) (hs : Band s true d c L W) :
    14*d ≤ W+9*c+(Int.gcd (2*d) c : Int) := by
  by_cases hw : W+9*c+(Int.gcd (2*d) c : Int) < 14*d
  · obtain ⟨A,h₀,hf'⟩ := fresh true hf
    obtain ⟨X,Y,hX,hY,hl,hg⟩ := place s A L hd (Int.le_of_lt hc)
    have hzone := Wall.locked (cap:=6) hd hc hl hg hw hs
    have hraw : Raw (view true s) X (Y+1) := by
      intro t hx hx'
      simp only [view_run,view_x,view_weight] at hx hx' ⊢
      have := hzone t hx (by omega)
      omega
    have hwhite : ∀ p, X-1 ≤ advance true p → s.board p = false := fun p hp => hf' p (by omega)
    apply False.elim
    apply incompatible (Y:=Y+1) hd hc hu hs
    apply trapped htm hsafe hr _ _ _ hraw
    · obtain ⟨j,hj⟩ := hu (X+12)
      exact ⟨j,by rw [view_run,view_x]; omega⟩
    · rw [view_x]; omega
    · intro p hp
      exact view_fresh hwhite p hp
    · change (Y+1)%2 = axisParity (oppositeView s)
      rw [opposite_axis]
      omega
  · omega

def Price (a b W : Nat) : Prop :=
  14*a ≤ W + 9*(a-b) + Nat.gcd (2*a) (a-b)

variable {a b span T : Nat} {B : Int}

theorem east_price (htm : Wall.Timed D k) (hsafe : Wall.Safe true 7 k D)
    (hr : Table D) (h : Tube s 0 a b B span) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Price a b span := by
  have ht : Band s true a (a-b:Nat) (-B-span) span := by
    intro n
    have hh := h n (Nat.zero_le _)
    have hz : (a:Int)*level true (run s n).pos - ((a-b:Nat):Int)*advance true (run s n).pos =
        -linear a b (run s n).pos := by
      have hc : ((a-b:Nat):Int) = (a:Int)-b := by omega
      simp only [hc,level,advance,weight,linear,↓reduceIte,Int.mul_neg,Int.mul_add,Int.sub_mul]
      omega
    rw [hz]
    omega
  have h' := width htm hsafe hr (by omega) (by omega) hf (south_of_east h (by omega) he) ht
  rw [show 2*(a:Int) = ((2*a : Nat):Int) by omega,Int.gcd_natCast_natCast] at h'
  unfold Price
  omega

theorem price (htm : Wall.Timed D k) (hsafe : Wall.Safe true 7 k D)
    (hr : Table D) (h : Tube s T a b B span) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) : Price a b span := by
  have ht : Tube (run s T) 0 a b B span := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized (by omega) hb).escapes with he | hw
  · exact east_price htm hsafe hr ht hb hab hf' he
  · apply east_price htm hsafe hr (half_tube ht) hb hab (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem combined (hab : b < a) (hh : Price a b span) (hg : Gap.Price a b span) :
    14*b+4*(a-b) ≤ span ∧ 29*b ≤ 2*span ∧
    (2*span ≤ 29*b → ∃ m : Nat, a=9*m ∧ b=8*m ∧ span=116*m) := by
  have hc := Nat.gcd_le_right (2*a) (by omega : 0 < a-b)
  have hi := hg.inward (by omega)
  rw [ite_eq_right (by omega)] at hi
  unfold delta at hi
  unfold Price at hh
  refine ⟨by omega,by omega,fun _ => ⟨a-b,by omega,by omega,by omega⟩⟩

end LangtonsAnt.Oblique.Exit

import BastionFirst
import GapCombined

namespace LangtonsAnt.Oblique.Bastion
open WidthTen Mirror Tilt DiagonalStrip
variable {s : State} {d c L W : Int} {D : Row → Prop} {k : Nat}

theorem width (htm : Wall.Timed D k) (hsouth : Wall.Safe true 7 k D)
    (hsafe : Safe k D)
    (hr : Table D) (hd : 0 < d) (hc : 0 < c) (hf : FiniteSupport s.board)
    (hu : Unbounded s true) (hs : Band s true d c L W) :
    14*d ≤ W+8*c+(Int.gcd (2*d) c : Int) ∨ 15*d ≤ W+10*c+(Int.gcd (2*d) c : Int) := by
  by_cases hw : W+8*c+(Int.gcd (2*d) c : Int) < 14*d ∧
    W+10*c+(Int.gcd (2*d) c : Int) < 15*d
  · obtain ⟨A,h₀,hf'⟩ := fresh true hf
    obtain ⟨X,Y,hX,hY,hl,hg⟩ := place s A L hd (Int.le_of_lt hc)
    have hzone := Wall.locked (cap:=5) hd hc hl hg hw.1 hs
    have hraw : Raw (view true s) X (Y+1) := by
      intro t hx hx'
      simp only [view_run,view_x,view_weight] at hx hx' ⊢
      have := hzone t hx (by omega)
      omega
    have hclear : Clear X (Y+1) (view true s) := by
      intro t
      simp only [view_run,view_x,view_weight]
      rintro ⟨hx,hy|⟨hx',hy⟩|⟨hx',hy⟩⟩
      · have hh := Int.mul_le_mul_of_nonneg_left
          (show level true (run s t).pos ≤ Y-1 by omega) (Int.le_of_lt hd)
        have hn := Int.mul_le_mul_of_nonneg_left
          (show X-2 ≤ advance true (run s t).pos by omega) (Int.le_of_lt hc)
        have := (hs t).1
        omega
      · have := hzone t (by omega) (by omega)
        omega
      · have hh := Int.mul_le_mul_of_nonneg_left
          (show Y+14 ≤ level true (run s t).pos by omega) (Int.le_of_lt hd)
        have hn := Int.mul_le_mul_of_nonneg_left
          (show advance true (run s t).pos ≤ X+8 by omega) (Int.le_of_lt hc)
        rw [Int.mul_add,Int.mul_comm d 14] at hh
        rw [Int.mul_add,Int.mul_comm c 8] at hn
        rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_comm c 2] at hl
        have := (hs t).2
        omega
    have hwhite : ∀ p, X-1 ≤ advance true p → s.board p = false := fun p hp => hf' p (by omega)
    apply False.elim
    apply incompatible (Y:=Y+1) hd hc hu hs
    apply trapped htm hsouth hsafe hr _ _ _ hraw hclear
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
  14*a ≤ W + 8*(a-b) + Nat.gcd (2*a) (a-b) ∨
    15*a ≤ W + 10*(a-b) + Nat.gcd (2*a) (a-b)

variable {a b span T : Nat} {B : Int}

theorem east_price (htm : Wall.Timed D k) (hsouth : Wall.Safe true 7 k D)
    (hsafe : Safe k D)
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
  have h' := width htm hsouth hsafe hr (by omega) (by omega) hf (south_of_east h (by omega) he) ht
  rw [show 2*(a:Int) = ((2*a : Nat):Int) by omega,Int.gcd_natCast_natCast] at h'
  unfold Price
  omega

theorem price (htm : Wall.Timed D k) (hsouth : Wall.Safe true 7 k D)
    (hsafe : Safe k D)
    (hr : Table D) (h : Tube s T a b B span) (hb : 0 < b) (hab : b < a)
    (hf : FiniteSupport s.board) : Price a b span := by
  have ht : Tube (run s T) 0 a b B span := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized (by omega) hb).escapes with he | hw
  · exact east_price htm hsouth hsafe hr ht hb hab hf' he
  · apply east_price htm hsouth hsafe hr (half_tube ht) hb hab (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

end LangtonsAnt.Oblique.Bastion

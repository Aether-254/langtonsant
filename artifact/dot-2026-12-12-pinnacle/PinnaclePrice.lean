import PinnacleWindow
import GapCombined

namespace LangtonsAnt.Oblique.Pinnacle
open WidthTen Tilt DiagonalStrip

variable {s : State} {d c L H : Int} {k : Nat} {D : Row → Prop}

theorem width (hr : Roster D) (htm : TimedRight D k) (hsafe : Safe k D)
    (hpale : Wall.White) (hd : 0 < d) (hc : 0 < c) (hcd : c < d)
    (hf : FiniteSupport s.board) (he : EscapesEast s) (hs : Band s false d c L H)
    (hn : ¬EventuallyStandard s) : 14*d ≤ H + 10*c + (Int.gcd (2*d) c : Int) := by
  by_cases hu : H + 10*c + (Int.gcd (2*d) c : Int) < 14*d
  · obtain ⟨A,h₀,hf'⟩ := WhiteBarrier.white_east hf
    obtain ⟨X,Y,hX,hY,hl,hg⟩ := place s A L hd (Int.le_of_lt hc)
    have hzone := Wall.locked (cap := 7) hd hc hl hg hu hs
    have hguard : Wall.Guarded X (Y+1) 7 s :=
      hzone.guard hY (show s.pos.1 < X-2 by omega)
        (fun p hp => hf' p (by change X-2 ≤ p.1 at hp; omega))
    have hroof : Roof s X (Y+1) := by
      intro t
      constructor
      · intro h8
        have hw : weight (run s t).pos ≤ Y+12 := (hzone t
          (show X-2 ≤ (run s t).pos.1 by omega) (show (run s t).pos.1 ≤ X+(7:Nat)+1 by omega)).2
        omega
      · intro h9
        by_cases hy : Y+14 ≤ weight (run s t).pos
        · have hb := (hs t).2
          change d*weight (run s t).pos - c*(run s t).pos.1 ≤ L+H at hb
          have hb' := Int.mul_le_mul_of_nonneg_left hy (Int.le_of_lt hd)
          rw [Int.mul_add,Int.mul_comm d 14] at hb'
          rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_comm c 2] at hl
          rw [h9,Int.mul_add,Int.mul_comm c 9] at hb
          omega
        · omega
    obtain ⟨T,hT⟩ := captured hr htm hsafe hpale (by omega) (fun p hp => hf' p (by omega))
      (by omega) hguard hroof he
    exact (hn ⟨T,_,⟨.inl rfl,.inr rfl⟩,hT⟩).elim
  · omega

variable {a b W T : Nat} {B : Int}

def Price (a b W : Nat) : Prop :=
  14*b ≤ W + 10*(b-a) + Nat.gcd (2*b) (b-a)

theorem east_price (hr : Roster D) (htm : TimedRight D k) (hsafe : Safe k D)
    (hpale : Wall.White) (h : Tube s 0 a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Price a b W := by
  have ht : Band s false b (b-a:Nat) B W := by
    intro n
    have hh := h n (Nat.zero_le _)
    have hz : (b:Int)*level false (run s n).pos - ((b-a:Nat):Int)*advance false (run s n).pos =
        linear a b (run s n).pos := by
      have hc : ((b-a:Nat):Int) = (b:Int)-a := by omega
      simp only [hc,level,advance,weight,linear,Bool.false_eq_true,↓reduceIte,Int.mul_add,Int.sub_mul]
      omega
    rwa [hz]
  have hv := width hr htm hsafe hpale (by omega) (by omega) (by omega) hf he ht
    (Test.not_standard_of_unequal h ha (by omega) (by omega))
  rw [show 2*(b:Int) = ((2*b : Nat):Int) by omega,Int.gcd_natCast_natCast] at hv
  unfold Price
  omega

theorem price (hr : Roster D) (htm : TimedRight D k) (hsafe : Safe k D)
    (hpale : Wall.White) (h : Tube s T a b B W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) : Price a b W := by
  have ht : Tube (run s T) 0 a b B W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized ha (by omega)).escapes with he | hw
  · exact east_price hr htm hsafe hpale ht ha hab hf' he
  · apply east_price hr htm hsafe hpale (half_tube ht) ha hab (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

end LangtonsAnt.Oblique.Pinnacle

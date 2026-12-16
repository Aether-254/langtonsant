import FasciaRoster
import WallGeometry

namespace LangtonsAnt.Oblique.Fascia
open WidthTen Tilt DiagonalStrip

variable {s : State} {D : Row → Prop} {k T a b W : Nat} {L : Int}

def Price (a b W : Nat) : Prop :=
  let c := b-a
  let g := Nat.gcd (2*b) c
  14*b ≤ W + 9*c + g ∨ 15*b ≤ W + 11*c + g

private theorem detector (hr : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    {d c w : Int} (hd : 0 < d) (hc : 0 < c) (hf : FiniteSupport s.board)
    (he : EscapesEast s) (ht : Band s false d c L w) (hn : ¬EventuallyStandard s)
    (h₁ : w+9*c+(Int.gcd (2*d) c : Int) < 14*d)
    (h₂ : w+11*c+(Int.gcd (2*d) c : Int) < 15*d) : False := by
  obtain ⟨A,h₀,hwhite⟩ := WhiteBarrier.white_east hf
  obtain ⟨X,Y,hX,hY,hl,hu⟩ := place s A L hd (Int.le_of_lt hc)
  have zone := Wall.locked (cap:=6) hd hc hl hu (by omega) ht
  have inner : Wall.Guarded X (Y+1) 6 s :=
    zone.guard hY (show s.pos.1 < X-2 by omega)
      (fun p hp => hwhite p (by change X-2 ≤ p.1 at hp; omega))
  have guard : Guard X (Y+1) s := by
    refine ⟨inner,?_,by intro h; contradiction⟩
    intro i _ hx
    have hy : d * weight (run s i).pos - c * (run s i).pos.1 ≤ L+w := (ht i).2
    by_cases hh : Y+14 ≤ weight (run s i).pos
    · have hv := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hd)
      have hz := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt hc)
      rw [Int.mul_add,Int.mul_comm d 14] at hv
      rw [Int.mul_add,Int.mul_comm c 9] at hz
      rw [Int.mul_sub,Int.mul_one,Int.mul_sub,Int.mul_comm c 2] at hl
      omega
    · omega
  obtain ⟨n,hy,hdir,hm⟩ := seed hr htm hs (by omega : s.pos.1 < X)
    (fun p hp => hwhite p (by omega)) (by omega) guard he
  obtain ⟨t,hseed⟩ := canonical_seed (s := run s n) rfl hy hdir hm
  exact hn ⟨n+t,_,⟨.inl rfl,.inr rfl⟩,standard_of_suffix hseed⟩

private theorem east (hr : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (h : Tube s 0 a b L W) (ha : 0 < a) (hab : a < b)
    (hf : FiniteSupport s.board) (he : EscapesEast s) : Price a b W := by
  let c := b-a
  have hv (p : Point) : (b:Int)*weight p-c*p.1 = linear a b p := by
    have hc : (c:Int) = (b:Int)-a := by unfold c;omega
    simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
    omega
  have ht : Band s false b c L W := by
    intro t
    change L ≤ (b:Int)*weight (run s t).pos-c*(run s t).pos.1 ∧
      (b:Int)*weight (run s t).pos-c*(run s t).pos.1 ≤ L+W
    rw [hv]
    exact h t (Nat.zero_le _)
  apply Classical.byContradiction
  intro hno
  unfold Price at hno
  dsimp only at hno
  apply detector hr htm hs (by omega) (by unfold c;omega) hf he ht
    (Test.not_standard_of_unequal h ha (by omega) (by omega))
  all_goals
    rw [show 2*(b:Int) = ((2*b:Nat):Int) by omega,Int.gcd_natCast_natCast]
    unfold c
    omega

theorem price (hr : Roster D) (htm : TimedRight D k) (hs : Safe k D)
    (h : Tube s T a b L W) (ha : 0 < a) (hab : a < b) (hf : FiniteSupport s.board) :
    Price a b W := by
  have ht : Tube (run s T) 0 a b L W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  have hf' := finiteSupport_run _ hf T
  rcases (h.normalized ha (by omega)).escapes with he | hw
  · exact east hr htm hs ht ha hab hf' he
  · apply east hr htm hs (half_tube ht) ha hab (finiteSupport_rotate hf' .south)
    intro x
    obtain ⟨N,hN⟩ := hw (-x)
    refine ⟨N,fun i hi => ?_⟩
    rw [rotate_run]
    change x < -(run (run s T) i).pos.1
    have := hN i hi
    omega

theorem Price.linear (h : Price a b W) (hab : a < b) :
    14*a + 3*(b-a) + min (b-a) a ≤ W := by
  have := Nat.gcd_le_right (2*b) (by omega : 0 < b-a)
  unfold Price at h
  dsimp only at h
  omega

theorem Price.combine (h : Price a b W) (hab : a < b) (hg : 16*a ≤ W + 8*(b-a)) :
    44*a ≤ 3*W ∧ (W ≤ 15*a → 4*(b-a) ≤ a) ∧
    (3*W ≤ 44*a → ∃ m : Nat, a = 6*m ∧ b = 7*m ∧ W = 88*m) := by
  have := h.linear hab
  refine ⟨by omega,by omega,fun _ => ⟨b-a,by omega,by omega,by omega⟩⟩

#print axioms price
#print axioms Price.combine
end LangtonsAnt.Oblique.Fascia

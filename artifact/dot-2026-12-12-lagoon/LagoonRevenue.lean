import LagoonFee

/-! # Two more sparse checks give a six-unit low seam for k=2 -/
namespace LangtonsAnt.OddTransit.Lagoon
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
open RankPorts.Peek (bit)
variable {P : Nat} {r : Nat → Bool} {t : Int}

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem c011200 : Atoll.check 0 1 true 2 0 false=true := by decide +kernel
theorem c011211 : Atoll.check 0 1 true 2 1 true=true := by decide +kernel

set_option synthInstance.maxSize 2048 in
theorem deficit : ∀ e f : Fin 3, ∀ m n : Fin 3, ∀ z w : Bool,
    26 ≤ Ray.fee e m z + Ray.fee f n w →
    16 ≤ Tide.fee e m z + Tide.fee f n w →
    11 ≤ Gulf.fee true e m z + Gulf.fee false f n w →
    17 ≤ Atoll.fee true e m z + Atoll.fee false f n w →
    Atoll.gate e m z f n w → ¬Atoll.crowded e m z → ¬Atoll.crowded f n w →
    (e.val+m.val+bit z)%2=(f.val+n.val+bit w)%2 →
    fee true e m z + fee false f n w < 6 →
    (e.val=0 ∧ m.val=1 ∧ z=true ∧ f.val=2 ∧
      ((n.val=0 ∧ w=false) ∨ (n.val=1 ∧ w=true))) := by decide +kernel

theorem revenue (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hd' : wordDrift P r = (2,-2))
    (L : Roster P r t) (H : Roster P r (t+2))
    (hl : visits P r t≤7) (hh : visits P r (t+2)≤7) :
    6 ≤ cost L true + cost H false := by
  have h2 : 2 ≤ (wordDrift P r).1 := by rw [hd'];exact Int.le_refl _
  have ha := Atoll.revenue h hz h2 L H hl hh
  have hr := Ray.revenue Comet.checked h hz h2 L H
  have ht := Tide.revenue Tide.checked h hz h2 L H
  have hg := Pelagic.revenue h hz h2 L H
  have ho := Atoll.gate_ok L H h hz h2
  have hc : ¬Atoll.crowded (L.extra true).length (L.matched true) L.align := by
    rintro ⟨he,hm,ha⟩
    have hx : 9 ≤ visits P r (t+2) := Reef.nine h hz h2 L (s:=true) he hm ha
    omega
  have hd : ¬Atoll.crowded (H.extra false).length (H.matched false) H.align := by
    rintro ⟨he,hm,ha⟩
    have hx := Reef.nine h hz h2 H (s:=false) he hm ha
    simp only [neighbor,Bool.false_eq_true,↓reduceIte,show t+2-2=t by omega] at hx
    omega
  have he := L.extras_two h hd' hl
  have hf := H.extras_two h hd' hh
  apply Classical.byContradiction
  intro neg
  have bad := deficit ⟨(L.extra true).length,by omega⟩ ⟨(H.extra false).length,by omega⟩
    ⟨L.matched true,Nat.lt_succ_of_le (L.limit true)⟩
    ⟨H.matched false,Nat.lt_succ_of_le (H.limit false)⟩
    L.align H.align hr ht hg ha ho hc hd (Harbor.parity_seam h hd' L H) (Nat.lt_of_not_ge neg)
  simp only at bad
  obtain ⟨e,m,z,f,hp⟩ := bad
  have ok := Atoll.passes L H h hz h2
  rw [e,m,z,f] at ok
  rcases hp with ⟨n,w⟩|⟨n,w⟩
  · rw [n,w] at ok; exact ok c011200
  · rw [n,w] at ok; exact ok c011211

end LangtonsAnt.OddTransit.Lagoon

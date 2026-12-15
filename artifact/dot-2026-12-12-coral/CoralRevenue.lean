import CoralFee
import CoralMixed

/-!
# Two low faces pay at least six units at winding three and above

A low face is billed for its spare whites, plus two when the transits
are aligned and otherwise three minus the number of matched whites.
The total can be capped at four on each side. Combining the earlier
seam estimates leaves only three ordered pairs of face data.
-/
namespace LangtonsAnt.OddTransit.Coral
open TwoCellDiagonal Light Current Pelagic Wall
open Ray (Roster)
variable {P : Nat} {r : Nat → Bool} {t : Int}

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
theorem deficit : ∀ e f : Fin 4, ∀ m n : Fin 3, ∀ z w : Bool,
    26 ≤ Ray.fee e m z + Ray.fee f n w →
    16 ≤ Tide.fee e m z + Tide.fee f n w →
    11 ≤ Gulf.fee true e m z + Gulf.fee false f n w →
    17 ≤ Atoll.fee true e m z + Atoll.fee false f n w →
    Atoll.gate e m z f n w → ¬Atoll.crowded e m z → ¬Atoll.crowded f n w →
    fee e m z + fee f n w < 6 →
    ((e.val=0 ∧ m.val=2 ∧ z=true ∧ f.val=1 ∧ n.val=1) ∨
     (e.val=1 ∧ m.val=2 ∧ z=false ∧ f.val=1 ∧ n.val=1) ∨
     (e.val=2 ∧ m.val=2 ∧ z=false ∧ f.val=0 ∧ n.val=1)) := by decide +kernel

theorem revenue (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 3 ≤ (wordDrift P r).1)
    (L : Roster P r t) (H : Roster P r (t+2))
    (hl : visits P r t≤7) (hh : visits P r (t+2)≤7) :
    6 ≤ cost L true + cost H false := by
  have h2 : 2 ≤ (wordDrift P r).1 := by omega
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
  have he := L.total_eq
  have hf := H.total_eq
  apply Classical.byContradiction
  intro neg
  have bad := deficit ⟨(L.extra true).length,by omega⟩ ⟨(H.extra false).length,by omega⟩
    ⟨L.matched true,Nat.lt_succ_of_le (L.limit true)⟩
    ⟨H.matched false,Nat.lt_succ_of_le (H.limit false)⟩
    L.align H.align hr ht hg ha ho hc hd (Nat.lt_of_not_ge neg)
  rcases bad with ⟨e,m,z,f,n⟩|⟨e,m,z,f,n⟩|⟨e,m,z,f,n⟩
  · exact four h hz hk L H e f m n z
  · exact five L H h hz h2 e f m n z
  · exact Atoll.floor_blocked L H h hz h2 e m z f n

end LangtonsAnt.OddTransit.Coral

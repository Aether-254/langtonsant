import CurrentPrefix

/-!
# A single transit pair fixes both phase and lane displacement

The mass and spin strictly below a layer determine the journey
from its down-through to its up-through even when the chosen
period starts between the two transits. This is a necessary
condition for any nonzero diagonal winding, of either sign.
-/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {t : Int} {i j : Nat}

private theorem nonzero (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) :
    (wordDrift P r).1 ≠ 0 := by
  intro hk
  apply h.2.1
  change (wordDrift P r).1 + (wordDrift P r).2 = 0 at hz
  rw [hk,Int.zero_add] at hz
  exact Prod.ext hk hz

/-- One simultaneous quotient controls both the phase and the horizontal
    lift. It vanishes unless the lower excursion straddles phase zero. -/
theorem paired_quotient (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (q : Pair P r t i j) :
    ∃ z : Int, (i:Int) - j = 2*(mass P r t:Int) + P*z ∧
      x r i - x r j = spin P r t + (wordDrift P r).1*z := by
  obtain ⟨hi,hr⟩ := mem_layerPhases.mp q.above
  have ht := botLayer_le_layer (w:=r) hi
  rw [hr] at ht
  obtain ⟨ux,uc⟩ := profile h hz ht
  rw [pair_net q] at ux uc
  obtain ⟨z,hz'⟩ := ux
  refine ⟨z,?_,by omega⟩
  have hm := congrArg (fun a => (P:Int)*a) hz'
  simp only [Int.mul_sub,Int.mul_comm (wordDrift P r).1 z,
    ← Int.mul_assoc (P:Int) z] at hm
  apply Int.eq_of_mul_eq_mul_right (nonzero h hz)
  rw [Int.sub_mul,Int.add_mul]
  unfold score at uc
  unfold x at hm
  omega

theorem paired (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (q : Pair P r t i j) :
    i + (if i<j then P else 0) = j + 2*mass P r t ∧
    x r i - x r j + (if i<j then (wordDrift P r).1 else 0) = spin P r t := by
  obtain ⟨z,he,hs⟩ := paired_quotient h hz q
  have hi := (mem_layerPhases.mp q.above).1
  have hj := (mem_layerPhases.mp q.below).1
  have ne : i≠j := by
    intro e
    have := q.exits_up
    rw [e,q.exits_down] at this
    contradiction
  have hm := mass_bound hz t
  have hp : 0 ≤ (P:Int) := by omega
  have hu : z ≤ 0 := by
    apply Classical.byContradiction
    intro hn
    have hq := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤z by omega) hp
    rw [Int.mul_one] at hq
    omega
  have hl : -1 ≤ z := by
    apply Classical.byContradiction
    intro hn
    have hq := Int.mul_le_mul_of_nonneg_left (show z≤(-2:Int) by omega) hp
    omega
  by_cases hg : i<j
  · rw [ite_eq_left hg,ite_eq_left hg]
    have hn : z=-1 := by
      by_cases hm : z=0
      · rw [hm,Int.mul_zero] at he
        omega
      · omega
    rw [hn,Int.mul_neg,Int.mul_one] at he hs
    omega
  · rw [ite_eq_right hg,ite_eq_right hg]
    have hn : z=0 := by
      by_cases hm : z = -1
      · rw [hm,Int.mul_neg,Int.mul_one] at he
        omega
      · omega
    rw [hn,Int.mul_zero] at he hs
    omega

theorem roster (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (q : Ray.Roster P r t) :
    q.up + (if q.up<q.down then P else 0) = q.down + 2*mass P r t ∧
    difference r q.up q.down +
      (if q.up<q.down then (wordDrift P r).1 else 0) = spin P r t :=
  paired h hz (roster_pair q)

end LangtonsAnt.OddTransit.Current

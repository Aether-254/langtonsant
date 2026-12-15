import ReefFour

/-!
# The other alignment of the two transits

If the two single contributions share a lane, the triple of active
lanes is consecutive. Away from winding three, the previous lane is
empty and the remote odd row must pay for its missing input.
-/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic Wall
open RankPorts (laneOK)
open RankPorts.Peek (laneMin)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

private theorem side_lane (hk : 2 ≤ (wordDrift P r).1) (h₃ : (wordDrift P r).1 ≠ 3)
    (s : Bool) (x : Int) :
    jump P r (!s) x ≠ jump P r s (jump P r s x) := by
  intro he
  unfold jump at he
  rw [Int.emod_add_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero] at he
  have hd := Int.dvd_of_emod_eq_zero he
  have hp : (wordDrift P r).1 ∣ 3 := by
    cases s
    · rw [show x+delta (!false)-(x+delta false+delta false)=3 by simp [delta];omega] at hd
      exact hd
    · rw [show x+delta (!true)-(x+delta true+delta true)= -3 by simp [delta];omega] at hd
      exact Int.dvd_neg.mp hd
  have hh := Int.le_of_dvd (by decide) hp
  rw [show (wordDrift P r).1=2 by omega] at hp
  contradiction

theorem consecutive (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (h₃ : (wordDrift P r).1≠3)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) (hop : pos q (!s)=jump P r s (pos q s)) :
    9 ≤ visits P r (neighbor t s) := by
  let x := pos q s
  let y := pos q (!s)
  let v := jump P r s y
  let p := jump P r (!s) x
  let a := A P r t s
  let b := B P r t s
  have hp : y=jump P r s x := hop
  have hxy : x≠y := hp.symm ▸ Ne.symm (jump_ne hk s _)
  have hxv : x≠v := unaligned q ha s
  have hyv : y≠v := Ne.symm (jump_ne hk s _)
  have hpx : p≠x := jump_ne hk (!s) _
  have hpy : p≠y := by
    intro e
    exact hxv ((jump_flip (s:=s)).mp (Eq.symm e)).symm
  have hpv : p≠v := by
    change p ≠ jump P r s y
    rw [hp]
    exact side_lane hk h₃ _ _
  have hc (l : Int) : laneOK true (units x y l) (units v y l) (a l) (b l)=true := by
    have ht := center h hz hk q he hm l
    rw [←hop] at ht
    exact ht
  obtain ⟨⟨hx₁,hx₂,hx₃⟩,⟨hv₁,hv₂,hv₃⟩⟩ := doubled hc hxy hxy hxv hyv hyv
  have hc₁ := hc y
  have hc₂ := hc p
  simp [units,Ne.symm hpx,Ne.symm hpy,Ne.symm hpv,hxy,Ne.symm hyv] at hc₁ hc₂
  obtain ⟨hy₁,hy₂⟩ := pair_input hc₁
  have hp₀ := (no_input hc₂).2
  have cm : a x+a y+a v ≤ far P r t s := Reef.three h hz t s hxy (Ne.symm hxv) (Ne.symm hyv)
  have cx : laneMin false (b p) (a x) ≤ bill P r (neighbor t s) s x :=
    backtrack h hz hk q.odd s x (Int.emod_emod _ _)
  have cy : laneMin false (b x) (a y) ≤ bill P r (neighbor t s) s y := by
    rw [hp]
    exact pushed h hz hk q.odd s (lead q s)
  have cv : laneMin false (b y) (a v) ≤ bill P r (neighbor t s) s v :=
    pushed h hz hk q.odd s (lead q (!s))
  have ht := total P r t s
  have hf : far P r t s ≤ 6 ∨ 9 ≤ visits P r (neighbor t s) := by
    have hm0 : 3 ≤ laneMin false (b p) (a x) := by
      rw [hp₀]
      have hw : a x=1 ∨ a x=2 := by omega
      rcases hw with hw|hw <;> rw [hw] <;> decide
    have hw := two_slots h hz (neighbor t s) s hxv
    omega
  rcases hf with hf|hf
  case inr => exact hf
  rw [hp₀,show a x=1 by omega] at cx
  rw [show b x=3 by omega,show a y=2 by omega] at cy
  rw [show b y=2 by omega,show a v=3 by omega] at cv
  change 3 ≤ _ at cx
  change 1 ≤ _ at cy
  change 1 ≤ _ at cv
  have hh := three_slots h hz (neighbor t s) s hxy (Ne.symm hxv) (Ne.symm hyv)
  omega

end LangtonsAnt.OddTransit.Reef

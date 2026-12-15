import ReefEight

/-! # Exact traffic at a remote odd row with at most eight visits -/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic Wall
open RankPorts (laneOK)
open RankPorts.Peek (laneMin)
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

structure Thin (q : Ray.Roster P r t) (s : Bool) : Prop where
  exit : count P r (neighbor t s) s=1
  sep : pos q s ≠ pos q (!s)
  x : A P r t s (pos q s)=1
  u : A P r t s (jump P r s (pos q s))=2
  v : A P r t s (jump P r s (pos q (!s)))=3
  bx : B P r t s (pos q s)=3
  bv : B P r t s (jump P r s (pos q (!s)))=1
  out : bill P r (neighbor t s) s (jump P r s (pos q s))=1

theorem seven (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) (hvis : visits P r (neighbor t s) ≤ 7) :
    visits P r (neighbor t s)=7 ∧ (wordDrift P r).1=3 ∧
    pos q (!s)=jump P r s (pos q s) ∧ Thin q s := by
  have ht := total P r t s
  have hne : pos q s ≠ pos q (!s) := by
    intro hi
    have := coincident h hz hk q he hm ha hi
    omega
  have hop : pos q (!s) = jump P r s (pos q s) := by
    apply Classical.byContradiction
    intro hi
    have := (distinct h hz hk q he hm ha hne hi).1
    omega
  have h₃ : (wordDrift P r).1=3 := by
    apply Classical.byContradiction
    intro hi
    have := consecutive h hz hk hi q he hm ha hop
    omega
  let x := pos q s
  let y := pos q (!s)
  let v := jump P r s y
  let a := A P r t s
  let b := B P r t s
  have hxy : x≠y := hne
  have hxv : x≠v := unaligned q ha s
  have hyv : y≠v := Ne.symm (jump_ne hk s _)
  have hc (l : Int) : laneOK true (units x y l) (units v y l) (a l) (b l)=true := by
    have hw := center h hz hk q he hm l
    rw [←hop] at hw
    exact hw
  obtain ⟨⟨hx₁,hx₂,hx₃⟩,⟨hv₁,hv₂,hv₃⟩⟩ := doubled hc hxy hxy hxv hyv hyv
  have hc₁ := hc y
  simp [units,hxy,Ne.symm hyv] at hc₁
  obtain ⟨hy₁,hy₂⟩ := pair_input hc₁
  have cm : a x+a y+a v ≤ far P r t s := Reef.three h hz t s hxy (Ne.symm hxv) (Ne.symm hyv)
  have cy : laneMin false (b x) (a y) ≤ bill P r (neighbor t s) s y := by
    rw [show y=jump P r s x from hop]
    exact pushed h hz hk q.odd s (lead q s)
  have cv : laneMin false (b y) (a v) ≤ bill P r (neighbor t s) s v :=
    pushed h hz hk q.odd s (lead q (!s))
  have hh := two_slots h hz (neighbor t s) s hyv
  have hl : 1 ≤ laneMin false (b x) (a y) := by
    simp [laneMin,RankPorts.Peek.bit]
    omega
  have hge : 1 ≤ count P r (neighbor t s) s := by omega
  rw [show b x=3 by omega,show a y=2 by omega] at cy
  rw [show b y=2 by omega,show a v=3 by omega] at cv
  change 1 ≤ _ at cy
  change 1 ≤ _ at cv
  refine ⟨by omega,h₃,hop,by omega,hne,show a x=1 by omega,?_,
    show a v=3 by omega,show b x=3 by omega,show b v=1 by omega,?_⟩
  · rw [←hop]
    exact show a y=2 by omega
  · rw [←hop]
    exact show bill P r (neighbor t s) s y=1 by omega

theorem thin (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) (hvis : visits P r (neighbor t s) ≤ 8) :
    Thin q s := by
  by_cases h₈ : visits P r (neighbor t s)=8
  case neg => exact (seven h hz hk q he hm ha (by omega)).2.2.2
  have hf := saturated h hz hk q he hm ha h₈
  obtain ⟨_,hne,hop⟩ := eight h hz hk q he hm ha h₈
  have ht := total P r t s
  rw [hf.paid,h₈] at ht
  have hxu : pos q s ≠ jump P r s (pos q s) := Ne.symm (jump_ne hk s _)
  have hyv : pos q (!s) ≠ jump P r s (pos q (!s)) := Ne.symm (jump_ne hk s _)
  have huv : jump P r s (pos q s) ≠ jump P r s (pos q (!s)) := fun e => hne (jump_injective e)
  obtain ⟨⟨_,_,hs⟩,⟨_,_,hu⟩⟩ := doubled (center h hz hk q he hm) hne hxu (unaligned q ha s) hyv huv
  rw [hf.x] at hs
  rw [hf.v] at hu
  exact ⟨by omega,hne,hf.x,hf.u,hf.v,hs,by omega,hf.left⟩

end LangtonsAnt.OddTransit.Reef

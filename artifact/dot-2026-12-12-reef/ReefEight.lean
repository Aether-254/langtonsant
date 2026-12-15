import ReefThree

/-! # At eight remote visits both pairs of occupied lanes must be distinct -/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic Wall
open RankPorts (laneOK)
open RankPorts.Peek (laneMin)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

private theorem thick {x y : Nat} (hx : 5 ≤ x) (hu : x ≤ 6) (hy : 5 ≤ y) (hv : y ≤ 6) :
    3 ≤ laneMin false x y := by
  have ha : x=5 ∨ x=6 := by omega
  have hb : y=5 ∨ y=6 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

private theorem triple {a b c d : Nat} (h : laneOK true 3 0 a b=true)
    (g : laneOK true 0 3 c d=true) :
    5 ≤ b ∧ b ≤ 6 ∧ 5 ≤ c ∧ c ≤ 6 := by
  simp [laneOK] at h g
  omega

theorem coincident (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) (hs : pos q s = pos q (!s)) :
    9 ≤ visits P r (neighbor t s) := by
  let x := pos q s
  let v := jump P r s x
  let a := A P r t s
  let b := B P r t s
  have hxv : x≠v := Ne.symm (jump_ne hk s _)
  have hc (l : Int) : laneOK true (units x x l) (units v v l) (a l) (b l)=true := by
    have hh := center h hz hk q he hm l
    rw [←hs] at hh
    exact hh
  have hx := hc x
  have hv := hc v
  simp [units,hxv,Ne.symm hxv] at hx hv
  obtain ⟨h₁,h₂,h₃,h₄⟩ := triple hx hv
  have hm0 : laneMin false (b x) (a v) ≤ bill P r (neighbor t s) s v :=
    pushed h hz hk q.odd s (lead q s)
  have hl := thick h₁ h₂ h₃ h₄
  have hw := two_slots h hz (neighbor t s) s hxv
  have hf : 7 ≤ far P r t s := (pressure h hz hk q he hm ha).2.1 hs
  have ht := total P r t s
  omega

theorem eight (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) (hv : visits P r (neighbor t s)=8) :
    7 ≤ far P r t s ∧ pos q s ≠ pos q (!s) ∧ pos q (!s) ≠ jump P r s (pos q s) := by
  have h₃ : (wordDrift P r).1≠3 := by
    intro heq
    have hd : wordDrift P r = (3,-3) := by
      apply Prod.ext
      · exact heq
      · unfold layer weight at hz
        simp only
        omega
    exact (RankPorts.Gulf.crowded h hd q he hm ha).2 hv
  have hxy : pos q s ≠ pos q (!s) := by
    intro hi
    have := coincident h hz hk q he hm ha hi
    omega
  have hop : pos q (!s) ≠ jump P r s (pos q s) := by
    intro hi
    have := consecutive h hz hk h₃ q he hm ha hi
    omega
  have := (distinct h hz hk q he hm ha hxy hop).1
  exact ⟨by omega,hxy,hop⟩

theorem saturated (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) (hvis : visits P r (neighbor t s)=8) :
    Full q s := by
  obtain ⟨_,hne,hop⟩ := eight h hz hk q he hm ha hvis
  exact (distinct h hz hk q he hm ha hne hop).2 hvis

end LangtonsAnt.OddTransit.Reef

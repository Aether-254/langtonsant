import ReefEdge
import ReefSeven

/-!
# The pair of cells at the crowded corner

At the even row, X receives two near entries and one remote entry.
All three leave for U at the next odd row. U has exactly those three
entries. Returning to the even row in lane U leaves at most three
visits, including two from the remote odd row.
-/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic Wall
open RankPorts (laneOK)
open RankPorts.Peek (laneMin)
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

structure Outlet (q : Ray.Roster P r t) (s : Bool) : Prop where
  empty : slot P r (edge t s) (!s) false (pos q s)=0
  start : (cell P r (edge t s) (pos q s)).length=3
  short : (cell P r (edge t s) (jump P r s (pos q s))).length ≤ 3
  enter : 2 ≤ slot P r (edge t s) s true (jump P r s (pos q s))
  finish : (cell P r (neighbor t s) (jump P r s (pos q s))).length=3
  blank : slot P r (neighbor t s) s true (jump P r s (pos q s))=0

theorem outlet (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false)
    (hvis : visits P r (neighbor t s) ≤ 8) : Outlet q s := by
  let x := pos q s
  let y := pos q (!s)
  let u := jump P r s x
  let v := jump P r s y
  let E := edge t s
  let H := neighbor t s
  have ht := thin h hz hk q he hm ha hvis
  have hxu : x≠u := Ne.symm (jump_ne hk s _)
  have hxv : x≠v := unaligned q ha s
  have h₀ : slot P r E (!s) false x=0 := by
    rw [depart h hz q he hm]
    change units v u x=0
    simp [units,Ne.symm hxv,Ne.symm hxu]
  have h₁ : (cell P r E x).length=3 := by
    rw [←split_slots P r E s false,h₀,Nat.add_zero]
    exact ht.bx
  have h₂ : slot P r E s true u=2 := ht.u
  have h₃ : (cell P r E u).length ≤ 3 := by
    rw [←split_slots P r E s true,h₂,arrive h hz q he hm]
    change 2+units x y u ≤ 3
    simp only [units,ite_eq_right hxu]
    split <;> decide
  have hh : H%2=1 := by
    have ho := q.odd
    cases s <;> simp [H,neighbor] <;> omega
  have hc : edge H (!s)=E := by cases s <;> simp [H,E,edge,neighbor] <;> omega
  have ho : slot P r H (!s) false u=2 := by
    have hw := incoming h hz hh (!s) u
    rw [hc,Bool.not_not] at hw
    exact hw.symm.trans h₂
  have hi : slot P r H (!s) true u=3 := by
    have hw := outgoing h hz hh (!s) x
    rw [hc,Bool.not_not] at hw
    have eq : slot P r H (!s) true u=slot P r E s false x := by
      rw [hw]
      apply List.countP_congr
      intro i _
      simp only [beq_iff_eq,eq_comm (a:=jump P r (!s) _)]
      rw [eq_comm (a:=Light.lane P r i)]
      exact (jump_flip (s:=s)).symm
    rw [eq]
    exact ht.bx
  have hf : bill P r H s u=1 := ht.out
  unfold bill at hf
  have hu := split_slots P r H (!s) false u
  have hv := split_slots P r H (!s) true u
  rw [Bool.not_not] at hu hv
  exact ⟨h₀,h₁,h₃,Nat.le_of_eq h₂.symm,show (cell P r H u).length=3 by omega,
    show slot P r H s true u=0 by omega⟩

end LangtonsAnt.OddTransit.Reef

import PelagicSum

/-!
# Five crossings at any diagonal winding

One crowded side of an odd row requires high traffic into the next
odd row. This only uses the two occupied source lanes and one of
their shifted targets. The result is independent of the number of
other lanes, even if they carry nonzero traffic.
-/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Light Current
open RankPorts.Pressure (count)
open RankPorts.Peek (laneMin bit)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

theorem pressure (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) :
    5 ≤ count P r (neighbor t s) (!s) ∧
      (pos q s=pos q (!s) → 7 ≤ count P r (neighbor t s) (!s)) ∧
      (pos q (!s)=jump P r s (pos q s) → 6 ≤ count P r (neighbor t s) (!s)) := by
  have cut : count P r (neighbor t s) (!s) = count P r (edge t s) s := by
    rw [show neighbor t s=edge (edge t s) s by cases s <;> simp [neighbor,edge] <;> omega]
    exact cut_count h hz (edge t s) s
  rw [cut]
  let x := pos q s
  let y := pos q (!s)
  let j := jump P r s
  have hx : j x ≠ x := jump_ne hk s _
  have hy : j y ≠ y := jump_ne hk s _
  have ha : x≠j y := unaligned q ha s
  have hl (l : Int) : laneMin true (units x y l) (units (j y) (j x) l) ≤
      bill P r (edge t s) s l := lower h hz hk q he hm l
  have h₁ := hl x
  have h₂ := hl (j y)
  change 5 ≤ _ ∧ (x=y → _) ∧ (y=j x → _)
  by_cases eq : x=y
  · have h₃ := two_slots h hz (edge t s) s ha
    rw [eq] at h₁ h₂ h₃
    simp [units,hy,Ne.symm hy,laneMin,bit] at h₁ h₂
    omega
  · have hj : j x≠j y := fun e => eq (jump_injective e)
    have h₃ := hl y
    have h₄ := three_slots h hz (edge t s) s ha (Ne.symm eq) (Ne.symm hy)
    simp [units,hx,hy,Ne.symm hy,ha,Ne.symm ha,Ne.symm eq,eq,
      hj,laneMin,bit] at h₁ h₂ h₃
    by_cases e : y=j x
    · simp [←e] at h₃
      omega
    · simp [Ne.symm e] at h₃
      omega

theorem no_double (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (L : Ray.Roster P r t) (H : Ray.Roster P r (t+4))
    (he : (L.extra true).length=0) (hm : L.matched true=2) (ha : L.align=false)
    (hf : (H.extra false).length=0) (hn : H.matched false=2) (hb : H.align=false) :
    10 ≤ Wall.visits P r (t+2) := by
  have h₁ := (pressure h hz hk L he hm ha).1
  have h₂ := (pressure h hz hk H hf hn hb).1
  have h₃ : count P r (t+2) true + count P r (t+2) false = Wall.visits P r (t+2) :=
    Spark.total P r (t+2) _ true
  change 5 ≤ count P r (t+2) false at h₁
  change 5 ≤ count P r (t+4-2) true at h₂
  rw [show t+4-2=t+2 by omega] at h₂
  omega

end LangtonsAnt.OddTransit.Pelagic

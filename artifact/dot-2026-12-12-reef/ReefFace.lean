import PelagicPressure

/-! # Reading the middle layer from the far odd row -/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic
open RankPorts (laneOK)
open RankPorts.Peek (laneMin lane_ok)
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

def A (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :=
  slot P r (edge t s) s true

def B (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :=
  slot P r (edge t s) s false

def far (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :=
  count P r (neighbor t s) (!s)

theorem center (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (l : Int) : laneOK true (units (pos q s) (pos q (!s)) l)
      (units (jump P r s (pos q (!s))) (jump P r s (pos q s)) l)
      (A P r t s l) (B P r t s l)=true := by
  have hn : wordDrift P r ≠ (0,0) := by intro e;rw [e] at hk;contradiction
  have ht : RankPorts.parity (edge t s)=true := by
    have ho := q.odd
    cases s <;> simp [edge,RankPorts.parity] <;> omega
  have hw := Pelagic.compatible h hz hn (edge t s) (!s) l
  rw [ht,Bool.not_not,arrive h hz q he hm,depart h hz q he hm] at hw
  exact hw

theorem backtrack (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (ht : t%2=1) (s : Bool) (l : Int)
    (hl : l%(wordDrift P r).1=l) :
    laneMin false (B P r t s (jump P r (!s) l)) (A P r t s l) ≤
      bill P r (neighbor t s) s l := by
  have hn : wordDrift P r ≠ (0,0) := by intro e;rw [e] at hk;contradiction
  have hu : neighbor t s%2=1 := by cases s <;> simp [neighbor] <;> omega
  have hm : edge (neighbor t s) (!s)=edge t s := by
    cases s <;> simp [edge,neighbor] <;> omega
  have ha := incoming h hz hu (!s) l
  rw [hm,Bool.not_not] at ha
  have hb := outgoing h hz hu (!s) (jump P r (!s) l)
  rw [hm,Bool.not_not] at hb
  have he : B P r t s (jump P r (!s) l)=slot P r (neighbor t s) (!s) true l := by
    rw [B,hb]
    apply List.countP_congr
    intro i _
    simp only [beq_iff_eq,jump,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [show Light.lane P r i+delta (!s)-(l+delta (!s))=Light.lane P r i-l by omega,
      ←Int.emod_eq_emod_iff_emod_sub_eq_zero,hl]
    simp [Light.lane]
  have hw := (lane_ok (Pelagic.compatible h hz hn (neighbor t s) (!s) l)).1
  rw [Bool.not_not,show RankPorts.parity (neighbor t s)=false by simp [RankPorts.parity,hu]] at hw
  rw [he,A,ha]
  exact hw

theorem pushed (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1) (ht : t%2=1) (s : Bool) (i : Nat) :
    laneMin false (B P r t s (Light.lane P r i))
      (A P r t s (jump P r s (Light.lane P r i))) ≤
      bill P r (neighbor t s) s (jump P r s (Light.lane P r i)) := by
  have hp := backtrack h hz hk ht s (jump P r s (Light.lane P r i)) (Int.emod_emod _ _)
  have he : jump P r (!s) (jump P r s (Light.lane P r i))=Light.lane P r i := by
    unfold jump Light.lane
    rw [Int.emod_add_emod,Int.add_assoc,show delta s+delta (!s)=0 by cases s <;> rfl,
      Int.add_zero,Int.emod_emod]
  rwa [he] at hp

theorem fit (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0) (t : Int) (s : Bool) :
    count P r (edge t s) s = far P r t s := by
  rw [far,show neighbor t s=edge (edge t s) s by cases s <;> simp [neighbor,edge] <;> omega]
  exact (cut_count h hz (edge t s) s).symm

end LangtonsAnt.OddTransit.Reef

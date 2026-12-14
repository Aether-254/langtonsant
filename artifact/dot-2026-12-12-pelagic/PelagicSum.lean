import PelagicTally

/-! # Counting disjoint lanes without enumerating the winding -/
namespace LangtonsAnt.OddTransit.Pelagic
open TwoCellDiagonal Light Current
open RankPorts.Pressure (count)
open RankPorts.Peek (laneMin lane_ok)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

def bill (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) (l : Int) :=
  slot P r t s true l + slot P r t s false l

private theorem separate_two {x y : Int} (f : Nat → Int) (l : List Nat) (h : x≠y) :
    l.countP (fun i => f i == x) + l.countP (fun i => f i == y) ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp [List.countP_cons]
    split <;> split <;> grind

private theorem separate_three {x y z : Int} (f : Nat → Int) (l : List Nat)
    (h : x≠y) (g : z≠x) (k : z≠y) :
    l.countP (fun i => f i == x) + l.countP (fun i => f i == y) +
      l.countP (fun i => f i == z) ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp [List.countP_cons]
    split <;> split <;> split <;> grind

private theorem cap (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (t : Int) (s a : Bool) :
    (port P r t (if a then alpha r else beta r) s).length=count P r t s := by
  cases a
  · rfl
  · exact Spark.balance h hz t s

theorem two_slots (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (t : Int) (s : Bool) {x y : Int} (hxy : x≠y) :
    bill P r t s x + bill P r t s y ≤ 2*count P r t s := by
  have hi (a : Bool) : slot P r t s a x + slot P r t s a y ≤ count P r t s := by
    rw [←cap h hz t s a]
    exact separate_two _ _ hxy
  have := hi true
  have := hi false
  unfold bill
  omega

theorem three_slots (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (t : Int) (s : Bool) {x y z : Int} (hxy : x≠y) (hzx : z≠x) (hzy : z≠y) :
    bill P r t s x + bill P r t s y + bill P r t s z ≤ 2*count P r t s := by
  have hi (a : Bool) : slot P r t s a x + slot P r t s a y + slot P r t s a z ≤ count P r t s := by
    rw [←cap h hz t s a]
    exact separate_three _ _ hxy hzx hzy
  have := hi true
  have := hi false
  unfold bill
  omega

theorem lower (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2) (l : Int) :
    laneMin true (units (pos q s) (pos q (!s)) l)
      (units (jump P r s (pos q (!s))) (jump P r s (pos q s)) l) ≤
      bill P r (edge t s) s l := by
  have hn : wordDrift P r ≠ (0,0) := by intro e;rw [e] at hk;contradiction
  have ht : RankPorts.parity (edge t s)=true := by
    have ho := q.odd
    cases s <;> simp [edge,RankPorts.parity] <;> omega
  have hw := (lane_ok (compatible h hz hn (edge t s) (!s) l)).1
  rw [ht,Bool.not_not,arrive h hz q he hm,depart h hz q he hm] at hw
  exact hw

end LangtonsAnt.OddTransit.Pelagic

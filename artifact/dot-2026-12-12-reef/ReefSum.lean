import ReefLocal

/-! # Accumulating input loads on disjoint named lanes -/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic
open RankPorts.Pressure (count)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

private theorem separate {x y z : Int} (f : Nat → Int) (l : List Nat)
    (h : x≠y) (g : z≠x) (k : z≠y) :
    l.countP (fun i => f i == x) + l.countP (fun i => f i == y) +
      l.countP (fun i => f i == z) ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp [List.countP_cons]
    split <;> split <;> split <;> grind

private theorem plus_one {x y z w : Int} (f : Nat → Int) (l : List Nat)
    (h : x≠y) (g : z≠x) (k : z≠y) (hx : w≠x) (hy : w≠y) (hz : w≠z) :
    l.countP (fun i => f i == x) + l.countP (fun i => f i == y) +
      l.countP (fun i => f i == z) + l.countP (fun i => f i == w) ≤ l.length := by
  have hs := separate f (l.filter (fun i => !(f i == w))) h g k
  have hh (a : Int) (ha : w≠a) :
      (l.filter (fun i => !(f i == w))).countP (fun i => f i == a) =
        l.countP (fun i => f i == a) := by
    rw [List.countP_filter]
    apply List.countP_congr
    intro i _
    simp
    grind
  rw [hh x hx,hh y hy,hh z hz,←List.countP_eq_length_filter] at hs
  have ht (xs : List Nat) : xs.countP (fun i => !(f i == w)) + xs.countP (fun i => f i == w) = xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [List.countP_cons];by_cases e : f i=w <;> simp [e] <;> omega
  have := ht l
  omega

theorem three (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (t : Int) (s : Bool) {x y z : Int} (hxy : x≠y) (hzx : z≠x) (hzy : z≠y) :
    A P r t s x + A P r t s y + A P r t s z ≤ far P r t s := by
  rw [←fit h hz]
  unfold count
  rw [←Spark.balance h hz]
  exact separate (Light.lane P r) (port P r (edge t s) (alpha r) s) hxy hzx hzy

theorem four (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (t : Int) (s : Bool) {x y z w : Int} (hxy : x≠y) (hzx : z≠x) (hzy : z≠y)
    (h₁ : w≠x) (h₂ : w≠y) (h₃ : w≠z) :
    A P r t s x + A P r t s y + A P r t s z + A P r t s w ≤ far P r t s := by
  rw [←fit h hz]
  unfold count
  rw [←Spark.balance h hz]
  exact plus_one (Light.lane P r) (port P r (edge t s) (alpha r) s) hxy hzx hzy h₁ h₂ h₃

theorem total (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) :
    far P r t s + count P r (neighbor t s) s = Wall.visits P r (neighbor t s) := by
  rw [Nat.add_comm]
  exact Spark.total _ _ _ _ _

end LangtonsAnt.OddTransit.Reef

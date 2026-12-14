import CurrentMap

/-!
# A current for arbitrary integer weights

At each level subtract the weight of the arrivals from the upper
half-space from the weight of departures to it. Equivalently, use
arrivals minus departures on the lower face. Summing oriented port
balances therefore adds the two step constants, not their difference.
-/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal Light
variable {P : Nat} {r : Nat → Bool} {t : Int}

def net (P : Nat) (r : Nat → Bool) (t : Int) (w : Nat → Int) :=
  weight w (port P r t (beta r) true) - weight w (port P r t (alpha r) true)

private theorem decompose (xs : List Nat) (f : Nat → Bool) (w : Nat → Int) :
    weight w (xs.filter (fun i => f i==true)) + weight w (xs.filter (fun i => f i==false)) =
      weight w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : f x <;> simp [weight,hx] at ih ⊢ <;> omega

theorem dual (P : Nat) (r : Nat → Bool) (t : Int) (w : Nat → Int) :
    net P r t w =
      weight w (port P r t (alpha r) false) - weight w (port P r t (beta r) false) := by
  have := decompose (layerPhases P r t) (alpha r) w
  have := decompose (layerPhases P r t) (beta r) w
  unfold net port
  omega

/-- One-way count from t into t+1. -/
def up (P : Nat) (r : Nat → Bool) (t : Int) := Spark.traffic P r t (beta r) true

theorem step (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    {d a b : Int} {w : Nat → Int}
    (hf : ∀ i ∈ port P r t (beta r) true, d ∣ w (nextPhase P i) - w i - a)
    (hb : ∀ i ∈ port P r (t+1) (beta r) false, d ∣ w (nextPhase P i) - w i - b) :
    d ∣ net P r (t+1) w - net P r t w - (up P r t : Int)*(a+b) := by
  have ht := transport h hz hf
  have hu := transport h hz hb
  have he : edge (t+1) false = t := by simp [edge]
  have hc : Spark.traffic P r (t+1) (beta r) false = up P r t := cut_count h hz t true
  simp only [he,Bool.not_false,hc] at hu
  rw [dual,net,Int.mul_add]
  change d ∣ weight w (port P r (t+1) (alpha r) false) -
    weight w (port P r t (beta r) true) - (up P r t:Int)*a at ht
  have sum := Int.dvd_add ht hu
  rw [show weight w (port P r (t+1) (alpha r) false) -
        weight w (port P r (t+1) (beta r) false) -
        (weight w (port P r t (beta r) true) - weight w (port P r t (alpha r) true)) -
        ((up P r t:Int)*a+(up P r t:Int)*b) =
      (weight w (port P r (t+1) (alpha r) false) -
       weight w (port P r t (beta r) true) - (up P r t:Int)*a) +
      (weight w (port P r t (alpha r) true) -
       weight w (port P r (t+1) (beta r) false) - (up P r t:Int)*b) by omega]
  exact sum

def stride (t : Int) (s : Bool) : Int :=
  if t%2=0 then if s then 1 else -1 else 0

theorem stride_step {i : Nat} {s : Bool} (hi : i ∈ port P r t (beta r) s) :
    i < P ∧ stepX (outDir r i) = stride t s := by
  obtain ⟨hm,hs⟩ := List.mem_filter.mp hi
  obtain ⟨hi,ht⟩ := mem_layerPhases.mp hm
  refine ⟨hi,?_⟩
  have hh := inDir_horizontal_eq r i
  rw [ht] at hh
  obtain rfl := (beq_iff_eq.mp hs).symm
  cases hd : inDir r i <;> cases hc : r i <;>
    simp [beta,outDir,turn,hd,hc,stepX,Direction.horizontal,Direction.left,Direction.right,
      stride] at hh ⊢ <;> omega

end LangtonsAnt.OddTransit.Current

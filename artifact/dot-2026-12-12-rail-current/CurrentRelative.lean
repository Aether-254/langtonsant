import CurrentBuckets

/-! # Wall-relative conversion for the two one-way buckets -/
namespace LangtonsAnt.OddTransit.Current
open TwoCellDiagonal
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool} {f : Bool → Nat}

/-- f false counts vertical departures away from the chosen wall;
    f true counts horizontal departures. -/
def Buckets (P : Nat) (r : Nat → Bool) (t : Int) (s : Bool) (f : Bool → Nat) :=
  (if s then 2*(mass P r t + (f false + f true)) = P else mass P r t = f false + f true) ∧
  spin P r t = (f true:Int) - f false + if s then (wordDrift P r).1 else 0

theorem bottom (P : Nat) (r : Nat → Bool) (d : Nat) :
    Buckets P r (botLayer P r+d) false (bucket P r d) := by
  simpa [Buckets] using lower_buckets P r d

theorem complement {g : Bool → Nat} (h : Buckets P r t false g)
    (ht : 2*(f false+g true+f true+g false)=P)
    (hs : ((f false+g true:Nat):Int) - (f true+g false:Nat) = (wordDrift P r).1) :
    Buckets P r t true f := by
  simp [Buckets] at h ⊢
  omega

theorem relative (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hb : Buckets P r t s f) (q : Ray.Roster P r t) :
    let a := if s then q.down else q.up
    let b := if s then q.up else q.down
    a + (if a<b then P else 0) = b + 2*(f false+f true) ∧
      x r a - x r b + (if a<b then (wordDrift P r).1 else 0) =
        (f (!s):Int) - f s := by
  have ne : q.up≠q.down := by
    intro e
    have := q.up_beta
    rw [e,q.down_beta] at this
    contradiction
  obtain ⟨hp,hx⟩ := roster h hz q
  cases s <;> simp [Buckets,difference] at hb hx ⊢ <;> split <;> split at hp <;> omega

theorem relative_three (h : ConsistentWord P r) (hd : wordDrift P r=(3,-3))
    (hb : Buckets P r t s f) (q : Ray.Roster P r t) :
    q.align=true ↔ ((f true:Int) - f false)%3=1 := by
  rw [align_three h hd]
  cases s <;> simp [Buckets,hd] at hb <;> omega

theorem relative_two (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hp : P%4=0) (hb : Buckets P r t s f) (q : Ray.Roster P r t) :
    q.align=true ↔ (f false+f true)%2=1 := by
  rw [align_two h hd]
  cases s <;> simp [Buckets] at hb <;> omega

end LangtonsAnt.OddTransit.Current

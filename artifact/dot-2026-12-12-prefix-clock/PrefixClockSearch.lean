import FrontClockSearch

/-!
# Deadline obstruction for consecutive axial records

A quick run is required to hit every one of several successive fresh
columns strictly before its own linear deadline. Pair time is counted
backwards from the final deadline. Each hit consumes one pending target;
all actual turns and board updates use the partial-view semantics from
FrontClockSearch, without a finite spatial truncation.
-/

namespace LangtonsAnt.FrontClock.Prefix

/-- There are `count` columns still to hit, starting at `r+1`; `f` counts
time in pairs to the last deadline. A successful check excludes a quick run. -/
def check (rate : Nat) :
    Nat → List Bool → View → Int → Int → Bool → Int → Nat → Bool
  | 0, _, _, _, _, _, _, count => decide (0 < count)
  | _+1, _, _, _, _, _, _, 0 => false
  | f+1, bits, v, x, y, e, r, count+1 =>
    if x + (f+1:Nat) ≤ r+1 + (rate*count:Nat) then true
    else
      branch (v x y) bits fun c bs =>
        let z := y + dy e c
        let w := put v x y (!c)
        branch (w x z) bs fun d ds =>
          let a := east e c d
          let i := x + dx a
          let u := put w x z (!d)
          if r < i then check rate f ds u i z a (r+1) count
          else check rate f ds u i z a r (count+1)

private theorem branch_split {k : Bool → List Bool → Bool}
    (hs : ∀ c bits, k c (bits ++ [false]) = true →
      k c (bits ++ [true]) = true → k c bits = true)
    (c : Option Bool) (bits : List Bool)
    (h0 : branch c (bits ++ [false]) k = true)
    (h1 : branch c (bits ++ [true]) k = true) :
    branch c bits k = true := by
  cases c with
  | some b => exact hs b bits h0 h1
  | none =>
    cases bits with
    | nil => change (k false [] && k true []) = true; rw [Bool.and_eq_true]; exact ⟨h0,h1⟩
    | cons b bs => exact hs b bs h0 h1


theorem split_check {rate f count : Nat} {bits : List Bool} {v : View}
    {x y r : Int} {e : Bool}
    (h0 : check rate f (bits ++ [false]) v x y e r count = true)
    (h1 : check rate f (bits ++ [true]) v x y e r count = true) :
    check rate f bits v x y e r count = true := by
  induction f generalizing bits v x y e r count with
  | zero => exact h0
  | succ f ih =>
    cases count with
    | zero => contradiction
    | succ count =>
      rw [check] at h0 h1 ⊢
      split at h0 <;> rename_i h
      · rw [ite_eq_left h]
      rw [ite_eq_right h] at h1 ⊢
      refine branch_split ?_ _ _ h0 h1
      intro c bs
      dsimp only
      refine branch_split ?_ _ _
      intro d ds
      split <;> exact ih

end LangtonsAnt.FrontClock.Prefix

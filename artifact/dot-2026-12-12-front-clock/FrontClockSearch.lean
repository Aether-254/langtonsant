import Symmetry

/-!
# A symbolic first-record clock for the axial direction

At a fresh east arrival, the clock is determined by five sites immediately
behind the ant. The west half-plane outside the tested sites is entirely
arbitrary. We reveal an unknown color on its first read only; a revisited
cell always uses its most recent value.

Time in the checker is measured in pairs (vertical, then horizontal).
The goal is the first hit one column further east, not an arbitrary later hit.
-/

namespace LangtonsAnt.FrontClock

abbrev View := Int → Int → Option Bool

def fresh : View := fun x _ => if 0 ≤ x then some false else none

def put (v : View) (x y : Int) (c : Bool) : View :=
  fun i j => if i = x ∧ j = y then some c else v i j

def five : View := put (put (put (put fresh (-1) (-1) false) (-1) 0 true)
  (-1) 1 false) (-2) 0 true

def eight : View := put (put five (-2) 0 false) (-1) 2 false

/-- Half-credit of a full state. -/
def credit (s : State) : Nat :=
  let x := s.pos.1
  let y := s.pos.2
  if (!s.board (x-1,y-1)) && s.board (x-1,y) && (!s.board (x-1,y+1)) then
    if s.board (x-2,y) then 5 else if s.board (x-1,y+2) then 0 else 8
  else 0

/-- A sound lower bound on the arrival credit. -/
def low (v : View) (x y : Int) : Nat :=
  if (v (x-1) (y-1) == some false) && (v (x-1) y == some true) &&
      (v (x-1) (y+1) == some false) then
    if v (x-2) y == some true then 5
    else if v (x-1) (y+2) == some false then
      if v (x-2) y == some false then 8 else 5
    else 0
  else 0

def branch (c : Option Bool) (bits : List Bool)
    (k : Bool → List Bool → Bool) : Bool :=
  match c with
  | some b => k b bits
  | none =>
    match bits with
    | [] => k false [] && k true []
    | b::bs => k b bs

def dy (e c : Bool) : Int := if e == c then 1 else -1

def east (e c d : Bool) : Bool := (e == c) != d

def dx (e : Bool) : Int := if e then 1 else -1

/-- A positive result certifies a bound. When the forced prefix is empty,
every unknown read is branched over; finite prefixes are only for subdividing
a kernel check into smaller pieces. -/
def check : Nat → List Bool → View → Int → Int → Bool → Bool
  | 0, _, _, _, _, _ => true
  | f+1, bits, v, x, y, e =>
    if 0 < x then decide (f+1 ≤ low v x y)
    else if x + f ≤ 0 then true
    else
      branch (v x y) bits fun c bs =>
        let z := y + dy e c
        let w := put v x y (!c)
        branch (w x z) bs fun d ds =>
          let r := east e c d
          check f ds (put w x z (!d)) (x + dx r) z r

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

/-- Both extensions cover the next unknown read. -/
theorem split_check {f : Nat} {bits : List Bool} {v : View} {x y : Int} {e : Bool}
    (h0 : check f (bits ++ [false]) v x y e = true)
    (h1 : check f (bits ++ [true]) v x y e = true) :
    check f bits v x y e = true := by
  induction f generalizing bits v x y e with
  | zero => rfl
  | succ f ih =>
    rw [check] at h0 h1 ⊢
    split at h0 <;> rename_i ha
    · rw [ite_eq_left ha]; exact h0
    rw [ite_eq_right ha] at h1 ⊢
    split at h0 <;> rename_i hb
    · rw [ite_eq_left hb]
    rw [ite_eq_right hb] at h1 ⊢
    refine branch_split ?_ _ _ h0 h1
    intro c bs
    dsimp only
    exact branch_split (fun d ds => ih) _ _

end LangtonsAnt.FrontClock

import FrontClockSearch

/-!
# A pattern clock for a stronger directional bound

The primitive partial views and pair updates are those of FrontClockSearch.
Instead of a hand-coded five-bit potential, use a small descending family
of sufficient patterns. Each matched pattern certifies a credit at departure
and certifies its own source case once for all unspecified west colors.
-/

namespace LangtonsAnt.FrontClock.Refined

abbrev Pattern := List (Int × Int × Bool)

def p2 : Pattern := [(-1,-1,false),(-1,0,true)]
def p6 : Pattern := (-2,0,true) :: (-1,1,false) :: p2
def q6 : Pattern := (-1,2,false) :: (-1,1,false) :: p2
def p8 : Pattern := (-2,0,false) :: q6

def p10 : Pattern :=
   [(-2,-2,false),(-2,-1,true),(-3,-1,false),(-3,-2,false)] ++
   ((List.range 25).map fun (n : Nat) =>
     let y := (n:Int)-12
     ((-1:Int),y,decide (y = -2 ∨ y = 0))) ++ [(-2,0,false)]

def seed : Pattern → View
  | [] => fresh
  | (i,j,b)::ps => put (seed ps) i j b

def fits (v : View) (x y : Int) (ps : Pattern) : Bool :=
  ps.all fun a => v (x+a.1) (y+a.2.1) == some a.2.2

def score (v : View) (x y : Int) : Nat :=
  if fits v x y p10 then 10
  else if fits v x y p8 then 8
  else if fits v x y p6 then 6
  else if fits v x y q6 then 6
  else if fits v x y p2 then 2
  else 0

def credit (s : State) : Nat :=
  score (fun i j => some (s.board (i,j))) s.pos.1 s.pos.2

/-- A positive result certifies a bound. When the forced prefix is empty,
every unknown read is branched over; finite prefixes are only for subdividing
a kernel check into smaller pieces. -/
def check : Nat → List Bool → View → Int → Int → Bool → Bool
  | 0, _, _, _, _, _ => true
  | f+1, bits, v, x, y, e =>
    if 0 < x then decide (f+1 ≤ score v x y)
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

end LangtonsAnt.FrontClock.Refined

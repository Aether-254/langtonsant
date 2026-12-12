import FrontClockSearch

/-!
# A finite search for fast translating east-record windows

In a translating orbit advancing two columns, one can choose a fresh record
whose *first* gap is at most half a period. Four columns of the initial
board must agree with their translated copies at the next double record.
The search logs just the initial values it actually reads in those columns.

A secondary search can discard westward excursions cheaply. It forgets all
west colors, allowing re-entry at any parity-compatible height at minimum
possible time cost. A negative result there forces the full checker to keep
searching, never to certify anything.
-/

namespace LangtonsAnt.FrontClock.Double

abbrev Log := List (Int × Int × Bool)

def remember (v : View) (l : Log) (x y : Int) (c : Bool) : Log :=
  if -4 ≤ x ∧ x < 0 ∧ v x y = none then (x,y,c)::l else l

def clash (v : View) (l : Log) (y : Int) : Bool :=
  if 2 < y.natAbs then true else
  l.any fun a => v (2+a.1) (y+a.2.1) == some (!a.2.2)

def forget (v : View) : View :=
  fun x y => if 0 ≤ x then v x y else none

def spots : List Int := [-14,-12,-10,-8,-6,-4,-2,0,2,4,6,8,10,12,14]

def cost (x y j : Int) : Nat := max x.natAbs (j-y).natAbs

/-- Sound over-approximation, used only for pruning. The depth parameter
counts recursive calls; reaching depth zero is inconclusive. -/
def probe : Nat → Nat → View → Log → Int → Int → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | depth+1, f, v, l, x, y, e =>
    if 2 ≤ x then clash v l y
    else if x + f < 2 ∨ f+2 < y.natAbs then true
    else if x < 0 then
      if x + f ≤ 12 then
        spots.all fun j =>
          let t := cost x y j
          if f < t+2 ∨ f+2 < t+j.natAbs then true
          else probe depth (f-t) (forget v) l 0 j true
      else false
    else
      branch (v x y) [] fun c _ =>
        let z := y + dy e c
        let w := put v x y (!c)
        branch (w x z) [] fun d _ =>
          let r := east e c d
          probe depth (f-1) (put w x z (!d)) l (x+dx r) z r

/-- `cap` bounds the first gap in steps, `f` bounds the remaining
time in vertical-horizontal pairs, and `seen` records a hit at x=1. -/
def check (cap : Nat) : Nat → List Bool → View → Log → Int → Int → Bool → Bool → Bool
  | 0, _, v, l, x, y, _, _ => if 2 ≤ x then clash v l y else true
  | f+1, bits, v, l, x, y, e, seen =>
    if 2 ≤ x then clash v l y
    else if x + (f+1:Nat) < 2 ∨ f+3 < y.natAbs ∨
        (seen = false ∧ x < 1 ∧ 2*(x + (f+1:Nat)) < (cap:Int)+2) then true
    else if x < 0 ∧ x + (f+1:Nat) ≤ 12 ∧
        probe (f+2) (f+1) v l x y e = true then true
    else
      branch (v x y) bits fun c bs =>
        let z := y + dy e c
        let w := put v x y (!c)
        let m := remember v l x y c
        branch (w x z) bs fun d ds =>
          let r := east e c d
          check cap f ds (put w x z (!d)) (remember w m x z d)
            (x+dx r) z r (seen || x == 1)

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
theorem split_check {cap f : Nat} {l : Log} {seen : Bool} {bits : List Bool} {v : View} {x y : Int} {e : Bool}
    (h0 : check cap f (bits ++ [false]) v l x y e seen = true)
    (h1 : check cap f (bits ++ [true]) v l x y e seen = true) :
    check cap f bits v l x y e seen = true := by
  induction f generalizing bits v l x y e seen with
  | zero => exact h0
  | succ f ih =>
    rw [check] at h0 h1 ⊢
    split at h0 <;> rename_i ha
    · rw [ite_eq_left ha]; exact h0
    rw [ite_eq_right ha] at h1 ⊢
    split at h0 <;> rename_i hb
    · rw [ite_eq_left hb]
    rw [ite_eq_right hb] at h1 ⊢
    split at h0 <;> rename_i hp
    · rw [ite_eq_left hp]
    rw [ite_eq_right hp] at h1 ⊢
    refine branch_split ?_ _ _ h0 h1
    intro c bs
    dsimp only
    exact branch_split (fun d ds => ih) _ _

end LangtonsAnt.FrontClock.Double

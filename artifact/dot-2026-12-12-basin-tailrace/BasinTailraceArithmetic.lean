import BasinTailraceAccount

/-!
# Scalar bills and exact 9-per-column restrictions

An isolated column has only a two-time bonus. Longer runs have
a three-time bonus. The bounds below use those actual credits
and round the peak charge at each run separately.
-/
namespace LangtonsAnt.Basin.Tailrace
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

def Close (m n : Nat) := (m=3 ∧ n=9) ∨ (m=5 ∧ n=16)

theorem arithmetic (h : 1≤m) (p : Aqueduct.charge m ≤ n) :
    let b := if m=1 then 1 else 0
    9*m+b ≤ 2*(m+n)+3 ∧
    28*m+3*b ≤ 6*(m+n)+14 ∧
    (9*m+b = 2*(m+n)+3 ↔ Close m n) := by
  unfold Aqueduct.charge Aqueduct.extra at p
  unfold Close
  dsimp only
  split <;> omega

def credit (s : State) (q : Bool) (P k : Nat) (r d c : Int) :=
  Close (extent k (columns s q P k r) c) (share s q P k r d c).length

def Trim (s : State) (q : Bool) (P k : Nat) (r d : Int) :=
  ∀ c, c∈starts k (columns s q P k r) → credit s q P k r d c

theorem each (w : Aqueduct.WallCost s q P k r d) (a : 0<k)
    (h : c∈starts k (columns s q P k r)) :
    let m := extent k (columns s q P k r) c
    let n := (share s q P k r d c).length
    let b := if (c+1)%(k:Int)∉columns s q P k r then 1 else 0
    9*m+b ≤ 2*(m+n)+3 ∧
    28*m+3*b ≤ 6*(m+n)+14 ∧
    (9*m+b = 2*(m+n)+3 ↔ credit s q P k r d c) := by
  have v := maximal (residues s q P a r) h
  have y := arithmetic v.pos (w.run_price c h)
  simp only [isolated v] at y
  exact y

end LangtonsAnt.Basin.Tailrace

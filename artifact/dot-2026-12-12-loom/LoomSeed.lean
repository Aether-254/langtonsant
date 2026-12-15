import LoomTile

/-!
# A finite four-column fixture

The lower cut of row 0 is crossed 21 times in the first 161
steps. The certificate checks every column including the last.
-/
namespace LangtonsAnt.Loom

def ink : List Point :=
  [(-1,-5),(-1,-1),(-1,0),(-1,2),(-1,4),
    (0,-4),(0,-3),(0,-1),(0,0),(0,1),(0,2),(0,3),(0,4),
    (1,-5),(1,-4),(1,-3),(1,-2),(1,3),
    (2,-5),(2,-1),(2,4)]

def seed : State := ⟨fun p => decide (p ∈ ink), (0,-1), .east⟩

theorem seed_finite : FiniteSupport seed.board := by
  exact ⟨ink,fun _ h => of_decide_eq_true h⟩

def safe (L : Int) (s : State) :=
  decide (L ≤ s.pos.1 ∧ s.pos.1 ≤ L+3)

def cutHit (Z : Int) (s : State) :=
  decide ((s.pos.2 < Z ∧ Z ≤ (step s).pos.2) ∨ ((step s).pos.2 < Z ∧ Z ≤ s.pos.2))

def score (L Z : Int) (s : State) : Nat → Bool × Nat
  | 0 => (safe L s,0)
  | n+1 =>
    let q := score L Z (step s) n
    (safe L s && q.1,(if cutHit Z s then 1 else 0) + q.2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem seed_checked : score (-1) 0 seed 161 = (true,21) := by decide +kernel

end LangtonsAnt.Loom

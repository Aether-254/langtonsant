import FiniteAnt

/-!
# A finite blank prefix tests an active-spacing threshold

The semantics below use one finite blank trace. Position coverage
uses indices [0,T), and marker comparisons use d+j≤T+(T−1)
for d=1,...,T and 0≤j<T. Nothing relies on blank reads ≥2T.
-/
namespace LangtonsAnt.Bilateral.Active.Short

abbrev Row := Point × Bool

def table (r : FiniteState) : Nat → List Row
  | 0 => []
  | n+1 => (r.pos,r.toState.board r.pos)::table r.step n

def row (xs : List Row) (i : Nat) : Row := xs.getD i ((0,0),false)

def trace (T : Nat) := table finiteBlank (2*T)

def mark (xs : List Row) (d j : Nat) : Bool :=
  decide ((row xs j).2≠(row xs (d+j)).2)

def test (cells : List Point) (T : Nat) : Bool :=
  let xs := trace T
  (List.range T).all (fun i => decide ((row xs i).1 ∈ (0,0)::cells)) &&
    (List.range T).all (fun d => (List.range T).any (mark xs (d+1)))

def cells : List Point :=
  [(1, 0),(1, -1),(0, -1),(-1, 0),(-1, 1),(0, 1),(-1, -1),(-2, -1),(-2, 0),(-2, -2),(-3, -2),(-3, -1),(-1, -2),(-1, -3),(-2, -3),(0, -3),(0, -4),(-1, -4),(0, -2),(1, -2),(1, -3),(1, 1),(2, 1),(2, 0),(2, 2),(3, 2),(3, 1),(1, 2),(1, 3),(2, 3),(0, 3),(0, 4),(1, 4),(0, 2)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem checked : test cells 85=true := by
  decide +kernel

end LangtonsAnt.Bilateral.Active.Short

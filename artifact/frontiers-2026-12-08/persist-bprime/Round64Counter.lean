import Lean.Elab.Tactic.Omega

namespace Round64Counter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def words : List (List Nat) := [[0],[0,0,1,0],[1,1,1,0,0],[0,1,1],[0,0,0,1],[1,1,0,1],[1]]
-- (depth, rank, horizontal lift), one complete successor cycle.
def trace : List (Nat × Nat × Int) :=
  [(0,0,0),(1,2,0),(2,1,-1),(3,1,-1),(2,4,0),(3,2,0),
   (4,3,-1),(5,3,-1),(4,2,0),(5,1,0),(4,0,1),(5,0,1),
   (6,0,0),(5,2,0),(4,1,1),(3,0,1),(2,3,2),(1,3,2),
   (2,2,1),(1,1,1),(2,0,0),(1,0,0)]
def dep (t : Nat) : Nat := (trace)[t%22]!.1
def rank (t : Nat) : Nat := (trace)[t%22]!.2.1
def xpos (t : Nat) : Int := (trace)[t%22]!.2.2 + (t/22 : Nat)
def inp (d k : Nat) : Nat := 1-d%2+2*words[d]![k]!
def outp (d k : Nat) : Nat := d%2+2*((words[d]![k]!+k+1-d%2)%2)
def ordinal (f : Nat → Nat) (k q : Nat) : Nat :=
  ((List.range k).filter fun j => f j == q).length
def dd : List Int := [-1,-1,1,1]
def dx : List Int := [0,1,0,-1]
def edge (t : Nat) : Bool :=
  let d := dep t; let k := rank t
  let e := dep (t+1); let l := rank (t+1); let q := outp d k
  (d : Int)+dd[q]! == (e : Int) && xpos t+dx[q]! == xpos (t+1) &&
  inp e l == q && ordinal (outp d) k q == ordinal (inp e) l q &&
  ordinal (outp d) words[d]!.length q == ordinal (inp e) words[e]!.length q
def events : List (Nat × Nat) :=
  (List.range words.length).flatMap fun d => (List.range words[d]!.length).map (d, ·)
theorem cycle_certificate :
    trace.length = 22 ∧
    events.length = 22 ∧
    events.all (fun u => trace.any (fun z => z.1 == u.1 && z.2.1 == u.2)) = true ∧
    (trace.map fun z => (z.1,z.2.1)).Nodup ∧
    (List.range 22).all edge = true ∧ xpos 22-xpos 0 = 1 := by decide +kernel

def strict (t len : Nat) : Bool :=
  let inner := (List.range len).drop 1
  inner.all (fun k => dep (t+k) < dep t) || inner.all (fun k => dep t < dep (t+k))
def checkReturn (t len : Nat) : Bool :=
  !(dep (t+len) == dep t && xpos (t+len) == xpos t && strict t len) ||
    rank (t+len) == rank t+1
theorem bilateral_certificate :
    (List.range 22).all (fun t => (List.range 22).all (fun k => checkReturn t (k+1))) = true := by
  decide +kernel
theorem depth_periodic (t : Nat) : dep (t+22) = dep t := by
  simp [dep]
-- Beyond a period, the internal visit at offset 22 excludes either strict side.
theorem long_return_not_strict (t len : Nat) (hlen : 22 < len) :
    ¬ ((∀ k, 0 < k → k < len → dep (t+k) < dep t) ∨
       (∀ k, 0 < k → k < len → dep t < dep (t+k))) := by
  intro h
  rcases h with h | h
  · have hh := h 22 (by omega) hlen
    rw [depth_periodic] at hh
    omega
  · have hh := h 22 (by omega) hlen
    rw [depth_periodic] at hh
    omega
def tau (t : Nat) : Int := (t : Int)-22*xpos t
theorem inversion_certificate : dep 21 = 1 ∧ rank 21 = 0 ∧ tau 21 = 21 ∧
    dep 19 = 1 ∧ rank 19 = 1 ∧ tau 19 = -3 := by decide +kernel
end Round64Counter
#print axioms Round64Counter.cycle_certificate
#print axioms Round64Counter.bilateral_certificate
#print axioms Round64Counter.long_return_not_strict
#print axioms Round64Counter.inversion_certificate

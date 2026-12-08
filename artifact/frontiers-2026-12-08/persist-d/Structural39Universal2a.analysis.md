# Structural39: universal fallback and certified obstruction

Implemented in `Structural39Universal2a.lean`, namespace
`LangtonsAnt.Structural39Universal2a`.

## Proved

- `depth_bound`: under the original ConsistentWord, drift `(b,-a)`, maximum,
  and depth hypotheses, `0 < b` and `2*b < a` imply `2*a-b <= H`.
- `combined_depth_bound`: the same hypotheses imply
  `max (a+2*b) (2*a-b) <= H`.
- `no_drift_of_depth`: a periodic trace with drift `(b,-a)`, starting east at
  its maximum, cannot stay within depth `2*a-b-1`.
- `scaled_boundary_no_potential`: for every positive `b` and `H >= 5*b`,
  no point potential satisfies the edge recurrence on any successor-closed
  state predicate containing `(H,east)` for weights `(3*b,b)`.

The new bound strictly exceeds `a+2*b` when `a>3*b`. It equals that bound
at `a=3*b`, where it is sharp for the abstract graph. This does not claim
sharpness for actual consistent ant words, or the strongest bound at every
parameter pair.

## Uniform scalar potential

At H0 = 2*a-b-1, use X(E)=0, X(W)=-1,
X(N)=0 if L>=a else -1, and X(S)=0 if L>=a-b else -1.
The reachable predicate records the last horizontal direction using level
inequalities. Closure and the scalar displacement recurrence are proved by
direction/color cases and integer arithmetic. Telescoping gives zero
horizontal displacement over a heading period, contradicting b>0.
No division, coprimality, finite table, or runtime evaluation is needed.

## Obstruction to the requested all-parameter graph potential

For weights (3*b,b), the legal six-step cycle at depth H>=5*b is

    (H,E) -> (H-b,S) -> (H-4*b,W) -> (H-5*b,S)
          -> (H-2*b,E) -> (H-3*b,S) -> (H,E).

Its displacement is (1,-3). For b>=2 it fits both proposed windows
H=6*b-2 and H=6*b-1. At (a,b)=(6,2), H=10 already suffices.
The Lean obstruction allows an arbitrary reachable predicate and arbitrary
direction-dependent point potential, not merely a level-only potential.

This is NOT a ConsistentWord counterexample. The proposed stronger theorem
for consistent words remains undecided by this work. The coprime bounds
2*a-1 and (when b>=2) 2*a also remain unproved here.

## Exhaustive exploratory check

`python structural39_probe.py`, exit 0:

    Explicit scalar potential: all 870 pairs passed
    2a-1: 870 pairs, 61 potential failures, 0 coprime failures
    2a (b>=2): 812 pairs, 61 potential failures, 0 coprime failures
    2a-b: 870 pairs, 0 potential failures

Domain: every integer 3<=a<=60 and 1<=b<a/2, including non-coprime pairs.
The script checks the explicit scalar recurrence on all reachable edges,
and separately constructs/checks point potentials by breadth-first search.
The script is exploratory evidence only; no Python result enters Lean.

## Compilation

The requested LEAN_PATH alone failed with unknown module prefix
Structural35A3B. Existing dependency outputs are in additional directories
olean33, olean34, and olean35a3b. Appending those directories yielded exit 0:

    lean.exe -M1536 -DwarningAsError=true -o Structural39Universal2a.olean Structural39Universal2a.lean

All four main `#print axioms` results contain exactly:

    [propext, Classical.choice, Quot.sound]

No existing Lean source or tracked repository file was edited.

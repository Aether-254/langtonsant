# R40: universal coprime 2a-1 bound proved

## Kernel result

`Structural40Coprime2a.lean`, namespace
`LangtonsAnt.Structural40Coprime2a`, proves `coprime_depth_bound`:

```lean
theorem coprime_depth_bound {a b : Int} {P : Nat} {w : Nat -> Bool}
    (hb : 0 < b) (h2 : 2*b < a) (hg : Int.gcd a b = 1)
    (h : ConsistentWord P w) (hdrift : wordDrift P w = (b,-a))
    {M : Int} (hMex : exists i, i < P /\ lvl a b (wordPos w i) = M)
    (hmaxP : forall j, j < P -> lvl a b (wordPos w j) <= M)
    {H : Int} (hH : forall m, M-H <= lvl a b (wordPos (repeatWord P w) m)) :
    2*a-1 <= H
```

The displayed ASCII signature is a transcription; the source contains the
exact checked Unicode Lean signature. There are no additional hypotheses.
`no_drift_of_depth` proves the corresponding abstract periodic-trace
contradiction at depth `2*a-2` without assuming word consistency.

## Construction

At a horizontal state define `t=L-a` for east and `t=L` for west.
Both lie in `[0,a-2]`. Two moves change `t` by `+/-b`, switching
horizontal heading, or by `+(a-b)` with east retained, or `-(a-b)`
with west retained. The other same-heading increments `+/-(a+b)`
cannot fit in this window.

Contracting the short `+/-b` edges identifies each residue class modulo b.
Every class has representatives because a>2b. The remaining directed long
edges are `r -> (r+a) mod b` for r=0,...,b-2. Coprimality makes the full
rotation a single cycle; deleting its edge out of b-1 leaves a path.
The original reachable state graph itself is NOT asserted to be a tree.

The formal proof avoids a graph-library spanning-tree argument. A kernel
Euclidean induction proves Bezout and supplies k,j with a*k+b*j=1. Set

    rank(t) = (-k*(t+1)) mod b
    f(t) = -rank(t)

Then f(t+b)=f(t). For 0<=t<=b-2, rank(t)>0, and
rank(t+a-b)=(rank(t)-1) mod b=rank(t)-1. Thus
f(t+a-b)=f(t)+1. The checked universal existence interface is:

    coprime_potential_exists:
      0<=a -> 0<b -> Int.gcd a b=1 ->
      exists f : Int -> Int,
        (forall t, f(t+b)=f(t)) /\
        (forall t, 0<=t -> t<=b-2 -> f(t+a-b)=f(t)+1)

Extend to all four headings:

    X(L,E) = f(L-a)
    X(L,W) = f(L)-1
    X(L,N) = if a+b<=L then f(L-b-a) else f(L-b)-1
    X(L,S) = if a-b<=L then f(L+b-a) else f(L+b)-1

The successor-closed predicate S records valid predecessor horizontal
levels. `closure` and `recurrence` prove every legal edge advances X by
its horizontal displacement. Induction telescopes this recurrence over
the actual trace. Equal endpoint level and heading force zero horizontal
drift, contradicting b>0. `coprime_depth_bound` then invokes the existing
top-east phase extraction, exactly as in R39.

Separately, `drift_divisibility` proves b|x and a|y from gcd(a,b)=1 and
a*x+b*y=0. `zero_drift_of_small_horizontal` proves that additionally
-b<x<b forces (x,y)=(0,0). The main proof uses the stronger exact
potential recurrence and does not need to bound displacement of a walk.

## Stronger 2a bound: NOT proved

The b>=2 bound remains supported by exhaustive checking only. At H=2a-1,
t may equal a-1 and the exceptional long edge starts at t=b-1. The
explicit f then changes by 1-b instead of +1. In full states this edge is

    (a+b-1,E) -> (a-1,S) -> (2a-1,E).

It is legal for all 0<b<a. Its existence does not prove that a nonzero
drift cycle is reachable. A further heading/reachability argument is
needed; this is an obstruction to the present potential, NOT a
counterexample to the stronger theorem. No stronger theorem is claimed.

## Reproducible experiment

Run `python structural40_probe.py` from persist-d. Exit code 0.
For every coprime pair 3<=a<=150 and 0<b<a/2:

    2a-1: 3428 pairs, zero failures
    2a, b>=2: 3280 pairs, zero failures
    explicit reduced potential: 673018 legal edges, zero failures

The BFS assigns point potentials from (H,E) and checks every legal
reachable directed edge for consistency. This verifies graph lower bounds
at the two stated windows, not exact minimal H_graph values. Samples
(a,b)=(7,2),(11,3),(13,5),(149,73) have respectively (V,E)=(8,9),
(10,12),(12,14),(12,14) at H=2a-2. The Python results are exploratory
and do not enter any Lean proof.

## Validation

The requested LEAN_PATH including olean29 through olean34 and olean35a3b
was used with:

    lean.exe -M1536 -DwarningAsError=true -o Structural40Coprime2a.olean Structural40Coprime2a.lean

Exit code: 0. Every theorem has a `#print axioms` command in the source.
Exact dependency lists, grouped only for compactness:

    [propext, Quot.sound]:
      drift_divisibility, bezout_nat, bezout_positive, rank_short,
      rank_long, rank_positive, explicit_potential, coprime_potential_exists,
      zero_drift_of_small_horizontal, reduced_two_step,
      reduced_potential_step, closure, recurrence

    [propext, Classical.choice, Quot.sound]:
      reduced_bounds, exceptional_band, depth_bound_b_one,
      no_drift_of_depth, coprime_depth_bound

No sorry, introduced axioms, native_decide, compiler evaluation leaves,
Mathlib, tracked-file edits, or modifications to existing Lean files.

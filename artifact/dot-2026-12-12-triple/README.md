# A 26-level lower bound in the three-to-one orientations

For positive a,b with a = 3b or b = 3a, a finite-support Langton orbit
eventually staying inside B ≤ ax + by ≤ B + W requires W ≥ 26 min(a,b).
This applies to every consistent periodic trace in a supplied orientation,
without requiring the drift to be primitive. It does not prove that any
such trace exists.

## Method

Rotate a translated tail to face east or south. The corresponding rank
is x+3y or −3x−y. A vertical first arrival at a fresh site forces the
next move to have the same sign of rank increment, so a site of that
parity cannot lie on an outermost level. For W ≤ 25, the sufficiently
fresh part of the band then lies in 25 consecutive rank levels of
specified endpoint parity. The placement calculation in `TripleWidth`
selects an aligned cut. Its only possible east launches in the local
view have relative levels 2, 4, 6, 8. In that view the reflected board
has the colours complemented.

`TripleMachine` gives the excursion checker. The generator explores
white and reflected phase returns; it writes membership trees of 6,012
and 4,425 masks respectively. Kernel checks prove closure, including the
empty initial board in each convention. Every checked excursion returns
or leaves the allowed rank range before reaching the ninth column.
`TripleReplay` lifts that calculation back to the infinite board,
contradicting unbounded advance. No cap on period, crossing count,
cumulative time or coefficient size is part of the theorem.

## Reproduction

Use Lean 4.36.0 and Python 3.10+. Pass an absolute colon-separated
dependency LEAN_PATH containing `WingGeometry`, `TiltView`,
`BarrierTree` and their transitive dependencies. No reflected-dictionary
or wall-endpoint package is needed. The build directory must be empty.

```sh
bash check.sh "$prior" /absolute/path/to/new-triple-build
```

Generated Lean source is compiled serially with `decide +kernel`.
The Python search provides witnesses only; changing its search order
or missing a reachable state cannot validate a false certificate.

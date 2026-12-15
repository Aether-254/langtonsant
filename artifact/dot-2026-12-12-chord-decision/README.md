# Exact fixed-start strip decision from three observations

For an ant started on any finite list of black cells, fix the starting
time T and a normalized width threshold α/β, where α and β are natural
numbers and β > 0. The question is whether **all positions from T on**
lie in a strip with both coefficients nonzero. With positive
coefficients a,b, a strip means

    B ≤ a x + b y ≤ B+W,       β W ≤ α min(a,b).

We allow the other sign as well: rotate the lattice a quarter-turn
before applying this definition. Negating a normal gives the same
family, so these are all non-axial cases. Width is the difference
of the two levels, not the number of integer levels. Multiples of
a primitive normal are allowed.

## Result

`import ChordReady`. The namespace is `LangtonsAnt.Oblique.Chord`.

* `solve f T α β hβ` is a terminating Lean function returning an
  `Answer` for any `FiniteState`. The positive case is
  `.accepts t P`: a genuine translating block from time t plus
  a width check on the specified tail, including any preperiod.
  The negative case is `.rejects i j k`: three observed positions
  at times ≥ T do not fit **any** permitted strip. Repeated sample
  times are allowed. `verified` proves the returned witness passes
  the independent finite checker `verify`; `solve_iff` proves
  its Boolean verdict equals the original existence question
  `Strip`. For example:

      open LangtonsAnt LangtonsAnt.Oblique.Chord
      #eval solve finiteBlank 0 0 1 (by decide)
      #eval verify highwaySeed 0 10 1 (.accepts 0 104)

* `free_iff` is the three-point theorem. The normal, orientation,
  intercept and scale may all vary **independently by triple**.
  If every triple fits, one fixed strip fits the entire tail at
  exactly the requested threshold. `any_iff` and `any_obstruction`
  expose the coordinate-only finite test. `samples_iff` and
  `test_iff` keep just the positive-normal orientation.
* `moving_iff` allows a different normal and sign on every finite
  prefix. `Prefix.angle` gives the quantitative bound: on a prefix
  containing k complete translating blocks of drift (m,n), where
  m and n have opposite signs,

      β k abs(a abs(m) − b abs(n)) ≤ α min(a,b).

  Thus, in the selected orientation, all feasible prefix normals
  converge projectively to the **same rational ray**, with an
  explicit 1/k estimate. `Exact.locks` also excludes the opposite
  orientation beyond a common horizon. `moving_locks` allows
  either sign initially. No assumption of convergence is used.
* Separately, `LangtonsAnt.Oblique.Footprint.check_any` proves
  `Footprint.check f t P v = true ↔ HighwayFrom f.toState t P v`.
  This works for arbitrary shifts, including axial or zero drift,
  and even P = 0 (where just zero drift works). The strip solver
  itself uses only strictly positive periods and non-axial drifts.
  `zero_impossible` handles the threshold α = 0.

## Why it works

1. Repeating one of the three sample times bounds every vertical
   and horizontal chord of the path. The earlier oblique
   orientation and pumping results give a genuine non-axial
   translation on finite support. No bound on its onset is needed.
2. Keep any two positions and choose the third far along a single
   arithmetic progression of translated phases. Its displacement
   forces the sign. If the rational normal perpendicular to this
   translation failed on the first pair, integrality would put
   every fitted normal a definite distance away from that ray.
   The third point forces strictly smaller distance. The explicit
   `reach` estimate avoids a real-valued compactness principle.
3. Testing three points requires two six-row linear-inequality
   passes per sign, one per coefficient order. A violated row
   can only improve by moving the coefficient ratio to its endpoint.
   A final check validates the resulting candidate. No bound or
   enumeration over coefficient sizes is used.
4. A proposed translation is exact precisely when poses match and
   the translated initial board agrees with the post-block board
   on the forward rays through the first block. Only support
   mismatches matter, and each point-to-ray membership uses integer
   division followed by exact reconstruction.
5. The solver dovetails finite positive blocks and finite negative
   triples. Classical choice appears only in erased proof terms
   for termination, not in data used by the search. It comes with
   no practical runtime bound. The examples include interpreter
   smoke checks; correctness comes from the kernel proofs, not
   those evaluations.

## Reproduction and scope

Run `bash check.sh` under Lean 4.36.0. Only previously published
strip, effective and oblique dependencies are required in addition
to the repository's core modules. `axioms.txt` is the list of
printed theorem dependencies and `runtime.txt` records the smoke
checks. No untrusted numerical kernel, extra axiom, or Mathlib is
used.

This decides a strip **at a specified starting time and width**.
It does not decide whether some unknown future suffix enters some
unknown strip. It does not prove eventual translation for arbitrary
finite-support initial boards or classify all translating words.


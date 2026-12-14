# Four ticks per transverse gap, at arbitrary diagonal winding

Import `WallPrice`; namespace `LangtonsAnt.OddTransit.Wall`.
This packet strengthens the pure checkerboard estimate in `OddLedger`
by four ticks, without any numerical enumeration or period cap.

* `period_width h hz` gives **P ≥ 4W + 2(k mod 2)** for every
  consistent word of zero layer drift. Here W = max(x+y) − min(x+y)
  and k is the absolute value of either drift component.
* `physical_width hf h hx he` gives the same estimate on the *exact*
  width of any finite-support diagonal translating tail from its stated
  start, in any initial heading and either diagonal orientation.
  This does not assert attainment or universal capture.
* `six` gives a local estimate for either wall at W ≥ 4:
  the two rows at depths 0 and 2 together receive at least six visits.
  `bridge` interpolates between known odd-row counts deeper inside.

## The extra visit

A wall phase is a white right turn, incoming east and outgoing south
in an oriented frame. For the lower wall rotate this frame by 180°.
Unit winding is already excluded by the analytic unit-diagonal proof.
If the wall has two or more phases, they and the four interior odd-row
visits pay the estimate immediately.

For a singleton wall, call the phases immediately before and after
it A and B. They lie in different translation classes because k ≥ 2.
Every white visit one row in must either precede or follow a wall
phase, so the exit B has stable rank zero. Move two steps back from
the wall to the launch L. If it arrived from the west-heading side,
a four-step return would end at B, contradicting rank zero. Thus L is
black, and the square through A, the wall and B returns to L on white.
Another four-step return then forces the next arrival one row in to
turn back into a *different* class of the second row.

The launch, its white predecessor in stable rank, and its white return
are three distinct visits in one class. The opposite through transit
supplies a fourth. If that transit is in the launch class, the side
visit supplies a fifth; otherwise its own white predecessor does.
These arguments use the full quotient, including returns that cross
the period seam.

At W ≥ 6 the two bonuses are disjoint. At W = 4 a shared middle row
receives six distinct visits if both walls are singletons: either the
two launch triples are disjoint or their side visits have opposite
headings. At W = 2 neither wall can be a singleton, as a black launch
would be on the other wall. Finally the checkerboard period congruence
gives the extra two ticks at odd winding.

## Verification

Run `bash path/to/check.sh .` at the repository root, or pass
`--direct` when the external modules are already available to Lean.
The script checks source hashes, rebuilds all three modules with strict
warnings, and audits the axioms of each public theorem.


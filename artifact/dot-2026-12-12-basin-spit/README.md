# True singleton peaks and the 5:2 contact bound

Entry: `import BasinSpitReport`. Direct external dependency:
`BasinShoalReport`. Namespace `LangtonsAnt.Basin.Spit`.
Purely symbolic, with no new computational tables.

## Scope and exact phase convention

Take a finite-support `HighwayFrom s T P v` with P>0, v.1=k>0.
Use signed rank x+y for v.2=−k or x−y for v.2=k. Assume bounds
L,H through the P phases of the tail beginning at T, excluding
T+P. These need not be the extremal ranks. `physical` gives
separate `Scored` results at each wall. It does not add the two
counts or assume the neighborhoods are disjoint.

At a wall r, let A count the phases of rank r and l list their
x residues modulo k. The list is complete and duplicate-free by
Estuary. Let R count its cyclic starts, J its isolated residues
(both cyclic neighbors absent), and D the sum of Shoal's rounding
bonuses. Z counts only actual phases satisfying both tests:

* **Lower L**: rank L+2 and (x−1) mod k selected on L.
* **Upper H**: rank H−2 and (x+1) mod k selected on H.

These are phase counts, not counts of distinct peak sites.

## What improves

A one-column interval in an arbitrary selected sublist can omit
both neighbors even if the orbit visits them. Here instead each
missing residue is missing on the **entire recentered translating
tail**, including every later copy. `represented` and `absent`
derive this from the full P-phase list. A sufficiently eastern
lift of an isolated column thus satisfies both physical absences
of Buoy.Line. Its three peak query times inject into phases by
Strand. The upper-wall proof transports both missing residues and
the bill under the same quarter turn.

* `Bounds.exact`: **Z ≥ Shoal.price(k,l)+J**. Singleton runs pay
  three rather than two. `Bounds.corrected` and `Bounds.isolated`
  give **11A+D+3J ≤ 3Z+7R**, hence **11A+5J ≤ 3Z+7R**.
* `Bounds.spread`: **2Z ≥ 5A + Σ[(2−m)₊+2(m−2)₊]**, summing over
  maximal run lengths m. In particular **5A≤2Z**, independently
  of R. Full occupancy is treated separately: there are no starts
  or isolated columns and 11k≤3Z makes the 5:2 inequality strict.
* `Scored.equality`: if 2Z=5A, the circle is not full, A=2R,
  every maximal run has exactly two columns, and its own
  matching peak bill contains exactly five phases. This is a
  necessary condition, not a realization claim. If the wall is
  empty then A=Z=0 and the run condition holds vacuously, as
  recorded by `Scored.empty`. For k=1, an occupied wall is full,
  not an isolated column.

## Replay

Use Lean 4.36.0 and `bash check.sh` with the published prerequisites,
or `bash check.sh --direct` with checked prerequisites on LEAN_PATH.
The six modules are rebuilt in order and the public declarations
receive a standard-axiom audit.

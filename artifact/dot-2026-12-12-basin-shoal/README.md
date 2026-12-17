# Sum of the exact cyclic run tariffs

Entry: `import BasinShoalReport`. Direct external dependency:
`BasinStrandReport`. Namespace `LangtonsAnt.Basin.Shoal`.
No new numerical tables. The tariff functions are executable.

## Scope

Use a finite-support `HighwayFrom s T P v`, P>0, v.1=k>0.
Take rank x+y for v.2=−k and x−y for v.2=k. Let L,H bound
the P ranks starting at T; the terminal phase T+P is excluded.
`physical` gives separate `Quote` estimates at both bounds
without assuming a minimum wall separation or a primitive period.

For one wall r let l be the list of x residues modulo k on r.
Its length A is the number of wall phases; Estuary proves these
residues are distinct. R counts selected residues without a
selected cyclic predecessor. Z counts the actual Lagoon matching
phases: on L+2 with (x−1) mod k in l for the lower wall, or
on H−2 with (x+1) mod k in l for the upper wall. No other peak
phases are included.

## Bounds

* On a proper subset of the circle, `widths k l` gives the exact
  lengths m of the maximal cyclic runs, in the order of their
  starts in l. **Z ≥ Σ floor((11m−5)/3)** over these runs.
  This is a sum of lower bounds, not an assertion that the
  number of visits equals this price.
* On a full circle, including k=1, there are no starts. Instead
  of cutting a run artificially, `price` uses **ceil(11k/3)**.
  The empty circle also has no starts but uses the empty sum.
* For each run, the rounding bonus is 2 if m≡1 mod 3,
  1 if m≡0 mod 3, and 0 if m≡2 mod 3. With D the sum of these
  bonuses, **11A+D ≤ 3Z+7R**. If J counts selected residues
  with both cyclic neighbors absent then D≥2J; in particular
  **11A+2J ≤ 3Z+7R**. An occupied circle of size one is full,
  not isolated.

## Disjointness and completeness

For each start, the first missing forward residue is strictly
less than k positions ahead. A backward search from any selected
residue on a nonfull circle finds its start. If two runs overlap,
unequal offsets would put the predecessor of one start in the
other run. The offsets, hence the starts, must agree. No fixed
integer cut or special ordering of the selected columns is required.

`Quote.cut` gives two actual list permutations: concatenated
residue intervals equal the selected columns, and concatenated
peak windows equal the matching phase list. These make the
accounting exact even when a run wraps through zero. The
per-run lower bound comes from Strand's injective projection.
`Quote.solid` handles full occupancy independently.

## Replay

Run `bash check.sh` with the published prerequisites, or
`bash check.sh --direct` with their verified modules on LEAN_PATH,
using Lean 4.36.0. The six modules are rebuilt in order and the
public declarations receive an axiom audit.

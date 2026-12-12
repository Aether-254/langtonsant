# Exact settled wake of a translating tail

Every positive-period translating ant eventually stops visiting any fixed
cell. Its cellwise settled board is unique, even if the seed has infinite
support. For a finite seed, the settled board repeats by the displacement
vector sufficiently far forward. Forward may be measured in any integer
linear coordinate F for which the displacement v advances by F(v)>0.

More precisely, beyond a threshold, **every** slab
`Y ≤ F(p) < Y + F(v)` contains exactly one period's net black-cell
growth in the settled board. The slab need not begin at a chosen residue.
Stacking k such slabs multiplies the cardinality by k; the standard
104-step highway leaves exactly **12k** black cells in any such slab of
k drift widths beyond that threshold.

The proof transports all forward cells between times n and n+P by
translation, not just the cells read in an individual period. Once
the ant has permanently passed a slab, the part behind it is
unchanged. Splitting the exact finite black counts at its two
boundaries gives the claimed mass.

This is conditional on a translating tail, not a proof that every
finite seed enters one. `history_agrees_in_forward_region` also records
the underlying transport for any background that already agrees at the
two starting times.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `BlackMoment`, `BallisticGeneral`, `RootTail` and their dependencies.

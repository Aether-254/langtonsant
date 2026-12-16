# Two cyclic-root reductions: prescribed mask and returned read panel

Run `bash check.sh PATH` with **ReturnLeast** and its dependencies.
Entry point `import PanelSolve`; namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check`.
This replay proves the algorithms; it runs no concrete mask search.

## One list operation

`rootLen l` finds the first positive cyclic shift preserving all entries
of l. Both sides wrap modulo the **full** list length. On nonempty input
this is the least positive period of the infinite repeating word and
divides the list length (`root_least`, `root_dvd`). This is not merely a
non-wrapping prefix period. `shrink l` takes the initial block of precisely
that length. It leaves an empty input empty.

## Mask compression before solving

For nonempty l, `shrink l` is primitive. The entire infinite bit function
agrees, starting at index zero (`shrink_bits`). For every view and every
fixed departure T, the two ordered masks are equivalent at **that same T**
(`shrink_pattern`). There is no rotation, deletion of initial bits, or
retiming of the observation.

`solve l` calls the direct first-hit solver on m=`shrink l`. Its Boolean
`accepts` still decides the global `Occurs l`, including rejection of empty
and all-zero lists. A returned (r,k) indexes the **compressed** search.
Use its p=half m.length, a=fee m, d=anchor m and P=2pk. The seed is
`seed p a r`; its literal **original** mask starts at P+(2p−d−1) in its
tight enclosure. The displacement has east component ka>0 and transverse
magnitude k(amount m−a). P is now the seed's genuine least physical and
read period; the least late record period is `rootLen l`. `solved` gives
all three divisibility spectra, allowing arbitrarily late starts of
the competing periods. This does not claim minimality among other seeds.

## Read roots after solving

For **any** pair returned by the previous `seek l`, including repeated
input lists, the previously certified P-periodicity from time zero
identifies the infinite read trace with the cyclic extension of the
actual queried colors at departures 0,...,P−1 (`panel_exact`). Thus
Q=`rootLen (panel s P)` is the true least read and physical period.
`returned_root` proves immediate nonzero translation with displacement
`vector s 0 Q`, Q dividing P, P=lcm(2*half l.length,Q), and that all
eventual read and translation periods are exactly the multiples of Q.
No samples at or after P are required for root extraction once the
original return is certified. An arbitrary unverified panel does not
suffice for the physical conclusion.

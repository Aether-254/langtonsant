# A long axial separation on every finite-support tail

Import `BasinGridReport`, namespace `LangtonsAnt.Basin.Grid`.

`after o hf T` gives times **T ≤ i < j** whose head positions have the
same first coordinate and second coordinates at least eight apart,
or the same second coordinate and first coordinates at least eight
apart. Here `hf : FiniteSupport s.board` and **`o : Basin.Oct.Checked`**
is the explicitly required eight-rate table hypothesis. The table
is not in this packet. No translating tail, escape to infinity, or
speed hypothesis is imposed. This is an existence statement, not
a bound on the waiting time.

## Argument

1. Suppose all head positions on each axial line have diameter at
   most seven along it. Rotate to make the east coordinate unbounded.
   Beyond the starting position and the finite initial support,
   `Oct.Checked.local_block` gives k initial columns with ≥8k distinct
   queries, for some 1≤k≤8. Every column has at most eight sites, so
   the *first* already has eight. Starting at each such line in turn,
   `full_list` forces a gapless eight-site interval there: a missing
   height would give nine distinct choices in eight slots, and both
   endpoints then prevent any extra height even in the full orbit.
2. Consecutive columns overlap because the head crossed between
   them. Columns eight apart must be disjoint by the horizontal
   bound. For the lower endpoint b(x), the stride-eight difference
   thus has magnitude ≥8 and cannot change sign: consecutive values
   differ by at most 14. Sign normalization applies only to the
   geometry; a genuine rotation is used for the next dynamical step.
3. On the receding side the same argument makes all sufficiently low
   signed rows gapless length-eight intervals. If the column bottoms
   decrease by more than eight in an eight-step stride, the row at
   b(x)−1 is met in between but is absent at both endpoints. That
   cannot happen for an interval of length eight. Hence eventually
   b(x+8)=b(x)−8. Separation at distance nine gives b(x+1)≤b(x).
   Thus x+b(x) has period eight and rises by at most one; its span
   is at most six (for a gap of seven residues use the one backward
   step and the original overlap). This places the east side in a
   diagonal band of span thirteen.
4. Every recurrent site has a recurrent neighbor in the same or a
   later column at greater signed diagonal level. Otherwise the entry
   axis forces an eventually constant read there, impossible because
   its color flips. Thus no site in the east half-strip can be
   recurrent. Each fixed east cut there has only finitely many
   positions, so the unbounded east motion eventually remains beyond
   it. Mere escape from a finite set would not give this conclusion.
5. The existing checked span-thirteen classification applies. The
   normalized standard poses at offsets 0 and 48 differ by (0,−8),
   contradicting the assumed axial diameters. Restarting at any T
   proves the stated tail version.

## Reproduction

Use Lean 4.36.0. From the repository root run
`bash path/to/check.sh .` or `bash path/to/check.sh --direct` with
`BasinOctReport` and `CertifiedWidthTwelve` and their prerequisites
already in LEAN_PATH. The script checks source hashes, rebuilds all
eight modules, and audits every theorem's axiom list.

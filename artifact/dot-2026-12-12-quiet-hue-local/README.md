# Region-adapted reconstruction of a Hamming bracket

Import `QuietHueLocal`, namespace
`LangtonsAnt.BlackCountBound.Sluice.HueLocal`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"`, supplying absolute compiled paths for
`QuietHuePair` and its prerequisites. The script rebuilds all local
modules in a fresh directory and compares the public axiom audit.
Verify the sources and log with `sha256sum -c SHA256SUMS.txt`.

## Observations

Start with any coloring, including one with infinite black support.
H(i) counts sites where the board differs from its **time-zero**
coloring. Consider n queries [a,a+n) and n+1 snapshots [a,a+n].
Let U be the union of queried sites in that half-open interval.

* m = |U| (`width`), r = Hamming distance **between the two
  endpoint boards**. Equivalently r counts sites in U visited
  an odd number of times; the remaining e=m−r have even positive
  multiplicity. The reduced budget T=r+2e=2m−r (`slots`) lies
  between m and n. Extra visits beyond those slots are not charged.
* For each snapshot let I(i) count time-zero differences on U,
  at relative time i. The set of such differences **off** U
  is the same throughout the closed bracket (`constant`).
  Its size Z (`rebate`) satisfies I(i)+Z=H(a+i) (`partition`).
  No spatial bounding rectangle or no-reentry hypothesis is needed.
* The local endpoint bill F=I(0)+I(n) satisfies **F+2Z=H(a)+H(a+n)**
  (`refund`). Among even sites let c1 and c0 count those marked
  at both endpoints or at neither, respectively. The exact ledger
  is F=r+2c1 and T=F+2c0. Here marks are differences from the
  reference coloring, not black cells.

## One symbol, all answers

The decoder knows n and any stated public caps d≥m, t≥T, k≥F.
These are promises about the bracket, **not** computed from the
scalar endpoint distances. Unneeded caps are filled internally.
Only one auxiliary ordinal is sent for all answers. It indexes
a reflected physical tape and its mask of left marks on U.
`Decodes` recovers from this key alone:

* which pairs of relative query indices denote the same site;
* m, T, every I(i), and hence F;
* for each j<n and i≤n, whether the site queried at a+j differs
  from the reference at a+i.

Adding only the left scalar H(a) recovers Z and every H(a+i).
No right scalar, absolute positions, poses, hue alignment, start
time or reference-board data are required. The code does **not**
return the absolute coordinates of queried sites or their colors.

## Counting and widths

Filter the white-head roster to span≤d, reduced weight≤t and
local endpoint bill≤k. `exact_fit` characterizes admission of
the physical key. If its roster length is S and M=2 for n>0,
M=1 otherwise, then `span_price` and `slot_price` give

    M·S ≤ 2^(2d),       7^t·(M·S)² ≤ 16^t·7^k.

These use the filtered discovery Kraft mass. In particular:

* `distinct`: with **only** n,d public and m≤d, **2d−1 bits**
  suffice; no restriction on endpoint distances.
* `reduced`: with only n,t,k public and 7k+5b≤2t, **t−1−b bits**
  suffice. For k=floor(t/4) this gives t−1−floor(t/20).
* `all_caps`: with all three caps, take min(2d,t−b)−1 bits.
* `rebated`: the old n−1−b price under 7k+5b≤2n now covers
  H(a)+H(a+n)≤k+2Z. The decoder need not know Z to begin with.

At n=0 the roster contains exactly one entry (zero bits suffice),
including d=t=k=0. At positive n each physical bracket has m,T≥1;
d=0 or t=0 then gives an empty roster. `ranges` checks that for
a nonempty physical instance the natural subtractions above do
not truncate. In particular n=d=1 permits the one-bit mask.
These widths are sufficient, not optimality or efficiency claims.

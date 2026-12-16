# Joint endpoint budget for physical Hamming reconstruction

Import `QuietHuePair`, namespace
`LangtonsAnt.BlackCountBound.Sluice.HuePair`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` using absolute compiled paths for
`QuietHueMirror`, `PrismWeights` and their transitive dependencies.
The script rebuilds all local modules in a fresh directory and
compares the public axiom audit. Verify the package with
`sha256sum -c SHA256SUMS.txt`.

The additional import is `PrismWeights.lean` from the
`dot-2026-12-12-prism` artifact, SHA256
`7146eaeff6554742340943b25de85043e0da299f83288e8935bc5ceb36523e29`.
After compiling its dependencies including `ChronicleGate` and
`TilesChoose`, use `PrismTree`, `PrismLaw`, `PrismWeights` in order.
Only their proved results, including `Pigment.Prism.kraft`, are used.

## Inputs and scope

Fix n and k publicly. Start from any board, finite or infinite.
Let H(t) be Hamming distance from the board at **time zero**, not
the current black population. Take n transitions [a,a+n) and n+1
snapshots [a,a+n]. Assume H(a)+H(a+n)≤k. The decoder needs only:

* the left scalar distance H(a);
* one auxiliary ordinal, shared over the whole bracket;
* the requested relative snapshot i in [0,n].

The cap is on the **sum**, not on the smaller endpoint. The decoder
need not be told the right scalar, a, clock, poses or reference
coloring. Given additionally a relative query j<n it can answer
whether the site queried at a+j differs from the reference at a+i.
`shared` and `all_queries` use the same symbol for every such
membership and total-distance question. This is not reconstruction
of site coordinates or colors.

## Why charging both sides helps

Use the representative read word with white first bit from the
reflection result, together with the mask of differences at the
left endpoint in reverse discovery order. Equality of the read
word up to reflection determines all query coincidences. At a site
of **odd visit multiplicity** the two endpoint bits differ. At a
site of **even visit multiplicity** they agree. This parity is the
number of visits in the bracket modulo two, independent of initial
black/white and quite distinct from the color of a turn.

For a representative word w let r and e count its distinct odd-
and even-visit sites. Only sites actually queried are included, so
r+2e≤n (`used`). Across both endpoints, odd sites consume r marks
regardless of their left bits; each marked even site uses two.
Differences outside the queried sites can only lower the available
budget. Thus the roster admits zero masks if r>k, otherwise exactly

    2^r · V(e, floor((k−r)/2)),

where V(m,z)=Σ_{j=0}^z choose(m,j). See `coupled`, `admissible`,
`exact_toll`, `price`. Mask counts and roster lengths refer to this
construction, not to physically realizable pairs or an optimum.

## Counting first, bits second

Write S(n,k) for the roster length and m(n)=2 when n>0, 1 otherwise.
`square_price` applies the integer tilt at 7, balancing two odd
sites with one even site. `local_price` absorbs any unused slots.
The reflection-halved Prism Kraft sum in `kraft` then gives
`two_endpoint`:

    7^n · (m(n) S(n,k))² ≤ 16^n · 7^k.

Using 4^7≤7^5, any b≥0 with 7k+5b≤2n permits **n−1−b bits**
(`allocation`, `bracket`). For n>0 this condition forces b+1≤n,
so no underflow is hidden. At n=0 the empty-word roster has exactly
one entry and takes zero bits (natural subtraction).

* For 7k≤2n take b=floor((2n−7k)/5) in `coupled_bits`.
* For k=floor(n/4), `quarter` allows n−1−floor(n/20) bits.
* When **both** endpoints agree with the time-zero reference,
  `identical` allows n−1−floor(2n/5) bits.

These are sufficient fixed widths, not necessary physical costs or
runtime guarantees.

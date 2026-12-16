# Deleting all masked pairs of forced white reads

Entry point `import BrightOdd`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright`.
Use `bash check.sh PATH` with **BookCausal** and dependencies.
This is a symbolic reduction. No concrete mask search is run.

## Which reads are removed?

Use the literal primitive mask m=shrink l, p=half |m|, L=2p, d=anchor m,
a=fee m, D=gaps p a and M=2(p−a)D. At any record departure t on a
legitimate view the reads at t+1 and t+2 are white, irrespective of
orientation (`record_whites`). The first landing lies on a fresh
boundary; turning on white sends the ant to another site on that line.
This conclusion is independent of the mask solver.

For a normalized launch U=T+d+1+L(p+u) with u≥0, mark j when the cyclic
bit of m at d+j is true. Such a mark occurs at departure U−1+j, so the
local read times j and j+1 from U are white. `after_mark` proves this
alignment for every launch; no extrapolation of a finite prefix is used.

`fixed m` takes the union of these pairs clipped to [0,M), not the sum
of their sizes. `extra m` contains just the positions in this union
which the previous causal decoder still consumed. `fixed_iff` and
`extra_iff` specify both lists; each is duplicate-free. For example,
consecutive marks force three white reads, not four distinct positions
(`consecutive`), before clipping or subtracting existing omissions.

## The codebook and the counts

Let S=saving m be the length of `extra m`. The new exponent e satisfies

    e + 2D + (D−1) + S = M.

`insert` restores false only at these additional visible positions and
passes the resulting code to the previous causal decoder. On every
truthful launch `restore_code` recovers that decoder's exact original
code. This proves the coverage premise of `Bright.book` without treating
every expanded guess as a real rail.

* `factor` proves 2^e · 2^S = Causal.book.card m; `exact_factor` compares
  to the full 2^M search. These concern candidate counts, not runtime.
* `ink` and `scan_ink` bound initial black entries by M−2D−S, including
  all decoded seeds, not just copies of genuine rails. The causal turns
  still need not be white.
* `complete`, `words`, `times` are the occurrence and full ordered-read
  and least-physical-period equivalences from the executable book.
  Use `Bright.book.source` for the true physical onset of each legitimate
  original trajectory with nonempty mask l from T: some i+k≤2^e gives
  U=T+d+1+L(p+i)≤T+L(p+2^e) and least period Lk. Neither this onset nor
  the corresponding representative is asserted first. `never_later`
  compares both deadlines with the causal ones, strictly if S>0 on a
  nonempty m (`earlier`).

## A uniform odd-mask gain

A mark at any relative offset t with 2≤t and t+2<L supplies two
additional disjoint positions inside each of the D−1 complete strides
(`interior_count`). This is a bound for one such t; it is not summed
over possibly adjacent t. For odd |m|≥3, the anchor repeats at offset
p=|m|, giving S≥2(D−1) when m contains a true bit. Both intervals and
the non-collision with all existing omitted positions are checked.

An odd marked m satisfying both price guards has D≥10. Thus S≥18 and
at least 5D−3≥47 bits in all are removed. `odd_price` proves factors at
least 2^18 over the causal count and 2^47 over the uncompressed count.
`odd_ink` bounds surviving initial black lists by M−(4D−2); oddness
here refers to the primitive mask, not an arbitrary repeated spelling.

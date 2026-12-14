# Two-extremity temporal escape

Namespace `LangtonsAnt.RangePower.Root.Peel`. Fix any list X of m
points and let E be the number of query times outside X in an arbitrary
length-n window. This can be measured on any initial board. The list
can have repetitions, and can depend on the window.

* `peel`: for every k there is Y ⊆ X with length max(m−2k,0) such that
  E(Y)+4 ≤ 3^k (E+4). For fixed X,k this **same** Y works on every
  board and every window. The subset statement refers to membership,
  not preservation of the original order.
* If m ≤ 2k, then n+4 ≤ 3^k (E+4). Better rates follow by stopping
  before the list becomes empty:
  * m ≤ 6+2k ⇒ 2 n ≤ 7·3^k (E+4) + 83;
  * m ≤ 7+2k ⇒ n ≤ 6·3^k (E+4) + 87.
* Examples: m ≤ 9 gives n ≤ 18 E + 159, m ≤ 10 gives
  2 n ≤ 63 E + 335, m ≤ 11 gives n ≤ 54 E + 303, and m ≤ 12 gives
  2 n ≤ 189 E + 839. The constants are not asserted optimal.

## Why a pair costs less

Use maximum and minimum x+y list entries. The wrong-color corner
charge bounds each count by twice the number of queries in the
respective strict exterior half-plane through time n, plus 3. The
half-planes are disjoint even in a tie. Together these two counts are
at most 2(E+1)+6, allowing for the terminal pose once. Deleting both
costs E′ ≤ 3 E + 8. In contrast, using the same argument one site at a
time would give E′ ≤ 3 E + 5 per site and 9 E + 20 after two. Apply the
42 V ≤ 5 n + 111 single-site estimate to the smaller list to obtain
`reduced`, then specialize its core size.

For m = 11 the single-site sum alone gives no positive escape rate.
Another comparison is the subexponential PatchCloud estimate applied
with K = max(1,E), an upper bound on visits at each rim site. Its
displayed formula has price(11) = 384^16, so merely summing that bound
would give n ≤ E + 11·384^16·max(1,E). The pair method gives a much
smaller concrete temporal bound here, but it is exponential in m; it
does **not** replace PatchCloud's asymptotic guarantee or its more
local rim hypothesis.

## Replay

Use Lean 4.36.0 and compiled `PhaseEight` and its dependencies.
Run `sha256sum -c SHA256SUMS.txt`, then `bash check.sh "$PREREQUISITE_PATH"`.
Three strict modules rebuild and all 14 public theorem reports must match.

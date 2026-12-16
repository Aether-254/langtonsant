# Five necessary and sufficient tests for an affine discovery price

Import `SnowFiveFaces`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Five`.

Let B count distinct initial marks on a finite board and V the
number of different sites queried at times [0,N). For natural
p,q,a,C suppose

    3q ≤ 5p    and    5·max(q−p,0) ≤ 2a.

Then qV ≤ pN+aB+C is universal **if and only if**:

| Test | Necessary inequality | Witness (B, N, V) |
|---|---|---|
| Train | 6q ≤ 8p+a | (k, 8k, 6k), k=C+1 |
| Blank, four queries | 4q ≤ 4p+C | (0, 4, 4) |
| Blank, eight queries | 7q ≤ 8p+C | (0, 8, 7) |
| One mark | 10q ≤ 11p+a+C | (1, 11, 10) |
| Two marks | 10q ≤ 10p+2a+C | (2, 10, 10) |

These are `price_iff` and `cards_iff`. The train's size depends
on the proposed intercept, but the inequalities themselves need
no trajectory enumeration. Each test is independent in this
domain: `independent` gives five coefficient tuples, each violating
just its corresponding row. All witnesses are established by
previously verified finite constructions.

If the train inequality holds, `optimal` gives the least intercept

    max(0, 4q−4p, 7q−8p, 10q−11p−a, 10q−10p−2a).

This includes q=0 and q≤p. If the train inequality fails, no
intercept works.

## Why the scope is exact

For 11p≤7q, the earlier Glaze criterion suffices. Otherwise let
u=max(q−p,0), R=N−V. For R≥1 the Glaze bound gives

    4V ≤ 7R + 10B + (21 if B=0, else 23).

Since 7u≤4p and 5u≤2a, subtract the price of R−1 repeats and,
when B≥1, B−1 marks. Only the blank eight-query and one-mark
tests remain. For R=0 use 2V≤5B+10 and the stronger blank bound
V≤4. One mark gives V≤7, covered by averaging the four- and
ten-query all-fresh tests.

Conversely, fix 3q≤5p and suppose the train inequality holds.
If 2a<5u, the formula above for the proposed least intercept
passes all five tests but is too small. The extra physical
constraints come from (B,N,V)=(3,16,15) and (4,15,15).
Thus the ink threshold is exact for completeness of these tests
**for every intercept** (`scope`). This does not classify the
real least intercept below that threshold.

Run `bash check.sh` for strict replay and axiom comparison.

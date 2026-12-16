# Rank edges, idle weight and two boundary heights

Import `QuietRankEdge` and open
`LangtonsAnt.BlackCountBound.Sluice.RankEdge`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` on absolute compiled paths for
`QuietRankClip` and its transitive dependencies. The script
builds fresh copies and compares all public theorem axiom reports.
Verify the sources with `sha256sum -c SHA256SUMS.txt`.

Fix any state, snapshot n and m distinct selected sites differing
at n from snapshot zero. The initial board may be infinite.
Write f for the **guaranteed lower profile** of `QuietRankClip`
on those same sites. Its rank intervals are half open. None
of the identities below assert equality with the actual
restricted Hamming distances.

## Which transitions count?

At transition i, a start means an interval begins at snapshot
i+1; an end means its first excluded snapshot is i+1. Both
endpoints force the **actual query hue** at transition i. This
uses the phase formula and a real earlier contact (`assigned`,
`actual`), not a claim that the point then queried is selected.
Within a hue, corresponding edges of ranks j<k are separated by
at least 4(k−j) (`separated`). Thus across all hues:

* `starts`: at most one start at i, none if i≥n.
* `ends`: at most one end at i, none if i<n.
* `combined`: at most one of either type altogether.

`balance`, `rising`, `falling`, `lip`: f is nondecreasing to n,
nonincreasing from n, and changes by at most one per transition.
It vanishes at zero and from Z=2n+3 onward, with f(n)=m and m≤n.
`triangle` gives max(0,m−|i−n|) ≤ f(i) ≤ m for every snapshot.

## Exact idle accounts

Let I(a,z) sum f(i) over **flat profile transitions**
a≤i<z with f(i)=f(i+1). A flat transition contributes its
height, not just one; a zero-height flat contributes nothing.
This is not a count of actual no-flip steps or equality of
consecutive physical boards.

Let P sum f on snapshots [0,n+1), including n, and F on
[n+1,Z), excluding n. Their idle accounts use transitions
[0,n) and [n,Z) respectively. In particular the transition
out of snapshot n is in the second account. The last transition
into zero at Z always contributes zero weight. With cost the
sum of rank heights, `prior`, `later`, `identity` give

    2P = m(m+1) + 2I(0,n),
    2F = m(m−1) + 2I(n,Z),
    4 cost = P+F = m² + I(0,Z).

`decomposition` expresses that same excess in terms of the
four hue sizes m_C and E = Σ m_C²:

    I(0,Z) = Σ_{C<D} (m_C−m_D)² + 4(cost−E),

where the first sum uses each of the six unordered pairs once.
`geometric`, `divisible`: f is the elementary triangle iff all
four sizes agree and each hue is regular in the sense of
`QuietRank` (for every threshold D containing r>0 radii at
least D, D≤2(m_C−r)+1). In particular this requires 4 dividing m.

## Clipping and boundary surcharges

At any snapshot i to the left or right of n let w=f(i) and
d=|i−n|. The corresponding side's idle account is at least

    w max(0,d−(m−w)).

`prior_toll`, `later_toll`, `surcharge` allow both choices
simultaneously; `cut_prior`, `cut_later` give the trapezoid
version restricted to the segment from the cut to the center.

In particular, at the two triangle boundaries let u=f(n−m)
and v=f(n+m). `early_account`, `late_account` give

    u² ≤ I(0,n) ≤ u(n−u),
    v² ≤ I(n,Z) ≤ v(n+3−v).

Thus the corresponding side has zero excess iff its boundary
height is zero. The whole profile is triangular iff both are
zero. `observable` transfers the **lower bounds only** to the
actual restricted areas, and `full` gives at least m²+u²+v²
total Hamming area on [0,Z) when all differences at n are
selected. In these bounds u and v always come from the lower
profile; they are not measured Hamming distances at the cuts.

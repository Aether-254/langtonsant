# Exponential growth from balanced simple read paths

Import `OrchidGrowth`, namespace `LangtonsAnt.Pigment.Orchid`.
Observe n reads at indices 0,…,n−1. The arrival after the last move
is not an additional observation. Let L(n) be the length of `Prism.tree n`,
the set of all compatible read words. Every such word has a finite-board
realization. The theorem `growth` proves, in cleared integer form,

    L(n) ≥ (61/80)·(1501/1000)^n     for every n.

More generally `exponential` works with p/q instead of 1501/1000 for
nonnegative integers with q positive, 47·p²≤106·q² and p≤2q. This counts
a union over boards, not factors of one fixed trajectory.

## Reversible parsing and geometry

Start facing east. Each marker advances one column overall and exits
facing east. In each pair of steps, the first move is vertical. There
are two one-pair markers (continue or switch the selected vertical sign),
and longer markers with horizontal letters WEE, WEWEE, WWEEE. These
last three keep the same vertical sign throughout. The available region
is the east half-plane including the present column, together with one
(shallow) or two (deep) preceding columns strictly beyond the present
height in the selected direction. WWEEE requires the deep state. All
markers except the switch leave a deep state; the switch leaves a
shallow state with reversed sign.

The `Bridge` invariant proves that the next available region is inside
the old one and disjoint from all sites just read. `Tag.decode` proves
that parsing is unique even with arbitrary continuations. Thus each
concatenation is a simple path and distinct parses give distinct words.
`OrchidWalk` realizes such paths as physical reads.

## Exact recurrence and active price

The number of scripts of k pairs is independent of the initial sign.
Write D(k)=`count true k` and S(k)=`count false k` for deep and shallow.
`small`, `size`, `recurrence` give **exact script counts**, not exact L:

    D(k)=S(k)=1,2,4,9,20 at k=0,1,2,3,4 respectively.
    S(k)=D(k−1)+S(k−1)+D(k−3)+D(k−5)   for k≥5,
    D(k)=S(k)+D(k−5)                   for k≥5.

Each script has k ones, no repeated query, and exactly k initially
black queried sites. `accessible` supplies a finite realization with
distinct marks, all read before 2k, and proves the lower bound on
marks in every finite realization. `never_repeated` applies to every
realization, including infinite boards.

* `even_length`, `even_lower`, `priced`: at least D(k) ≥ (61/80)·(106/47)^k
  such words occur at length 2k, hence also in `Gloss.dictionary (2*k) k`.
* `odd_length`, `odd_lower`, `odd_all`: appending either final bit gives
  at least D(k) words of each active price k and k+1 at length 2k+1.

The cap grows with k. This does not contradict polynomial growth at a
fixed mark cap.

## Replay

Lean 4.36.0. Prebuild `LangtonsAnt` and `PrismTree` with dependencies.
All 13 sources are in build order. No width-fourteen table is used.

```bash
set -euo pipefail
sha256sum -c ORCHID.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < ORCHID.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 43
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

Of the 43 reports, `Tag.balanced` uses no axioms; the other 42 use
only subsets of `propext`, `Classical.choice` and `Quot.sound`.

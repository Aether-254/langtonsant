# Exact polynomial degree of read-prefix growth

Import `TilesVerified`, namespace `LangtonsAnt.Pigment.Tiles`.
Let D(n,C) be `(Gloss.dictionary n C).length`: the number of different
color words read at indices 0 through n−1 from finite boards with
**at most C initial black sites**, with no pose or radius restriction.
Gloss proves the same count for **exactly C** distinct black sites at
(0,0), heading north.

## Counting results

* D(n,0)=1 (`zero`). For each **fixed C > 0**, D(n,C)=Θ_C(n^C).
  Explicitly, when n ≥ 2(11953+548C), `polynomial_exact` proves
  **n^C ≤ (208C)^C D(n,C)** and **D(n,C) ≤ (n+1)^C**.
* `spread` gives V(m,C) ≤ D(n,C) for n ≥ 11953+104m+444C, where
  V is the truncated Pascal sum in Gloss. With m=rC this gives
  r^C ≤ D(n,C) (`degree_lower`).
* Uniformly over all finite initial boards, the number of possible
  **full read prefixes** is exponential: already D(n,m) ≥ 2^m
  when n ≥ 11953+548m (`exponential`). This varies the initial board
  with the length; it is not a complexity statement about factors of
  any one orbit, or about expansion-event bits alone.

## Synchronized examples

Under the same bound n ≥ 11953+104m+444C, `synchronized_exact` gives
an explicit duplicate-free subfamily of **binomial(m,C)** words.
Here `choose` is defined by Pascal's recurrence; `occurs` and
`choose_count` identify it with the count of length-m scripts
having exactly C true bits. Even this one subfamily has size at
least r^C for rC ≤ m (`power`). In particular the synchronized
family at parameters 2m,m has at least 2^m members for
n ≥ 11953+652m (`synchronized_exponential`).

Every witness starts at (0,0), north, with exactly C initial marks,
all on the fixed ray x ≤ −66, y=x+26, x even. All these marks have
been queried before n. At the common time T=12392+104m+444C the
witnesses agree with a translated highway seed on its entire
protected half-plane, with identical pose
(-62−2m−6C, -36−2m−6C), north. They have the same standard
104-step continuation from there (`Witness`, `At.always`).
T is a supplied synchronization time, not the earliest possible
onset. Unused regions of the boards need not coincide.

## Mechanism and replay

The packed blank certificate gives 12080 unmodified updates. Three
quiet blocks of 104 steps put every coding marker outside its
initial box. A false bit then consumes 104 updates; a true bit uses
one initially black marker at local (-4,-4), queries it at offset
108, and returns after 548 updates. Later markers cannot interfere.
The last selected marker is queried **at least 440 steps** before
the common time T, hence T−439 samples suffice. The words are
distinguished by forced initial colors on all queried sites, not
by assuming that abstract tile scripts are realizable.

Lean 4.36.0. Prebuild the repository's `MaskedAgreement`,
`SingleFlipReduction`, `BlankHighway` and `Symmetry`, plus
`LedgerBuild` and Gloss through `GlossDictionary`, including
dependencies. `TilesData` rechecks just the two local tile ports
with `decide +kernel`; no external collision table is trusted.
The twelve sources below are in build order.

```bash
set -euo pipefail
sha256sum -c TILES.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M2000 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < TILES.SHA256SUMS
test "$(grep -c 'depends on axioms:' "$out/audit.log")" = 38
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

All 38 reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. No numerical span-fourteen table is used.


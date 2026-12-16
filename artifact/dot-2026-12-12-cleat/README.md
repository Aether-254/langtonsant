# CLEAT: quantitative first-record charges and a conditional rate of 26

Import `CleatVerified`; namespace `LangtonsAnt.Pigment.Cleat`.
Fix a finite f and one quarter-turn chart r, writing L for the
signed coordinate sum. The starting high first east record t
is the first visit to Lₜ, heading east, with Lₜ>2·radius(f)+3
(the initial sup radius includes the head).

## Exact counts on the original trajectory

`Ends f r t k j` means a span from some i≥t to j=i+k. A span
is a high first east record followed by the first east record
two levels higher, in r. `count f r t k e` counts **every** such
endpoint j≤e, including a qualifying terminal gap. It is a
mathematical count defined by summing propositions, not a
runtime recognizer. `separated`, `finished` and `bump` prove no
intervening high first east record, uniqueness of the previous
record, and the precise +1 or +0 increment per span.

Write N₁₀(e), N₁₈(e) for these counts and C(e)=4N₁₀(e)+2N₁₈(e).
After subtracting C, the only possible unmatched terminal
residuals in `price` and `account` are:

    gap         10  18  20  22  24
    residual    12   6   6   4   2

`pair` and `score` do not reuse a gap between pairs. SPAR pays
the 12-unit residual with ≥38; YOKE pays the other residuals
with ≥32. For a train of n level pairs ending at u, `train`
gives 26n≤u−t+C(u)+6, with six extra units permitted only if
the last gap is 10. That occurrence is included in C(u).

## Arbitrary endpoints, rates and receivers

For any v≥t let y=Lᵥ−Lₜ and e=v+((max(y,0)) mod 2).
Let δ=1 if a counted 10-gap ended at j≤e with e<j+6, else 0.
Then `window` proves unconditionally

    13y ≤ v−t + C(e) + 6δ + (6 if y even, −6 if y odd).

The sole extra observation for positive odd y is needed when
the first unaligned visit turns east to the next level.
`padded` absorbs the terminal allowance after six updates.

* `without` drops C and δ when both counts vanish.
* `excess` gives an actual counted endpoint by e if the
  count-free inequality is violated. Every such 10- or 18-gap
  endpoint has SILL vacancy by `Ends.receiver`.
* In particular `install` applies when 13y>v−t+6: for N≤t+8
  and 2R≤Lₜ there is a two-mark SILL edit beyond R preserving
  the first N reads. It is the edited orbit that is certified.
* `conditional` gives the count-free inequality uniformly at
  all sufficiently high first east records in all charts, **if**
  Quay.Direct f 2 fails. No converse or unconditional rate 26
  is asserted by this packet.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `FinReach`, `MastTick`,
`WakeRoster`, `SparPair`, `YokeBound`, `MastWindow`, `FinNorth`
and their transitive imports. Fourteen modules in manifest order;
34 strict reports on ordinary axioms. The final adapter proves
`verified : Covers cost`; no free rate assumption remains.

```bash
set -euo pipefail
sha256sum -c CLEAT.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < CLEAT.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 34
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

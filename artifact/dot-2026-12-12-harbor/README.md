# HARBOR: a second diagonal triple and a finite pivot test

Import `HarborVerified`, namespace `LangtonsAnt.Pigment.Harbor`.

## Standalone path

Start at (0,0), incoming direction east. Initially the black set is
{(0,0),(1,0),(2,4)}. All queries stay in **x+y≥0 through the
initial head**. All three marks are used, first at 0, 3 and 36;
the whole read tape has minimum initial black count 3. It is not
KITE's read tape from phase zero (`differs`, within 37 reads).
No uniqueness or exhaustive classification is asserted.

The only visits to the line x+y=0 are precisely
(0,0) at indices 0 and 100, (1,-1) at 6, (-2,2) at 92.
At 993 the pose is (12,9) north with a certified seal.
Every subsequent query has x+y≥18. The standard anchor at 1095
has drift (2,2), transverse to this line rather than along it.
See `checked.rim`, `checked.touches`, `checked.marks`,
`checked.anchor`, `Latch.shelter`, `protected_run`, and `anchor`.

## Two edits on a high original record

Let the **original finite** orbit have an `Inlet.Record` at t,
point o, in quarter-turn chart r: it reaches height
H = `Bight.level r o` for the first time from the local predecessor
(-1,0). Assume 2·initial sup radius (including head) + 2 < H.

The launch pivot is at T=t−2, local (-1,-1) relative to o.
`Free` requires that neither (0,-2) nor (-3,1), relative to o,
was visited at i+2<t. No condition is imposed on any other point of
this line. `relax` proves that SILL's full vacancy condition suffices:
the infinite additional half-ray test is unnecessary for this new
receiver. This is a different pair of edits and a different tape.

Append the two initial marks at (0,-1) and (1,3) relative to o
(equivalently (1,0),(2,4) relative to the pivot). `exact_record`
says `Free` is **equivalent** to agreement with the specified
receiver on the entire edited trajectory from T in that frame.
`checked.dates` tests arbitrary prefix lengths n: the (0,-2)
condition is required for n>6, and (-3,1) for n>92. Hence 93 reads
suffice. This is not an exhaustive test for eventual standardness.

When it holds, `flight` gives first edit contacts t+1 and t+34.
The first read difference is exactly t+1 (old white, edited black).
The edited trajectory has a diagonal clock of lag 104 from t+991
and standard anchor t+1093. No earliest-onset assertion.
`install` gives a `Dock.Extension` with two new active marks,
preserving N≤t+1 observations and clearing any sup radius R with
2R+2≤H. No cofinal-occurrence assumption is proved by this packet.

## Replay

Lean 4.36.0, no Mathlib. Prebuild `SillPivot` and transitive imports
on `prior_olean_paths`. Build these nine files in manifest order.
`HarborData` checks one candidate, not a search. Each of fourteen
adjacent segments checks all its pre-read guards and equality of the
**complete finite output state** to the next explicit checkpoint;
`Segment.append` composes these into the 993-step statement.
The final latch is checked on the exact last checkpoint. All of
this is ordinary kernel reduction. Of 52 reports three have no
axioms; all others use only subsets of the usual three.

```bash
set -euo pipefail
sha256sum -c HARBOR.SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:${prior_olean_paths:?supply absolute dependency paths}"
while read -r digest src; do
  lean -j1 -M1650 -DwarningAsError=true -o "$out/${src%.lean}.olean" "$src" \
    | tee -a "$out/audit.log"
done < HARBOR.SHA256SUMS
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$out/audit.log")" = 52
if grep 'depends on axioms:' "$out/audit.log" | grep -Ev \
  'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
```

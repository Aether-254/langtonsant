# Oblique widths: Summit, Vent and local crossing codes

The pinned inputs are from 1095ebaff1a5df743930280f94917dd046b7e4a0.
All new sources live in research/; no merge or branch change is required.
Use Lean 4.36.0 with warnings as errors. The widths below are differences
of linear levels (an inclusive integer interval of width W has W+1 levels).

Let s have finite support. The hypothesis Tube s T a b L W means that
all positions from time T onward lie in L <= ax+by <= L+W. Assume a,b
are positive and unequal, put e=min(a,b), c=|a-b| and g=gcd(2e,c).
Neither coprimality nor an eventual period is an input.

## Checked baseline

- SummitCertified: W >= 16e, with the sharper 16e+2c <= W+g on the
  rising side a<b, and 16e+c <= W+g on the falling side b<a. At
  W=16e the latter forces c | 2e and arbitrarily late vertical chords
  of length 16 meeting both boundaries. The chord indices are unordered.
- SummitAudit: 2041 modules, 24 reports including Test.bastion_117
  and no_bastion_tube. The former resolves the precise classifier
  mentioned in upstream BastionCertified.Test.bastion_threshold_iff
  at e756f52, without depending on that newer file or enumerating the
  classifier. The latter rules out every W<128 for (9,8).
## Two-column extension

VentCheck encodes four phases in q%4, with q/4 a latch index. A second
overhanging column can admit a single north contact at height 13.
VentRim proves uniqueness at 14 and sealing after that contact.
VentPassage proves progress and extraction of an embedded standard seed
from a closed table. The ceiling over the first two columns is not free:
VentPrice gives 16b+2 min(b,c) <= W+g on the falling side. Ramp supplies
the missing large-c case. VentBounds combines these with Arc.

2026-12-16: VentAudit passed (4309 modules in the dependency graph,
29 axiom reports; only propext, Classical.choice and Quot.sound).
VentEvidence supplies Vent.Valid. Tube.vent_price proves

    16e + 2c <= W + g,

so Tube.vent_gap gives W >= 16e+c and Tube.vent_strict excludes W=16e.
Equality at 16e+c requires c | 2e. Otherwise 2W >= 32e+3c.
Test.anyUnequal_sixteen and Test.unequalWords_sixteen discharge H <= 16;
consistent_vent_price applies to the first P positions of a ConsistentWord
with tangent displacement, without assuming global periodicity of its input.
The earlier Summit equality conditions are therefore vacuous on real
positive unequal tubes. No assertion of existence is made.

The Vent witness has
342802 rows, 2679 chunks, 128 rows per full chunk, 8 per kernel
reduction. The original 16-row reductions exceeded -M1536 in chunk 212.
The regenerated source-set digest in replay/generated.sha256 is for 8
with noncomputable data definitions; no native decision procedure is used.

## Local crossing code

EdgeFlow counts traversals in either direction, completing the last visit
before charging the two edges toward a wall. EdgeWindow applies this to
an initially white finite window. Both raw endpoints of an axis-aligned
16-span window have zero credit, giving a 14-span window after discarding
one outer column on each side. At an interior cut the seven entrance
heights have separate quotas [3,10,29,88,15,6,1]. EdgeChecked discharges
the depth 2 through 5 budgets by replaying all the local masks (including
512 blocks of 4096 at depth 5). Sill.crossings, in namespace
LangtonsAnt.Oblique.Flow, bounds every prefix by 152 crossings. Only a
finite interval of columns is assumed flat, not the whole orbit.

## A fixed gap above sixteen (2026-12-16)

EdgeCode uses FreshMultiset to pad the seven letters to their exact
capacities. A complete replay cannot be a proper prefix of another on
the same fresh half-plane. A collision of padded lists therefore gives
equal complete replays, and hence a nonzero translation (m,-m). The
oblique tube rules this out by tangency. The list of possible codes has
length

    N = 152! / (3! 10! 29! 88! 15! 6! 1!).

The checker proves 2^264 < N and N+18 < 2^265 by kernel reduction.
No enumeration of the permutations themselves is needed. A flat raw
window of span 16 would give such a collision at length N+16, allowing
for the two trimmed columns and a seven-column margin on either side.
Tube.edge_price gives 18b <= W + (N+16)c + g. Combining this with
Tube.vent_gap gives the unconditional statements

    Tube.vent_uniform : 2e <= (N+18)(W-16e)
    Tube.vent_dyadic  : e < 2^264 (W-16e).

In particular W/e > 16 + 2^(-264), uniformly over the positive unequal
integer normals. This is strictly stronger near the diagonal than a
pointwise W >= 16e+1. Test.classify_uniform applies the first inequality
to the upstream classifier. The same bounds for a tangent ConsistentWord
are in VentUniform.lean. The joint incremental check of VentAudit,
EdgeChecked and EdgeAudit covered 4872 modules and 56 axiom reports
(only propext, Classical.choice and Quot.sound). The vent profile does
not depend on the local triangle certificates; uniform checks both.

## Replay

Run from the repository root, with bwrap, g++, Python 3.11+ and the
Lean 4.36.0 distribution available. The default Lean root is
$HOME/lean-4.36.0-linux; use --lean-root for another location.

```sh
python3 -I research/replay/run.py theory --jobs 1
python3 -I research/replay/run.py summit --jobs 2
python3 -I research/replay/run.py roof --jobs 2
python3 -I research/replay/run.py vent --jobs 2
python3 -I research/replay/run.py uniform --jobs 2
```

Each run takes a new snapshot under .lake. The offline generator and
verifier are isolated; generated .olean files and native programs are not
imported into the verification stage. A generated input hash is a
reproducibility check, not a replacement for the kernel proof. The theory
profile omits the large tables and is not a proof of their closure.
The general finite-support highway conjecture and diagonal span-16
classification remain open here.

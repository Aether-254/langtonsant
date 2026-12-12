# Nine-entry capture at a single fresh cut

Suppose the ant starts west of X and the entire half-plane x ≥ X is
white. By time N the ant has reached x ≥ X+27, with at most nine
eastward entries through X. Then **a canonical standard seed was
already present by N**, in one of two orientations:

* north at a column at least X+11, forcing drift (2,2);
* east at a column at least X+8, forcing drift (2,−2).

No height restriction, periodicity or finite-support assumption enters
this statement. In particular, a nonstandard continuation reaching X+27
requires a tenth eastward entry. This is a sufficient test; sharpness
of the distance 27 is not claimed.

## Reusable cluster proof

The active mask and guard use the 32-column frame from the eight-entry
packet. A launch begins at relative height 16. Passive pieces have a
34-row normalized encoding and may lie at arbitrarily different absolute
heights. A piece merges on first contact and cannot overlap any earlier
read or pre-existing active ink. The 2,241 return cards have costs
one through eight, with counts

    1, 1, 2, 6, 22, 94, 390, 1725.

The first merge reaching active cost five determines a unique residue
among 157. The 79 generated modules cover all residues. The kernel
checks the small contact-row tables, all relevant merge alternatives,
the storage of every return below the full budget and the deterministic
last stretch at full cost.

One can accept a seed before the last merge. From active cost seven on,
at most three entries can remain outside the active mask for any valid
plan here. Their ink is confined to X, X+1 and X+2. The northward
test starts at x ≥ X+11 so its westernmost inspected cell is at
x ≥ X+3; the eastward test stays at x ≥ X+8. The unchecked infinite
end of the target strip is white by the frame invariant. We impose no
guard on trajectories after the instant of capture.

## API and verification

Import `NonetCapture`, namespace `LangtonsAnt.FreshPieces.Nonet`:

* `seed_before` gives the finite observation `Cluster.Arrived`.
* `sparse_cut` and `rotated_sparse_cut` give the two possible drifts.
* `tenth_entry` is the obstruction for nonstandard continuations.

`ClusterMachine` through `ClusterCapture` are parametric in a certified
plan. Only the concrete nine-entry plan is asserted here. The octet
certificate and all width-ten and width-twelve roster computations are
unnecessary. The octet pool is regenerated solely for the frame and
seed modules.

Run `bash check.sh` with Lean 4.36.0 and Python 3 or supply the absolute
path of a prebuilt release Lean library as its argument. All generated
sources are freshly reproduced and checked against SHA-256 digests.
The script uses a single Lean thread and a 2,450 MB limit. The Python
generator proposes data and partitioning, not proof.

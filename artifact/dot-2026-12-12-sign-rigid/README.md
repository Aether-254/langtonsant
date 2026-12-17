# A rolling square clock plus a finite seed marker

Import `SignTraceRigid`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"`, supplying absolute
compiled paths for `SignTraceLimit`, `FreshPhases` and their dependencies.
The script rebuilds the ten local modules in order and checks the axiom
audit. Also verify `sha256sum -c SHA256SUMS.txt`.
Upstream source SHA256:
- FreshPhases.lean: `aa2fc57c6a9a6d8367cd84b17ca5241333cf07a2d00771d9c80f3a3cd832d2bb`
- StandardHighway.lean: `3b754a3627de37863b457f87d36e1e34735bc29f4dff96be4cdc8440042275f4`

## Result on any physical board

`scalar_criterion` characterizes eventual standard entry by the conjunction:

1. For some cutoff T, at **every** i≥T the Hamming distance from the
   board at i to the board five moves later equals the analogous scalar
   starting at i+104.
2. At arbitrarily late starts t the 208 raw reads at offsets 0,…,207
   match two complete seed periods starting at phase zero.

Condition 1 is equivalent to eventual 104-periodicity of the single bit
“is the head back at its start after four moves?” (`fixed_scalar`).
Every shorter reset window up to four moves agrees on all orbits
(`common`). The shift 104 is not assumed minimal for these probes.

Once the cutoff is known, a **single** such marker starting at t≥T suffices
(`at_marker`); a prefix ending before the cutoff is not enough for this
argument. Its phase and handedness are supplied by the raw marker, not
inferred from unoriented coincidences. The pose at t fixes the rotation
of the standard drift (−2,−2); the absolute starting position is free.
No claim of minimal marker length is made. The alternative
`cluster_criterion` uses an actual eventually-standard read limit in
place of the marker. Its start in the limit is used to align the seed
inside arbitrarily late approximations, not presumed to be offset zero.

## Proof

With probe periodicity on both sides, P+3 matching reads initialize all
P four-step coincidences, hence the entire square clock. A first raw
disagreement must be at a first visit within the aligned guide: at every
earlier common query the same site receives the same toggle, and the
matching read history determines all equalities of positions up to the
prospective disagreement regardless of absolute poses.

At a fresh turn t, a four-step loop beginning at t−2 forces the turn
to equal the previous turn. If instead a loop begins at t−1, whether
the loop at t−2 closes decides equality with the previous turn. Two
exceptional phases, 9 and 52, have seven predecessor turns RLRRRRL.
There a left turn closes a loop from t−7 to t+1. The sole possible
interior return is at the midpoint by the mod-four clock, but LRR
forbids it. The consecutive visit reads black and forces a four-step
loop at t−2, whereas a right turn prevents it. Thus no eight-step
observation is needed.

The published seed theorem classifies first visits from time 208 onward.
The only new numerical kernel check evaluates a short Boolean rule
on those 22 phases, using at most four literal word bits per ordinary
phase and seven per highlighted phase, not a simulation or a generated
trace. The symbolic rules then propagate the read word indefinitely.

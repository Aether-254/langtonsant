# A phased standard seed on a paired diagonal tape

Lean 4.36.0, namespace `LangtonsAnt.Fourteen`. The full rectangular
east half-strip is not required for capture. For each relative height
0 through 10, require the standard seed colors only to the east of the
corresponding first column in

    [0, 0, 0, 0, 0, 1, 1, 2, 4, 5, 6].

The heading is east and the starting height in this frame is two.
`seed_standard` proves that an arbitrary infinite board matching this
one-sided footprint follows the standard highway. `seed_stays` bounds
all its queries by the row-dependent footprint; `seed_leftmost`
proves every western threshold is attained within the first 104 steps.
The footprint can include sites that are never read. No assumptions
are made about colors west of these thresholds or outside the strip.

`FourteenVisibleSeed` adds an executable seed test for a packed
lambda-pair tape of span 14. The test checks three local masks and a
bounded white extension in the 11 relevant height slots. It allows the
phase at height 2, 4, or 6. `seed_sound` transfers success to any
physical board represented by `Visible`. Executable shifts and flips
are also proved sound. No theorem here says that a trajectory in a
span-14 strip necessarily reaches this seed.

`FourteenReplay` checks a bounded launch using the exact point, turn,
and bit-flip conventions. With any finite fuel, a non-timeout result
is sound on the infinite physical board. If an orbit stays in the
band until a known visit to the far fence, a successful replay either
certifies a standard seed or an earlier northbound west return.
The west witness includes the packed returned tape and agreement
with the initial board at every point west of the aperture.

Run `bash check.sh "$LEAN_PATH"` using an absolute colon-separated
path to the precompiled width-ten, HighwayEntrance, and SingleFlipReduction dependencies.
The replay compares the ten main axiom reports.

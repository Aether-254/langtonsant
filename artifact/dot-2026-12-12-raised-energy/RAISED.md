# Distance 17 with a one-column roof extension

`LangtonsAnt.Twelve.Energy.Raised.Certified.embedded_before` is a
finite-passage theorem. Suppose an ant starts strictly west of X−4,
the initial half-plane x≥X−4 is white, and (B+1)%2 = axisParity s.
Through a time N at which x≥X+17, impose only the following local bounds:

| observed x coordinate | allowed x+y |
| --- | --- |
| X−5 through X−1 | at least B |
| X | B through B+14 |
| X+1 through X+17 | B through B+13 |

Some actual state by N then satisfies `Subband.Embedded 13 B`.
No claim is made that an arbitrary finite board enters this window or
that a full span-fourteen strip is thereby classified.

## Proof outline

The control table extending the checked energy-17 table has 4,831
additional rows. Only the first 871 allow the higher ceiling on the
current cut. Every transition with zero projection from those rows
retains this privilege; a positive projection moves the cut to the right,
where the ordinary roof suffices.  A fresh first visit strictly to the
right cannot attain the raw odd level B+13: the vertical arrival would
either come from outside or force the next step above the roof.
The lifted ceiling occurs at just one column, so the exceptional
height-14 excursion there can be tracked exactly. The extra `Padded.lock`
test checks the leading-cell toggle when a licensed black east launch
at height 12 feeds the upper western checkpoint.  These flips require
raw leading-column masks rather than the ordinary parity compression.

`TwelveRaisedCheck` verifies the extra inclusions, and
`TwelveRaisedGlue` appends the already proved 43,818 rows with their
targets shifted by exactly the new prefix length. The 48,649-row
combined table therefore reuses the old theorem, not an unverified
oracle or a second copy of the old kernel scan. `TwelveRaisedGate`,
`TwelveRaisedFrame`, `TwelveRaisedPassage`, and `TwelveRaisedWindow`
implement the physical argument. The final instance supplies
`Certified.padded17 : Padded17` and applies `window` without a table
hypothesis. The C++ witness producer and Python source generator are
untrusted; all finite acceptances are checked by Lean kernel reduction.

## Replay

Use Linux x86-64, Lean 4.36.0, Python 3.10 or newer, and g++ with C++20.
First replay `dot-2026-12-12-energy-window/check.sh` into an energy
output directory. Its original absolute dependency search path
(`PRIOR`) must remain available. From this packet run

```sh
bash check.sh "$PRIOR" "$ENERGY_OUTPUT" "$EMPTY_OUTPUT"
```

The script checks hashes, builds the six handwritten prerequisites,
regenerates the binary witness, checks its SHA-256, generates 59 Lean
modules, compares their source hashes against `Generated.sha256`, then
checks 19 packed data modules, the lookup, 38 proof chunks and final
composition in that order. The printed axiom audits for the instance
must contain only standard Lean axioms. No generated sources, binaries
or imported proof objects are needed in the publication.

To resume an interrupted numerical scan without recompiling unchanged
verified chunks, use the absolute paths from the original invocation:

```sh
PACKET=$PWD
export LEAN_NUM_THREADS=1
export LEAN_PATH="$OUT/core:$ENERGY_OUTPUT/generated:$ENERGY_OUTPUT/core:$PRIOR"
cd "$OUT/generated"
sha256sum -c "$PACKET/Generated.sha256"
python3 "$PACKET/build_raised.py" --jobs 1 --memory 1380 --reserve 3100
export LEAN_PATH="$OUT/generated:$LEAN_PATH"
cd "$OUT/core"
lean -j1 -M1500 -DwarningAsError=true -o TwelveRaisedInstance.olean TwelveRaisedInstance.lean
```

The driver hashes the Lean version, transitive non-toolchain imports,
generated lookup/data sources, current source and result. Markers are
for resuming one's own local build; a fresh replay starts in an empty
directory and does not import another person's markers.

# Span twelve at distance 17

The local-energy proof is independent of both cost overlays and the old
113,906-row certificate.  It reuses their **definitions and checked lemmas**
(in particular the paired `replay`, `timed_replay`, western gate ledger,
and the lane dictionary decoder), not the old generated table or result.

## Statement

`LangtonsAnt.Twelve.Energy.Certified.embedded_before` states that if
the start is strictly west of X−4, the initial suffix x≥X−4 is white,
the axis is aligned, and all observations in X−5 ≤ x ≤ X+17 up to a
hit of X+17 are in the diagonal band B ≤ x+y ≤ B+12, then some actual
state by that hit carries `Subband.Embedded 13 B`.  This is a conditional
finite passage theorem. It is not a proof that arbitrary initial states
must eventually enter such a window, nor a claim that 17 is minimal.

## Why projections cannot lose the path

Each row supplies its own positive eastern distance q. A live, nonterminal
pair at relative x≥q is **timeout**, never acceptance. A non-timeout
right replay is proved equal to the original paired replay with
`clearBefore q = true`, so a wall contradicts the actual local band,
a seed gives an actual embedded state, and a west exit gives a real
checkpoint. Each redirected checkpoint must pay for its projection:
q(next)+d ≤ q(current). The proof follows the ant by induction on
remaining time to the first hit. No abstract cycle is assumed impossible
and failure to find a search continuation is never accepted.

Western checkpoints are classified as floor, near, top/exterior, or plain.
The classifier retains a checked episode table through the first three
kinds of checkpoint. Its live-mask invariant survives remote excursions
without assuming a height bound there. The plain case uses the original
unconditional gate. Every associated fast vector is checked against the
scalar relation for all 256 signatures and all 32 low residues.

## Replay

Use Lean 4.36.0, with the ordinary span-twelve modules already compiled and
on LEAN_PATH. The three published visibility-only changes to
`TwelveGateVector`, `TwelveLocalGate`, and `WesternEpisode` must be present.
The handwritten modules build in this order:

```sh
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in TwelveEnergyCheck TwelveEnergyVector TwelveEnergySound \
         TwelveEnergyReplay TwelveEnergyWest TwelveEnergyPassage; do
  lean -j1 -M1380 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
g++ -std=c++17 -O3 make_energy_rows.cpp -o make_energy_rows
(ulimit -s 65536; ./make_energy_rows energy.bin)
python3 make_energy.py energy.bin canonical
(cd canonical && python3 ../build_energy.py --jobs 1 --memory 1380 --reserve 2800)
LEAN_PATH="$PWD/canonical:$LEAN_PATH" lean -j1 -M1380 -DwarningAsError=true \
  -o TwelveEnergyWindow.olean TwelveEnergyWindow.lean
```

The binary and generated files are untrusted witnesses. The expected
binary SHA-256 is
`a4d5aa06869d9712e82ca65f867038535afcbfbce350ba96472e8528b5919ed4`.
Generate into a fresh directory. A completed data tree can be resumed
using only the build script from inside that tree. The default driver
uses one serial kernel process; two workers are supported with enough
memory. No evaluator axiom is accepted.

The release witness has 43,818 charged rows, 22,659 distinct suffixes,
619,934 western masks, 1,371,751 active masks, and 15,348 projected
hints. Its 343 kernel chunks cover all rows. The C++ search is a
witness heuristic; negative heuristic runs are not impossibility proofs.


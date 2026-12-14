# Three-column exposed frontier (aligned diagonal span 14)

Import `TriPhysical`, namespace `LangtonsAnt.ExposedColumn.Trio.Certified`.
For a finite run prefix confined to `B ≤ x+y ≤ B+14` and `x ≤ X`, assume
`(B+1)%2 = axisParity s`, `s.pos.1 < X-12`, and every cell with `x ≥ X-12`
initially white.

* `capacity12`: at most twelve completed returns `X → X-1`, with no
  restriction on the endpoint.
* `endpoint`: if the endpoint is strictly west of X, its exposed mask lies
  in the duplicate-free 152-element `trimmed`. Among such actual endpoints,
  twelve returns are equivalent to code `0x5220` or `0x5fa0`. The entry
  counts at relative heights 0,2,…,14 are bounded by 0,0,1,2,3,4,3,1.
  The 4/6 pair sums to at most two; the 8/10 pair to at most six.
* `record13`: through the first arrival at `X+1`, there are at most
  thirteen entries into X, including the last transfer. Here the strip
  bound is needed only before that first arrival.

This is a necessary local condition, not a proof that a listed mask is
reachable, or a classification of span-14 tails.

## Replay

Use Lean 4.36.0 and Python 3, with the checked Duet packet (including
`DuetSound`, `DuetPhysical` and transitive imports) on `LEAN_PATH`.

```sh
sha256sum -c trio.sha256
python3 -B check_trio.py --out /tmp/trio-replay
```

The target must be new or empty. Add `--generate-only` to compare source
hashes without rerunning the kernel. The 345-source manifest has SHA-256
`f9d0b770ef607e32fd97a3764fee64ef857aecb3c9dada3bb022ee5b3e013da0`.
The driver uses one compiler process at a time, `-j1 -M1260`,
`-DwarningAsError=true`. Increase `--memory` if necessary on other hosts.

The generator is untrusted. A per-row bit vector encodes all first-column
masks at fixed second and third masks. Three exterior lanes retain the
last west-return class. A check at a wider middle-column west departure
may project only if the narrower lane accepts that precise mask and class.
The initial height-six constraint is derived from `LocalFront.first_east_six`
using the unbroken history west of `X-2`; no assumption about later
re-entries is made. Terminal mask statistics and the independent high-ink
exception are linked in Lean to the physical `run`. 301 independent
kernel leaves cover all 3,293 packed rows, then compose as intervals.

### Quarter-turn frames

After the main replay, `bash check_frames.sh "/tmp/trio-replay:$LEAN_PATH"`
checks the orientation adapters. Import `TrioFrame` for
`capacity12_frame`, which states the same cap in any of the four
quarter-turn frames without rotating the board at every time.
`DuetFrame` supplies `frameReturns_eq` and the analogous seventeen-return
bound at the shorter five-column margin.

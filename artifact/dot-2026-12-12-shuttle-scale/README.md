# A sharp four-versus-five threshold for exact launch times

Here a launch (`LangtonsAnt.Shuttle.Scale.Launch`) is the *earliest*
onset of any positive translating-pose law, from a duplicate-free
finite start with an eventually standard future. The initial ink and
the head positions from 0 through the launch time T inclusive lie in
w prescribed consecutive columns. There is no requirement that the
subsequent highway stay in those columns.

For each of the following size measures, there is a **uniform affine
upper bound on T if and only if w ≤ 4**:

* initial black count M (`ink_threshold`);
* an H-row interval enclosing the initial ink, without restricting
  the head to those rows (`initial_height_threshold`);
* an H-row interval also containing the head through T
  (`height_threshold`).

## Explicit bounds

| Input restriction | w ≤ 4 | w ≤ 5 |
| --- | ---: | ---: |
| M black cells | T ≤ 30M+25 | T ≤ 96M²+448M+513 |
| H initial rows | T ≤ 120H+25 | T ≤ 96H²+448H+513 |
| H ≥ 1 rows including the head | T ≤ 42(H−1)+1 | T+3 ≤ 24⌊H²/4⌋+4H |

These upper bounds are specializations of the unrestricted strip
residence theorems in `StripFourInkBound`, `StripFiveInk`,
`StripFiveBound`, and `LoomBand`. They use the T+1 positions, not
T+1 moves. No claim of optimal numerical coefficients for launches is
made.

Conversely, `every_budget` gives a **genuine first launch at any
prescribed N** in five columns, with both

* (H−5)² ≤ 2N+141;
* max(0,2M−29)² ≤ 25(2N+141).

Hence in five columns both minimum initial mass and minimum initial
row budget for a prescribed launch grow on the square-root scale, with
a single construction attaining that order simultaneously. This is not
an upper bound on first launches when the prefix can leave the strip.

## Replay

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with an absolute,
colon-separated path to previously checked `ShuttleFive`,
`StripFiveInk` and `LoomBand` and their transitive imports, including
the release library. Source artifacts: `shuttle-delay`, `strip-five`,
`strip-four-ink`, `loom` and the prerequisites listed by those packets.
The script checks source hashes, recompiles the bridge, and compares
the full theorem audit.

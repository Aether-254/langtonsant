# Every short delay at one exact mass and one exact rectangle

`LangtonsAnt.Shuttle.Pad.all_delays` is an executable family of
finite inputs. Fix any exact black count **M ≥ 44** and write
n = ⌊(M−44)/10⌋. For **every** prescribed delay N with

    0 ≤ N ≤ 8n² + 60n + 41

the start `arrange M N` has a duplicate-free list of exactly M black
cells. The least onset of any positive translating-pose law is N, and
the least onset of the fixed-phase standard highway is N+25.

All of these starts for a fixed M have **exactly the same black bounding
rectangle**, columns 0..4, rows −2n−11..2n+7 (4n+19 rows). Both upper
corners and the bottom point (2,−2n−11) are present. The head stays
inside the rectangle from time zero through N. The head, heading and
interior ink pattern may vary with N, and the future after N is not
confined to the rectangle.

The previous five-column construction supplies a start for the desired
N with 10n+32 through 10n+42 black cells. At least two and at most
21 extra marks are needed to reach M. The `spares` list exhibits
22 distinct available cells, placing the two upper corners first.
None lies on the entire future query set. Consequently the actual
infinite streams of positions, headings and colors are unchanged,
not just a bounded trace or the existence of a highway. The bottom
point is inherited from the untouched plate.

## Replay

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with an absolute path
containing the precompiled sibling `shuttle-delay` entry `ShuttleFive`
and all of its transitive imports, including the release library.

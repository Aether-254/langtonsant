# Escape of the active bitmap, or a translating tail

Work in `LangtonsAnt.Bilateral.Active.Focus`. At a snapshot an active
mark means a currently black site that will be queried at some time
from then on (including time zero). `Moves s` means some positive
period and nonzero displacement give a physical translation on a
whole suffix. There is **no restriction to the standard highway**.

## Two recurrence tests

For fixed nonnegative R and N consider these properties of one
snapshot:

* `Tight s R`: every active mark lies in the closed radius-R square
  about the head, in Chebyshev distance.
* `Soon s N`: every active mark occurs at some query index j < N.

On **any** initial board, `square_hits` and `quick_hits` prove

    cofinally many Tight times  iff  more than 2^((2R+1)^2) such times,
    cofinally many Soon times   iff  more than 2^N such times.

These are distinct times, not necessarily consecutive. The required
radius or deadline is the **same on both sides**. In either case one
can find two hits i<j among any such overfull sample giving a physical
translation from i of lag exactly j−i. No sharpness claim is made for
the sufficient caps.

For a finite starting board, `finite_spatial` and `finite_temporal`
identify `Moves` with **either** recurrence test for **some** fixed
bound. On arbitrary boards `spatial`, `temporal`, and `stable`
identify the corresponding conditions with `Moves` **and** finite
initial active support. By `finite_path` the latter means the whole
forward pose path can be reproduced on a finite board. In particular
`distant` says that without translation, for each R, every sufficiently
late snapshot has some active mark outside that square. The mark can
vary; no divergence in the total number of active marks is asserted.

## Why there is no heading factor

Recenter the head at the origin and rotate its heading to north.
Delete unused marks: the active bitmap fixes the entire future of
this normalized state. Under `Soon`, the first N reads also fix that
bitmap by recovering poses and the color seen at each first visit.
A repeated code therefore yields identical future reads, and
`CanonicalClock` turns this into the physical translation with
exactly the same period. Active marks themselves translate after a
period, so the same recurrence condition propagates at that phase.

The tag lengths are finite. Recognizing that a time qualifies can
require information about the **entire future**. This is not a finite
negative test, nor a claim that the local picture without the
future-activity hypothesis determines a translating suffix.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveLens`, `CanonicalClock` and their dependencies. Both local
modules are rebuilt and all 36 theorem axiom reports compared exactly.

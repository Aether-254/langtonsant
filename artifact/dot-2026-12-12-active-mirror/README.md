# The first old-side interception after a phase-49 flip

Work in `LangtonsAnt.Bilateral.Active.Mirror`. The entry frame is
fixed. Let u agree with the canonical seed below and including the
cut x+y=0, with arbitrary background on the other side. `flip49 u k`
is the state after switching the current cell at time

    phase49Time k = 104·(k+13)+49.

Times on the return leg below are measured **from this flip**.

## What stays fixed

`common`: suppose there are arbitrarily large k for which the
flipped state is not eventually standard. Then there exist fixed
b,t,q,d such that for **every** m ≥ 0, the flip at depth b+m has
its first interception of an old-side black site at time

    t + 104m,

in the same position q and heading d. Here q was black already in
u, q.x+q.y > 0 and 68 ≤ q.x−q.y ≤ 78. This is the first query of q
since the flip. At that pose the actual run reads black but the
archived flipped-seed path reads white; their next headings are
opposite. The actual run follows this reference up to the contact,
including a standard northeast stretch from `trailDelay` = 52,421
up to but not including the contact read (`Arrival.stretch`,
`Arrival.drift`). No behavior **after** interception is prescribed.

## Mechanism

Writing u as a perturbation supported above the cut makes the old
sites a fixed mask even at the time of the flip. If the reference
missed that mask altogether, the archived standard recovery would
apply to the actual orbit. Its returning northeast path translates
by (2,2) each 104 moves. The initial shift of the reference per
unit of depth is (−2,−2), so an added return block cancels it.
After the bounded prefix has moved below the cut, added blocks
before alignment do not hit old sites either. This proves the
claim even for infinite old backgrounds, without a fresh simulation.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveException` and its dependencies. Both local modules are rebuilt
and all 24 theorem axiom reports compared exactly.

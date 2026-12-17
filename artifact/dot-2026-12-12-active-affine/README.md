# The exact affine first-contact law at the southwest barrier

Work in `LangtonsAnt.Bilateral.Active.Affine`, with ActiveBarrier's
definitions. The fixed entrance frame has protected lower side
(x+y≤0) and arbitrary old upper side. Assume the aligned limit
has a standard tail with negative weight drift starting at t;
the canonical position there is X.

## Minimize only over actual archived black marks

A candidate (i,g) consists of one of the 22 archived fresh phases
and a **signed** integer g for which

    q = X + cyclePos(i) − (2g,2g)

is a clean black spur at the end of the archived 52,421-step
transient. These are exactly the black spur sites in the new band,
with each site represented uniquely. In particular

    weight(X)−10 ≤ 4g ≤ weight(X)+150.

Use `winner_iff` to see that a winner exists exactly when this
intersection is nonempty. It uniquely minimizes 104g+i, independent
of the chosen depth. No vacancy, occupancy or realizability of
the band is assumed without a corresponding hypothesis.

## The three clocks

Use every depth b≥26 with 4b≥t+8 and 4b+weight(X)≥11. These
conditions hold at all sufficiently large b, uniformly in the
candidate set (`Barrier.later`). The quantity b+g is positive.
For **every** candidate, the limit first queries q−(2b,2b) at

    J = t + 104(b+g) + i.

`law` proves the winner's J is the **first** mismatch between
the aligned sample and the limit: the poses agree through J,
the reads agree strictly before J, and at J the sample reads
black and the limit white. If the band has no spur, use the
previous full-path transfer theorem instead.

For an actual selected snapshot at n, wait a steps to the entrance
and another 104b+1,401 to the phase-49 flip. Alignment is
52,421+104(b−2) steps after that flip. The offset of the mismatch
since the flip is therefore 52,213+t+208b+(104g+i). Since n it is

    delay = a + 53,614 + t + 312b + (104g+i).

`actual` transports the position through **both** changes of frame
and the read through the aligned comparison. `falling` applies this
to all sufficiently late selected snapshots, at arbitrarily large
depths, under Descent.Falls and the standard-limit hypothesis.
The slopes refer to the stated **offsets**, not a progression of
absolute snapshot times or new post-mismatch behavior. A standard
limit or a nontranslating one-escape source is not asserted to exist.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveBarrier` and its dependencies. Both modules are rebuilt and
all 22 theorem axiom reports compared exactly.

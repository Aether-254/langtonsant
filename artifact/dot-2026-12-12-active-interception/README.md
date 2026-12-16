# A signed clock for every old-side interception

Work in `LangtonsAnt.Bilateral.Active.Interception`. As in
ActiveCorridor, depth k counts the additional 104-step blocks before
the phase-49 toggle. Time after it starts at zero. The coordinates
below use the same fixed canonical seed-entrance frame.

## Addressing the positive lane

For every point p satisfying x+y>0 and 68≤x−y≤78 there is a
**unique** pair (i,g), with i one of the archived 22 fresh phases
and g an integer, such that

    p = (39−cyclePos(i).x+2g, −37−cyclePos(i).y+2g).

The signed coordinate satisfies g≥−2, attained at i=48 by (35,−33).
Not every i permits g=−2; the positivity test is retained. For every
k≥26, `chart` gives the exact first visit of the flipped **reference**
to p, measured from its flip:

    stamp = 52421 + 104(k+g) + i
          = 52421 + 104(k−2) + code(i,g)
    code(i,g) = 104(g+2) + i.

The earlier prefix is on the other side of the cut, and the first
visit thereafter is certified by the seed first-visit theorem. No
trajectory search or new phase table is involved.

## First actual discrepancy

Assume u agrees with the seed on x+y≤0 and has its pose. Its old
side can be infinite. Among pairs whose point is in the **positive**
lane and black in u, minimize code(i,g). The minimum exists iff the
intersection is nonempty (`nonempty`), and the minimizer is unique.
Under this nonempty assumption `minimum` gives one fixed minimizer
for **all** k≥26. At exactly its stamp the actual flipped trajectory
has the stated pose location, reads black instead of the reference's
white, and turns the other way. Their reads agree strictly before
the stamp and their poses agree through it. The later reference visits
need not be visits of the actual orbit.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with compiled
`ActiveCorridor` and its dependencies. Both local modules are rebuilt
and all 18 theorem axiom reports compared exactly.

# When the historical rectangle sees a physical period exactly

Entry point `import BeamMass`. Supply `BeamForever.olean` and its dependencies
on the search path to `bash check.sh PATH`. Namespace
`LangtonsAnt.FinitePassage.Pulse.Beam`.

Suppose the actual ant translates from state time U with positive period P
and signed displacement w. Fix any t≥U. The following statements are equivalent:

1. The untagged rectangle-growth bits are P-periodic from departure t+P,
   with no further startup.
2. The P departures t+P,...,t+2P−1 have exactly |w.x|+|w.y| marks.
3. On **each** axis whose displacement is nonzero, its leading historical
   wall at time t+P was attained by at least one of the states with time
   j in the **closed** interval [t,t+P]. For positive displacement this is
   the upper wall; for negative displacement the lower wall. A touch is
   enough: it need not be a crossing, and the two axes need not attain
   their walls simultaneously. A zero-displacement axis has no touch
   requirement and contributes no marks in the measured block.

The statements are `cycle_iff_mass`, `cycle_iff_ready` and
`ready_iff_touch`. No initial-ink hypothesis is needed in this packet.
`growth` and `capacity` bound each axis and their sum from above by the
corresponding displacement mass. Equality leaves no hidden deficit on
either axis. `axis_period` proves the resulting exact per-axis clock.

The scalar proof splits a historical maximum at time t and compares the
two successive closed-block maxima. The second local maximum is the
first plus the signed displacement. A positive shift therefore appears
in full exactly when the previous local maximum already reached the
historical wall. A nonpositive shift contributes no further increase.
The equality propagates by the running-max recursion. Conversely even a
different positive record period active before the measured block fixes
that block's total from eventual physical displacement (`observed_mass`).

This criterion concerns the indicated onset. A shortfall there does not
exclude a later periodic signal; an oversized finite historical enclosure
can still be hiding growth.

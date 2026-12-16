# Untagged finite record test for odd periods and two marked parities

Entry point `import BeamPanel`. Supply `BeamReader.olean` and dependencies
to `bash check.sh PATH`. Namespace `LangtonsAnt.FinitePassage.Pulse.Beam`.
No numerical panel is evaluated.

Fix a view whose initial bounds enclose its ink. A mark at departure t
means that the arrival t+1 enlarges the running historical rectangle.
Let the proposed period q be positive. Set D=floor((q−1)/2), N=2^(2qD),
H=q+2q²+1+2q(2N+D). The input panel has H+q consecutive bits starting
at departure T. Its last observed departure is T+H+q−1.

* `Fits` compares T+j with T+j+q for every 0≤j<H.
* `Mixed` means one marked offset i<q and another j<2q of **opposite
  parity**. This is visible without an axis label or heading.
* `mixed_iff`: assuming Mixed, Fits alone is equivalent to the infinite
  q-clock from T. `odd_iff`: for odd q it suffices and is necessary to
  have Fits and **at least one** mark in the first q bits. Its copy q
  steps later supplies the opposite parity.
* `scan` accepts just q and a Boolean list, rejecting the wrong list
  length. On a genuine panel, `scan_iff` gives acceptance iff the infinite
  q-clock holds from T and Mixed holds. `scan_odd` removes Mixed for odd q.
  The observer uses no positions, reads, guessed translations or bounds.
  This is a mathematical finite horizon, not a practical size estimate.

The proof uses internal data which the observer does not receive. After
a read-name collision has forced physical translation, carry each visible
axis to two corresponding departures in the first two physical blocks.
A repeated column crossing must move with the drift, and the leading
wall has already been reached. Thus activated axes are saturated.
`Fits.support_test` shows the exact remaining condition: each physically
moving axis must have appeared within the first 2q ticks.

No rejection conclusion for even q with a single marked parity is
implied by a failed mixed-parity scan alone. Oversized vertical walls
on the blank trajectory can hide records for arbitrarily long positive
104-masks (see the independent BeamExample packet). The disproof here
or in the odd test concerns a specified start T, not all later onsets.

# Space-time Hamming area at fixed points, by coordinate parity

Import `QuietHueEnergy` and open
`LangtonsAnt.BlackCountBound.Sluice.HueArea`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` on absolute compiled paths for
`QuietTubes` and its dependencies. The script builds fresh copies
and compares all public theorem axiom reports. Verify the sources
with `sha256sum -c SHA256SUMS.txt`.

**Convention.** Fix a state s, possibly with infinitely many black
sites. The reference coloring is always s.board, at time zero.
Select any duplicate-free finite list xs of m sites where snapshot
n differs from the reference. These sites need not account for all
differences. At each snapshot l, `count s xs l` counts only sites
of this same fixed list where the current color differs from
s.board. Areas sum these counts over [a,z) of snapshots, excluding
z, with natural subtraction saturating at zero. A site can be
counted at many snapshots. To change the reference time, apply the
results to a restarted state.

## Bounds

* One hue (the ordered pair of coordinate parities): `square`
  gives area at least 4m² on [max(0,n+1−4m), n+4m).
* For one hue and m>0, let D>0 be the **minimum** absolute
  distance of any selected site to the head at n along one
  chosen coordinate. The sites may be on different stripes
  or opposite sides. Set H=2D+4(m−1). Then `depth_bound` gives

      4m + 2D ≤ n + 5,
      area on [max(0,n−H), n+H+2) ≥ 4m(D+m−1).

* Across all four hues let m_C be the selected count in hue C.
  For any R≥4m_C for every C, `energy_bound`, `scalar` give

      area on [max(0,n+1−R), n+R) ≥ 4 Σ_C m_C² ≥ m².

  `footprint` uses R=4m. The sum is over a partition of xs,
  not four potentially overlapping sets.

## Argument

On one hue, the restricted Hamming count starts at zero and
changes by at most one in every interval of four transitions.
With positive minimum axial distance D, the last possible
write phase gives a shared block of 4D snapshots in which all
m differences persist. Without a distance bound, a block of
four snapshots still exists. Each layer of four snapshots
before and after such a block can lose at most one difference
from the previous guaranteed count. The initial zero count
forces room on the left. `full` proves the general layer
inequality before specializing to ant orbits.

No assumption of future clearing, nonpermanence, escape or
recurrence is used; no pointwise divergence is asserted.

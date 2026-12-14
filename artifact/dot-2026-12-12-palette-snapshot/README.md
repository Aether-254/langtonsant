# A snapshot-only indicator that is eventually exact

Import `PaletteVerified` and use `LangtonsAnt.Palette.Verified`.
The executable flag `Palette.watch` depends only on the current
finite black-cell list and head coordinates, not its heading, path,
elapsed time or initial state. Starting from any finite state, the
flag stabilizes to the truth value of eventual standard translation
(`stabilizes`). The theorem does not give a bound for when it settles,
a finite-time negative certificate, or a solution to the conjecture.

* `positive`: acceptance at snapshot t proves eventual standard
  translation for an earlier finite state s if t is on that orbit
  and t's radius is at least twice s's radius. The radius is the
  maximum ℓ∞ norm of the head and all black sites. A true flag at an
  arbitrary snapshot need not imply the conclusion without this
  comparison.
* `witness`: eventual standardness holds exactly when some reachable
  snapshot passes with that radius premise.
* `two_snapshots`: a separate explicit comparison test for two
  same-orbit snapshots gives a finite positive certificate without
  the radius-doubling premise.
* `reduction`: the general conjecture is equivalent to eventual
  acceptance along every finite trajectory, not to acceptance at
  any prescribed finite time.

The proof uses the certified frontier palette and bounds the lost
initial geometry using paired clipped fronts. Run
`bash check.sh "$prior_olean_paths"` with Lean 4.36.0 and the compiled
`FrontierPalette`, entrance and diagonal-strip dependencies on the
absolute import path. The seven new modules and axiom reports are
checked in a fresh directory.

# A standard signal that hides the conserved key

Import `RipplePlanted` in Lean 4.36.0; the new namespace is
`LangtonsAnt.Ripple.Garden`. We count observations from the *start*
of the trajectory, including time zero.

## What is proved

* `planted` has 15 initially black sites. It translates by (2,2)
  with period 104 from time one (`planted_moves`), and matches the
  standard 104-word from time 97 (`planted_standard`). Its static
  position-bit signal already has period 104 from time zero.
* For a known initial support budget m ≥ 15, `sharp_signal` gives the
  exact minimum observation length at which the key is forced by this
  signal. At m = 15, 16, 17 the lengths are 47, 61, 72. For m ≥ 18,
  write m = 18 + 22k + j, 0 ≤ j < 22. The length is

      89 + 104k + offset[j],

  where the offsets in order are

      0, 1, 2, 14, 15, 16, 19, 25, 32, 33, 34,
      42, 43, 44, 47, 48, 49, 57, 58, 59, 62, 76.

  Thus, for example, 88+104k bits still allow an opposite-key ant
  with at most 18+22k initial black cells. One more bit rules it out.
  Competitors are required to start on finite boards but need not
  themselves have any kind of periodicity.
* `imitators` characterizes the exact lengths imitable by *both*
  keys at every m, including m < 15. In that range the planted board
  does not fit the budget; the statement concerns two other witnesses.
* For the **worst-case** uniform deadline D(m) of RippleCapacity,
  `affine` and `extremal_sequence` give

      52 m ≤ 11 D(m) + 315      for all m,
      89 + 104 k ≤ D(18 + 22k) for all k.

  These are lower bounds, not a claim of sharpness at all budgets.

## Why the calculation repeats

Normalize the certified highway eight steps into its trajectory. The
first 86 **interior** queries visit 33 distinct sites. Exactly 15 are
charged to the true key. The next block of 104 contains 22 first visits.
Its finite calculation is verified against the seed and the toggle
rules, not assumed. A repeat translates to a repeat. Any new site from
interior time 86 onwards has weight x+y at least two. Its translate
has weight at least six and so cannot collide with the first 104 sites;
a later collision would translate back to a prior visit. This proves
the first-visit schedule repeats indefinitely. The true invoice stays
at 15, so all later new sites increase the opposite invoice.

## Dependencies and replay

Direct imports outside this packet: `StandardHighway`, `BlankHighway`,
`RipplePeriod`, `RippleExact`, `RippleCapacity`. With their oleans and
dependencies on LEAN_PATH, run `bash check.sh --direct`. The script
checks source hashes, rebuilds all local modules in order in a fresh
directory and audits the public proof axioms.

# Exact particle law on an exposed row

Run `bash check.sh` here with Lean 4.36.0. Namespace:
`LangtonsAnt.Returns`. No support assumption is used.

* `ReturnParticles`: at a site with vertical arrival axis label its
  color by the corresponding 0/1 bit, and at a horizontal site take
  the complement. At the current head always use the actual color bit.
  This last convention accounts for a pending horizontal arrival.
  A vertical step leaves this particle field unchanged. A horizontal
  step toggles exactly the two endpoints. If neither endpoint is
  approached from or exited to the north, a horizontal traversal acts
  on the left-to-right pair by **01 → 10**, in either direction of
  traversal (`exposed_swap`).
* `ReturnTraffic`: for each site the resulting particle change equals
  the crossing count on its right edge minus that on its left edge
  (`window_balance`, under the stated exchange hypothesis). On the
  highest recurrent row, every fixed horizontal edge is crossed
  arbitrarily often. For two edges D apart, all sufficiently late
  windows have crossing counts differing by at most D (`Highest.sync`).
  The cutoff may depend on the two edges; it is not a global ceiling.
* `ReturnPressure`: K crossings of a horizontal edge in an exposed
  window require triangularly many crossings on that and successive
  edges to its right. For an n-step window starting at T+1, if the head
  stays at or below y from T through T+n+2, then every horizontal edge
  on row y satisfies **K²+K ≤ n+1** (`ceiling_pressure`). This uses
  the one-step buffers to check the exposure, and counts no events
  outside the window.

These are constraints on any trajectory with the indicated local
geometry. They do not prove or disprove actual recurrence for a finite
initial configuration.

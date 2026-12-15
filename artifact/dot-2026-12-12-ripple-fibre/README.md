# Primitive first-visit and decision clocks

Import `RippleTimings`. Namespace `LangtonsAnt.Ripple.Fibre`.

A first visit means a head position not occupied at any earlier query
of this trajectory. It does not refer to the first read of a color or
to expansion of a bounding box. Write V(n) for the number of distinct
queries at times 0 through n−1, excluding the terminal position.

For a given signal of an ant a, and a hypothetical initial black-site
budget m large enough to contain a's initial support, let Dₐ(m) be the
least number of bits needed to certify the key. `Threshold a m N`
states that on this signal, `identify` returns the correct key exactly
at lengths N and above. This is the exact per-signal threshold, not the
uniform worst case over all boards.

## General results

* Equal read tails imply equal first-visit tails, with the same temporal
  alignment (`common_fresh`). No transience or finite-support assumption
  is needed. Each discarded prefix site can contaminate at most its
  first encounter on the common tail.
* For every finite initial board, `observed` proves the equivalence

      Dₐ(m+K) = Dₐ(m)+P     for all sufficiently large m
      V(n+P) = V(n)+K      for all sufficiently large n.

  The number of distinct sites splits exactly into the two key invoices;
  the correct invoice stabilizes. The opposite invoice is then inverted
  at each prescribed budget. The proof does not use a general assumption
  of translation or a bound on how soon the clock starts.
* `late_reads` specifies the indexing: a sufficiently late first visit
  at time i+1 corresponds to a threshold at i+3. `beat_observed` equates
  eventual period P of the first-visit bit with the existence of some
  K realizing the clock above. A positive eventual read period P implies
  such a law with 0<K≤P (`from_reads`).

## Standard tails

On **every eventually standard trajectory**, `standard_first_visit`
shows that the eventual periods of the first-visit indicator are exactly
the multiples of 104. Its 22 offsets per period are given by
`standard_profile`. Two putative growth rates must agree on a common
multiple, leaving 52 as the only possible proper divisor. A pair of
unequal first-visit bits 52 apart excludes it.

For finite initial support, `standard_clock` gives the complete set of
clock pairs: (P,K) = (104k,22k). In particular all sufficiently late
per-signal deadlines increase by exactly 104 bits every additional
22 allowed black sites (`standard_deadlines`). This is a necessary
property of standard behavior, **not a converse**. A periodic first-
visit bit has not been proved to force periodic reads.

## Replay

Lean 4.36.0. Direct dependencies outside this packet are RippleStop,
RippleHarvest and HighwayEntrance. With dependencies built in LEAN_PATH,
run `bash check.sh --direct` for a clean replay and axiom checks.

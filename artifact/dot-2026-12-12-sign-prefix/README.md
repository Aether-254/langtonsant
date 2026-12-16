# Standard phase from a single reset Hamming prefix

Import `SignTracePrefix`, namespace `LangtonsAnt.SignTrace.Pulse.Prefix`.
Use Lean 4.36.0. Run `bash check.sh "$LEAN_PATH"` with absolute compiled
paths for `SignTraceDual`, `SignTracePulse` and dependencies. The script
rebuilds eight local modules in a fresh directory and compares the
axiom report. Verify files with `sha256sum -c SHA256SUMS.txt`.

## Inputs and sharp result

At unknown query t take **one reference**, the coloring there before
turning or flipping. For j=0,…,n observe H(j), the scalar number of
sites different between boards at t and t+j. Thus n moves give n+1
snapshots including the known H(0)=0. There is no pose, read color,
phase origin, absolute time or future deadline in the input.

Assume a standard 104-read suffix with canonical phase zero at U, and
that some positive physical translation already holds from t (possibly
before U). No finite-support restriction. On *each* such orbit:

* The counts determine the phase (t−U) mod 104 iff n≥24 (`sharp`).
* Exactly the same threshold holds for determining the entire future
  Hamming trace (`predicts`) or just the reset contact delay (`reveals`).
* At n=24 the decoder also gives the entire future raw read tape and
  the absolute last-contact cutoff relative to t (`forecast`). This
  delay refers to sites black at t, not necessarily when visited.
  On the blank orbit the decoder works from t=9977 (`blank`).

For the lower bound choose t=U+18 or U+33 on the very same orbit.
In both cases H(0)…H(23) are

    0,1,2,3,4,5,6,7,6,5,6,5,6,7,6,7,8,9,10,9,10,11,12,13.

At move 24 they yield **12** and **14** respectively (`alias`,
`endpoints`). Their contact delays are 166 and 252. Their distinct
full masks are 0x842580 and 0x42580; every displayed count can be
recovered from the mask by `restore`. This concerns unknown first
phase and the stated single consecutive prefix, not multiple resets
or supplementary information.

## Finite comparison, not just a hash

`decode H` only queries H(0)…H(24). It checks the initial zero and
unit steps, then packs a one at bit j for every downward transition.
`exact_counts` proves equality of packed signals iff all Hamming
snapshots agree, and `faithful` generalizes to arbitrary unit walks.
`truncated` and `mask` give the shorter-prefix laws.

The published guide coordinates in OnsetTable supply an exact match
test. A down-step at j means an odd number of visits since reset to
the current query site, excluding j itself. Only j−4, j−8,… can qualify
by the clock, at most five terms in this window (`ledger`, `measures`).
`SignPrefixCheck` kernel-checks a seven-bit-per-entry inverse indexed
modulo 887 on all 104 packed words, plus the alias; it does not replay
the orbit. No property of this table is trusted. The decoder tests
the **full 24-bit word again**, not only the residue. `valid`, `reject`
and `language` give exact acceptance and rejection for profile
compatibility. Compatibility alone is not proof an arbitrary ant is
or will become standard.

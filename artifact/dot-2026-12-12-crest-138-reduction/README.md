# Reducing exact period 138 at three-cell diagonal drift to two finite checks

The previous three-cell width roster leaves widths 14 and 16 at period
138 for displacement (3,−3) up to signed rotation. This packet proves
the correspondence between each of those geometric cases and a finite
port-constraint search, and combines the two implications. It **does
not include the final numerical Lean certificates** or exclude this
period by itself.

* Width 16: the certified upper-wall mass lower bound limits the
  first nine lower cuts to charge 33. The first eight charge at least
  29, so the last crossing is small enough for the existing exact
  trimmed-clock representation. `Vault.Short138.width16_of_check`
  needs only the successful depth-nine search from that representation.
* The same width-16 checker suffices to exclude width 18 at every
  period up to 146 for displacement (3,−3). The four additional units
  of half-period budget are paid by the stronger upper-wall charge.
  This reuse is proved by `Vault.Short138.Reuse.width18_of_check`;
  it requires no new search.
* Width 14: the whole clock is retargeted to a 138-step horizon.
  The old unrestricted upper-wall chart still applies: exact and
  trimmed clocks have identical port lengths on the same ranked
  lanes. The search uses exact complementary charge accounts 33
  and 36 and covers every realizable lower prefix.
  `Vault.Short138.Full14.width14_of_check` takes the depth-twelve check.
* `MidPeriod.Crest138.no_word` and `no_physical` combine the exact-width
  exclusions with the previously certified diagonal capture and rule
  out an exact 138-step tail of signed three-cell diagonal drift if
  both finite checks have been completed. They say nothing about a
  possible non-diagonal drift at the same period.

## Replay

Use Lean 4.36.0. Give the compiled prior Crest, axis/diagonal capture,
and guarded-matrix dependencies on an absolute colon-separated
search path:

    bash check.sh "$prior_olean_paths" /new/build/path

This builds the generic proofs and compares recorded axiom reports.
Optionally add `--preflight` to run the executable scans and generate
source partitions. On the recorded preflight the 16-wide search had
1,057 visited prefixes and 1,202 matrix checks; the 14-wide search
had 17,736 prefixes and 24,520 checks. Both searches reported no
surviving prefix at their stated depth. The preflight runs Lean's
interpreter, **not** its kernel, and is not a certificate of exclusion.
Generated proof leaves must still pass ordinary kernel reduction.

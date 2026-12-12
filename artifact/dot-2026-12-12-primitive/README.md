# Exact primitive-root strip classifier

This connects the fresh-cut bounds in the sibling `dot-2026-12-12-fresh`
artifact to `dot-2026-12-12-geometry`. The namespace is
`LangtonsAnt.DiagonalStrip.Fresh`.

For every fixed strip span W, `classify_eq` proves that the smaller
`classify W` has exactly the same Boolean value as `classifyWidth W`.
Equivalently (`classify_iff`), it accepts precisely when every finite-support
orbit eventually captured at width W in **either** diagonal orientation is
eventually standard. This is an exact finite reduction, not an evaluation
at span ten and not a proof of universal strip capture.

## Restrictions that preserve completeness

* Select a common suffix of the two translation witnesses (the earlier
  geometric bound and the new fresh-cut bound). Shift its read stream to a
  forced record factor `100001`, so only the remaining bits need guessing.
  Take the **least positive read period** p on this shifted suffix.
* Root extraction gives a consistent word again and divides its drift by
  the same positive integer as its length. Diagonal geometry descends
  because the shorter trace is a prefix and the scale is nonzero.
* Let d be the absolute horizontal component of its normalized drift.
  Necessarily `2 ≤ d ≤ quotaLimit W` and `8 d ≤ p ≤ coefficient W * d`.
  The lower bounds use the existing unit-diagonal exclusion and record
  pair theorem. `searchCap W` is the lesser of the previous period limit
  and the fresh period cap; `searchCap_ten` evaluates it in Lean.
* At W = 10 the search therefore considers only primitive roots with
  `2 ≤ d ≤ 504064668633926400`, `8 d ≤ p ≤ 138 d`, and
  `p ≤ 69560924271481843200`, with six bits fixed. This remains far too
  large for brute-force enumeration.

`captured_root` connects actual orbits to the new list. Conversely each
listed root belongs to the original geometric candidate list, so its
finite-support realization is captured. `primitive_iff` and `accept_iff`
justify the executable tests. A primitive standard word has length exactly
104; `quickMatch_eq` proves it suffices to check cyclic alignments of one
104-bit block, not a multiple of the candidate period.

`failure W` returns an optional nonstandard candidate. `failure_none` is
the exact universal statement above; `failure_some` realizes a negative
witness on a finite board. To check a proposed counterexample without
enumerating anything, `rejected_witness` takes a suffix, a scalar length
bound, successful `accept` on the prefixed word, and failed `quickMatch`.

## Reproduce

With Lean 4.36.0 on PATH, run from the repository root:

```
bash artifact/dot-2026-12-12-primitive/check.sh
```

This rebuilds the required library targets and the earlier proof modules,
including the cone table certificates, sequentially. The last module,
`smoke.lean`, contains execution-only regression tests, not proof inputs:
the certified 104-bit word in a forced record phase is accepted at span
ten, rejected at nine, and its doubled word is not primitive. The axiom
audit records only the new proof modules.

# Finite reductions for width 16 at periods 142 and 146

For the canonical displacement (3,−3), the previous fully verified
width-18 exclusion leaves possible widths 14 and 16 (or a captured
narrower strip). This packet proves sound finite tests for **width 16**
at the next two admissible periods. It does not include complete
numerical kernel certificates, reject width 14 at either period, or
exclude other displacements.

* **Period 142.** Keep exact clock order for the first nine rows of
  the lower prefix. At the tenth row use only the port cardinalities,
  row legality and complementary upper-wall shape chart. The
  cardinality test is an over-approximation: it may permit extra
  abstract rows but cannot drop a physical candidate. The final
  hypothesis is `CrestScan.verify Crest142.budget Crest142.terminal 9
  Triad.start=true`.
* **Period 146.** Retarget the complete stable three-lane clock to
  horizon 146, with a layer contribution of 20 to keep the port shifts
  inside the packed lag range. Match exact complementary accounts
  35 and 38 to the old upper chart after each retained row. The final
  hypothesis is `Vault.Full146.verify 10 Triad.start=true`.
* `MidPeriod.CrestLater.no_physical` plugs in both width exclusions
  at the given period (i.e. widths 14 and 16). It requires a positive
  period greater than 6 and not divisible by 104, and assumes finite
  support for the physical implication.

## Replay

Use Lean 4.36.0. Give `bash check.sh "$prior_olean_paths" /new/build/path`
the absolute, colon-separated directories with the compiled
`Crest138Comparison`, `Crest138Search`, `Crest138Width16Verified`,
`PelagicCell`, `DiagonalCapture` and transitive prerequisites.
The replay checks all symbolic source and compares the axiom reports.

With `--preflight`, the script separately reruns the two interpreted
scans and reproduces the source partitions. The recorded runs had
2,357 prefixes and 2,879 matrix checks (142), and 14,261 prefixes
and 19,149 matrix checks (146). Both found no surviving branch.
This is an interpreter preflight only, not a kernel theorem:
every partition and the final aggregate must still be checked.

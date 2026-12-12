# gate summary — round 35, lane F9 (`fam_census_round35.py`)

Everything below is a *reproducibility record*, not a theorem.  TIER: EVIDENCE —
external exact computation.  No `.lean` file was compiled, imported, modified or
invoked; no `.olean` was read; nothing here enters the Lean trust base.

## Deliverable

| item | value |
| :--- | :--- |
| script | `scripts/fam_census_round35.py` |
| script md5 | `7afc867b1dbe452f173cf2fdf26ef194` |
| script lines (`wc -l`) | `2135` |
| report | `research/F9_ROUND35.md` |
| log | `research/gate-logs-2026-12-10-round35/fam_census_round35.all.log` |

## Commands and exit codes (this is the pair the "bare md5" rule requires)

```
<command>: python3 scripts/fam_census_round35.py --all
  <rc>: 0        (run 1 -> research/gate-logs-2026-12-10-round35/fam_census_round35.all.log)
  <rc>: 0        (run 2 -> /tmp/r35_run2.log)
<md5>: fdcb43ade8449dd375c610628f920e18   (run 1, 313 lines)
<md5>: fdcb43ade8449dd375c610628f920e18   (run 2, 313 lines)

<command>: cmp research/gate-logs-2026-12-10-round35/fam_census_round35.all.log /tmp/r35_run2.log
  <rc>: 0   -> BYTE-IDENTICAL (no output from cmp)
<command>: wc -l research/gate-logs-2026-12-10-round35/fam_census_round35.all.log
  <rc>: 0   -> 313 research/gate-logs-2026-12-10-round35/fam_census_round35.all.log
<command>: md5sum scripts/fam_census_round35.py
  <rc>: 0   -> 7afc867b1dbe452f173cf2fdf26ef194  scripts/fam_census_round35.py

<command>: python3 scripts/fam_census_round35.py --selftest
  <rc>: 0
<md5>: c510e19d05aff23d0923405226a8e40d   (9 lines)
```

## Self-test result

```
assertions: 72 PASS / 72 total  (positive 57/57, negative controls 15/15)
SELFTEST_PASS=72/72
C_LT_2_REFUTED=yes
AXIS A306CORE: MATCH
AXIS CUTFREE4: MATCH
AXIS LIVENESS: MATCH
AXIS P7: MATCH
TIER: EVIDENCE.  Nothing here enters the Lean trust base.
```

`0 FAIL`, four axes MATCH, `RC 0` on `--all` and on `--selftest`.

## Determinism argument (why two runs are byte-identical)

No clock, no randomness, no environment read, no `hash()`-dependent ordering:
every printed collection is either a list built in a fixed order or is passed
through `sorted()`.  All decisions use exact Python `int`/`Fraction`; **no float
appears in any decision** in the script.  The twelve source files hashed in
section 0 are all from finished lanes (their last write predates this run), so
their md5s are stable across the two runs; the Lead's live journal and the
deliverables of concurrently running lanes are deliberately not hashed.

## What the gate does NOT claim

* Not a theorem.  `|cutFree 5 L|` is an external recomputation of a Lean
  `def`'s value, not a kernel statement.
* `L > 40` (axis 1), `L > 20` (axis 2), `t > 200` (ledger B, P7) are
  **UNVERIFIED** in this round and are labelled so in the log.
* `FAM19_TMIN (full q = 9 table) = 5` remains an **EXTRAPOLATION**: the full
  multi-band table does not exist in `persist-d/`.
* The `C < 2` obligation `a296_cutFreeCountingObligation` is **not** proved
  here; this round only *refutes* it (see `C_LT_2_REFUTED=yes`).
* Two other lanes' files landed in this same round
  (`A306RefuteCutFreeCountingObligation.lean`, lane P1 14:12;
  `CaseI99Family19Q9ClauseTable.lean`, lane P5 14:07).  They are **read-only
  cross-references**, deliberately NOT hashed here (they are live deliverables
  of other lanes), and nothing in them was compiled or checked by this lane.
  See section 4.5 of `research/F9_ROUND35.md`.

FILE=scripts/gate_round35.py LANE=F8 ROUND=35
md5=4a5348a662455fe9972ee3b43baa1a8d
lines=3261 (`wc -l`)  bytes=150987

# gate_round35.summary.md

This file and `gate_round35.selftest.log` are the F8 lane's own evidence for
round 35. They live in the round-35 archive because that is where the Lead's
README says tool evidence goes. **They are not module records**: neither is a
manifest subject, and both are `DOC`/`EXTRA` for `--all --round 35`.

| item | value |
| :--- | :--- |
| tool | `scripts/gate_round35.py` |
| tool md5 | `4a5348a662455fe9972ee3b43baa1a8d` |
| tool lines / bytes | 3261 `wc -l` / 150987 |
| full evidence | `gate_round35.selftest.log` (929 lines, md5 `63dc7348fa4f27424ae7ebc559e0f174`) |
| doc | `research/GATE_TOOL_ROUND35.md` (1311 lines, md5 `fbde0037cbd08455ae419e863fd47f3d`) |
| `--selftest` | `SELFTEST_PASS=108/108` (POS 59/59, NEG 49/49), `SELFTEST_ENCODES_ARTIFACT=0`, exit **0** |
| round-34 predecessor | `scripts/gate_round34.py` byte-unchanged, md5 `41d6c1c2a5bcdde42900c78baaaf621a` |

## The commands, and what each one actually returned

Every exit code was taken with `cmd; echo $?`, never through a pipe. Full
stdout for each is in `gate_round35.selftest.log`.

| # | command | exit | headline |
| :-: | :--- | :-: | :--- |
| 1 | `python3 scripts/gate_round35.py --selftest` | **0** | `SELFTEST_PASS=108/108`, artifact 0, 108 case records |
| 2 | `... --all --round 34` | **0** | `GATE_VERDICT=ALL_PASS`, 7/7 PASS, `DEF_PROP all=7 bare=5 fake=0`, `DEF_PROP_VERDICT_SPLIT fake_verdict_input=0 stated_flag_input=7` |
| 3 | `... --all --round 33` | **1** | `GATE_VERDICT=PARTIAL_PRESENT`, 6 PASS + 1 PASS_PARTIAL (`CaseI97`, the two `:= True` fakes), `DEF_PROP all=7 bare=3 fake=2`, split `2 / 5` |
| 4 | `... --archive-check --round 34` | **0** | `MISSING_LOG=0`, `LOG_PRESENT=7`, `ARCHIVE_CHECK_VERDICT=COMPLETE` |
| 5 | `... --archive-check --round 35` | **1** | `MISSING_LOG=6`, `LOG_PRESENT=1` (S113, landed 13:54), `ARCHIVE_CHECK_VERDICT=INCOMPLETE` |
| 6 | `... --module S113LayerTableMinimalPeriodSelfContained --round 35` | 0 | `PASS_PARTIAL` on `WITNESS_ABSENT`; `printed=7 targets=7`, `exit_spelling=EXIT:` |
| 7 | `... --all --round 35` | 1 | `GATE_VERDICT=REJECTED_PRESENT`, `all_pass=0 partial=1 rejected=6 failed=0` |
| 8 | `... --fix-move --round 35 --manifest <7 modules>` (dry by default) | 0 | `MOVE_ELIGIBLE=1`, `WOULD_MOVE`, `DIR_UNCHANGED=yes` |
| 9 | `... --ledger-remeasure --manifest /tmp/ledger35.txt` | **1** | 1 MATCH (the tool itself, 3261), 1 MISMATCH (A304 claimed 500, measured **441**, delta −59), 1 `NO_EXPECTED` |
| 10-12 | `--fix-move` on a copy: dry, `--apply`, `--apply` again | 0,0,0 | dry moves nothing; apply 1 moves 1 (`BYTES_PRESERVED=yes`); apply 2 moves 0 and the digest equals apply 1's |

## What changed, in one line each

1. **Off-by-one fixed.** `AST_AUDIT lines=` (and `--scan lines=`) is now
   `blob.count(b"\n")` = `wc -l`. Round 34 printed `lines=2866` for a 2865-line
   file; this tool prints `3261` for its 3261 lines and still reports the
   round-34 value (`3262`) on `AST_AUDIT_LINES_RULE`, pinned by
   `pos_ast_lines_is_wc_l` and `neg_round34_lines_was_one_too_many`.
2. **`SELFTEST_PASS` format kept** as `<P>/<P+N>` with the denominator spelled
   out on the next line.
3. **The rule change.** `FAKE_OBLIGATION` (`def … : Prop := True`) is a
   verdict input (`PASS_PARTIAL`); a **real** `def … : Prop` is a `FLAG` and
   can never lower a verdict. Two independent inputs, two independent print
   paths (`! FAKE_OBLIGATION` vs `* FLAG DEF_PROP_STATED`), plus
   `DEF_PROP_VERDICT_SPLIT` in `--all`.

## Ordering note (for reproducing rows 5 and 7)

Rows 2–8 were run against the archive **before** these two evidence files were
written into it. At 14:00 the round-35 archive held
`README.md`, `LEAD_INDEPENDENT_CHECK.md`, `a304_transport_reuse.py`,
`S113LayerTableMinimalPeriodSelfContained.{lean.log,summary,lead-recompile.log}`
— one live lane record and the Lead's own trace. A re-run now additionally
lists `gate_round35.selftest` as an `EXTRA_SUBJECT`; extras never affect the
manifest aggregate, and no number above was recomputed from a transcription.

## Scope

Nothing was compiled; no Lean process was started (`AST_AUDIT_SUBPROCESS_CALLS=0`,
`SUBPROCESS_IMPORTED=False`); no network I/O (`NETWORK_IMPORTS=none`); no
`.olean` was consulted as evidence. `PASS` is a statement about the archive's
internal consistency, never about the truth of any theorem.

# F10 · round-36 summary — `research/PREPRINT_V11_DELTA_V8.md`

Lane F10, round 36. Deliverable `research/PREPRINT_V11_DELTA_V8.md`: **391 ls / 65,684 B / md5 `9aa92856f6b02696fab24321da167976` of `head -n -3`** (whole-file md5 `a9a55db0deadcab34c421420e6f4fbe4`; the delta is a file and cannot hold its own digest, so its footer records `wc -l`, `wc -c`, and the digest of itself minus its 3-line footer comment). **Nothing executed**: no `.lean` written, no `lake build`, no gate tool, no census script; verbs were `wc`/`stat`/`md5sum`/`grep`/`sed`/`ls`/`find`/`date`/`diff`/`cat` and one `python3 -c` `sum()` over nine already-measured integers.

## Σ appendix, recomputed this wake from the seven round-35 logs (zero-axiom counted in BOTH emitted forms)

| module | ls | B | thm | printed | zero-ax (FORM A) | dep (FORM B) | `Classical.choice` | `sorryAx` rows |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: |
| `[A306]` | 269 | 11,199 | 8 | 8 | 1 | 7 | 0 | 0 |
| `[A307]` | 753 | 32,109 | 43 | 43 | 14 | 29 | 0 | 0 |
| `[S113]` | 195 | 9,570 | 7 | 7 | 3 | 4 | 0 | 0 |
| `[R145]` | 395 | 18,927 | 19 | 19 | 12 | 7 | 0 | 0 |
| `[CI99]` | 911 | 50,618 | 99 | 99 | 95 | 4 | 0 | 0 |
| `[BP149]` | 351 | 15,385 | 19 | 19 | 5 | 14 | 0 | 0 |
| `[CI100]` | 976 | 53,839 | 42 | 42 | 10 | 32 | **22** | 0 |
| **Σ** | **3,850** | **191,647** | **237** | **237** | **140** | **97** | **22** | **0** |

Closure, both ways: `140 (A) + 97 (B) = 237 = printed`; per row `A + B = rows` (`8=1+7`, `43=14+29`, `7=3+4`, `19=12+7`, `99=95+4`, `19=5+14`, `42=10+32`); axiom-family partition `[p]` 17 + `[p,Q]` 58 + `[p,choice,Q]` 22 = 97 = dep, with the 22 choice rows ⊆ the 22 `[p,choice,Q]` rows (all in `[CI100]`, all `omega`-over-`Int`); `sorryAx` **0** axiom rows, `Lean.ofReduceBool`/`trustCompiler` **0**.

## Difference against the round-35 record

**完全一致 — 无差异.** Lines `269/753/195/395/911/351/976 = 3,850`, printed `8/43/7/19/99/19/42 = 237`, zero-axiom `1/14/3/12/95/5/10 = 140`, `choice = 22` and all seven md5 prefixes reproduce from the bytes and from `research/gate-logs-2026-12-10-round35/`. Round 35's Σ was also **legal under its own new rule**: no input cell is `—`.

**Four things that WOULD have manufactured a false difference (all resolved in the delta's §5.3):**
1. `grep -cE '^(theorem|lemma) '` returns **238**, not 237 — `Round145RankUsedStrictIncrease.lean:271` is a *docstring prose line* starting "theorem `r145_blank_prefix_reaches` proves…". True count 19 = its 19 prints.
2. `grep -c 'sorryAx'` returns **1**, not 0 — `BP149…lean.log:39` is the lane's own gate line `sorryAx: 0`, not an axiom row.
3. The `def:Prop` pattern returns **1** for `[A306]`, but `A306…lean:11` is a *docstring quotation* of `A296`'s obligation; `[A306]` declares **zero**. Real total is **6** (1 parameterised, 5 bare, 0 fake).
4. `[GATE35]`'s round-34 aggregate is `all_pass=0 rejected=7` in `CAMPAIGN_STATE:6661` and `all_pass=7` in `gate_round35.lead-all-round34.log:173` — different **timestamps** (`:6661` says "no round-34 log exists yet"), not a regression.

**New findings this wake (not in the round-35 record):** `[CI100]`:330 `caseI100_clause_count` is **character-identical to `[CI100]`:321 `pred100_clause_count`** apart from its name, so it does not measure the twelve class lemmas its docstring names; and the round-35 archive uses two summary spellings (4 × `.lean.summary`, 3 × `.summary`), which will make a spelling-keyed `--archive-check` report three phantom missing files.

## The three places I am most likely to be wrong

1. **`[A307]`'s 14 zero-axiom rows are counted but named only compactly** (delta §5.2 lists "the `a307` leaves printed at `:707`–`:749`" with four spelled out). The **count** is measured (`grep -c 'does not depend on any axioms'` = 14, and `14 + 29 = 43 = printed`, so it cannot be off without breaking closure); the **name list** is the least-verified cell in the Σ appendix. Verify by reading `A307…lean.log` rows directly.
2. **"`|cutFree 5 1| = 2` is derivable from `[A307]`'s width lemmas plus `a296_card_words`" is a derivability claim I did not formalise.** The ingredients are all kernel (`A307`:429, `:447`, `:518`, `:526`, `:534`; `A296`:57), and the numeral itself is measured (`fam_census_round35.all.log:44`), but the *composition* is my argument, not a proof — which is exactly why round-36 P1 (`A308`) exists. Do not quote it as kernel.
3. **The §3.2 thesis that `43/64` is a threshold only in the tail version is an interpretive claim, made checkable by three numbers but not by a theorem.** The numbers are: density `1` at `L = 1` (`2 = 2^1`), `3/4` on `4 ≤ L ≤ 7` (`A305`:561), `43/64` on `L ≥ 8` (`A304`:346). If a reader takes "threshold" to mean only "the constant `2` is sharp", then the head refutation yields it too, and my distinction collapses to a distinction about *quantified rates* rather than about constants. That reading is defensible; the delta argues for the rate reading explicitly rather than hiding the choice.

**Nothing in this summary asserts any round-36 result.** `research/gate-logs-2026-12-10-round36/` contained one file (`README.md`) at the snapshot; ten lanes were in flight and are not polled.

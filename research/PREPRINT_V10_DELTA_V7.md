# Preprint v10 — delta v7 (against canonical Audit **v2.4**; builds on delta v6)

**Status: DELTA DRAFT — this is not a release.** No preprint has been posted, no tag cut, no GitHub
Release made, no Zenodo deposit, no PDF built, no venue chosen, no priority claim staked. **Nothing in
this file has been submitted or archived anywhere**, in any form, by anyone. It is internal working
text written to be *ready* to become paper prose, and it should be read as such.

**Additive to v6, not a replacement of it.** `research/PREPRINT_V10_DELTA_V6.md` remains the operative
delta; V7 adds three sections (Front B, Front B′, the census floor) and changes no V6 statement. In
particular the canonical aggregate **v2.4 = `343` modules / `224,231` lines / `9,121` theorems /
`2,060` axiom-free** is **unchanged**, remains canonical, and is **not** touched by anything here: neither
`[S85]` nor `[B145]` appears in `scratch-codex/audit-v24/` (`grep -rl` over that directory returns
nothing), so neither is part of the `v2.4` count. V6's §4 items 1–2 (midpoint class open; span-6
emptiness open with envelope-bounded absence) **stand as written**; §3.5 below narrows one of their
evidence readings, and §4.4 narrows the other.

**No new mathematics of my own.** Every claim is a restatement, a scope boundary, or a status grade of
a **named declaration** (file + line), a **named gate log**, or a **named report**. The two pieces of
arithmetic this file performs (`2^18 / 192 ≈ 1366`; and the sums in §4.1) are labelled as arithmetic on
numbers quoted from a named source.

**Write discipline (what the lane actually did).** Only two files were created:
`research/PREPRINT_V10_DELTA_V7.md` (this one) and `research/ROUND25_DAYTONA_DIGEST.md`. **No `.lean`
file was written, edited, reformatted or compiled**; **no `lean`, `lake build` or `pdflatex` was run**;
`SingleBlackEarly` / `SingleBlackFull` were not named in any command. Only `ls`, `wc`, `md5sum`,
`sha256sum`, `grep`, `sed`/`awk` (read) and `cat` were used.

---

## 0. Source key — every key resolves to an absolute path

| key | absolute path | what it is |
| :--- | :--- | :--- |
| `[S85]` | `/root/langtonsant/scratch-codex/persist-b/S85LayerTablePeriodGapGeneral.lean` | Front B module, **280 lines / 13,250 B**, md5 **`f647e8b3a5acdd07a389ebcdddc22213`**, sha256 `8c3fc03f…5483c` |
| `[B145]` | `/root/langtonsant/scratch-codex/persist-bprime/B145EvenMidpointLayerBalanceReduction.lean` | Front B′ module, **200 lines / 9,780 B**, md5 **`9c0d1c106b0defaaa6723da9b6c3b4e8`**, sha256 `b995329a…c1da9` |
| `[GS85]` | `/root/langtonsant/research/gate-logs-2026-12-09-round24/S85LayerTablePeriodGapGeneral.summary` and `.lean.log` | the gate record of `[S85]` |
| `[GB145]` | `/root/langtonsant/research/gate-logs-2026-12-09-round24/B145EvenMidpointLayerBalanceReduction.summary` and `.lean.log` | the gate record of `[B145]` |
| `[GATE]` | `/root/langtonsant/scripts/gate_md5_stable.sh` | the runner that produced both records (md5-before/md5-after wrapper) |
| `[S83]` | `/root/langtonsant/scratch-codex/persist-b/S83LayerTablePeriodSharpLowerBound.lean` | the `m`-dependent period bound this lane reuses |
| `[S65]` | `/root/langtonsant/scratch-codex/persist-b/S65DiagonalMasterV6.lean` | `gap_three_unconditional`, re-exported (`:63–70`) |
| `[S83E]` | `/root/langtonsant/scratch-codex/persist-b/S83SpanSixEmptyEnvelope.lean` | the `P = 18` survivor module §4.4 is about |
| `[S86]` | `/root/langtonsant/scratch-codex/persist-b/S86SpanSixEnvelopeBlockCertificate.lean` | the measured `-M1536` block-width ladder §4.3 quotes |
| `[BP142]` | `/root/langtonsant/scratch-codex/persist-bprime/BP142EvenMidpointWordSearch.lean` | `EvenMidpointLayerBalance` (`:118`), `no_midpoint_P8` (`:289`) |
| `[BP140]` | `/root/langtonsant/scratch-codex/persist-bprime/B140PortVoltageOddSlackAndAttainment.lean` | `midpointSystem` (`:567`) — an abstract `PortSystem`, **not** a word |
| `[BP69]` | `/root/langtonsant/scratch-codex/persist-bprime/BP69GeneralPortTable.lean` | `inDir_close` (`:269`), `northCount_eq_outCount_north` (`:288`) |
| `[BP70]` | `/root/langtonsant/scratch-codex/persist-bprime/BP70*.lean` | `leftCount` (`:55`), `windingNumber` (`:67`), `inCount_eq_right_add_left` (`:145`) |
| `[TD]` | `/root/langtonsant/TwoCellDiagonalExtremal.lean` | `stdHighwaySE` (`:1688`), `stdHighwaySE_consistent` (`:1691`), `stdHighwaySE_drift` (`:1699`) |
| `[ENUM]` | `/root/langtonsant/PeriodicWordEnumeration.lean` | `checkNoWords` (`:16`), `checkNoWords_sound` (`:19`) |
| `[CENS]` | `/root/langtonsant/research/BP143_CONSISTENCY_CENSUS_ROUND24.md` | the `P ≤ 26` census report, graded in §4 |
| `[C]` | `/root/langtonsant/research/CAMPAIGN_STATE.md` | campaign log — cited **by quoted sentence**, never by line number |
| `[D]` | `/root/langtonsant/research/daytona-2026-12-08/` | Daytona archive, graded in the companion digest |

**Identifier hygiene — the campaign's own rule.** A name may not advertise what its statement does not
say. Three identifiers below contain tokens this campaign bans as *adjectives* (`sharp`,
`unconditional`): `s83_sharp_period_bound`, `s83_sharp_period_lower_bound`,
`S65.gap_three_unconditional` — plus the file name `S83LayerTablePeriodSharpLowerBound.lean`. They are
quoted **as identifiers/paths only**; this file never uses those words descriptively, and **no claim below rests on
attainment/minimality of `s83_sharp_period_bound m`** — that attainment is exactly what
`s85_period_law_open` (`[S85]`:259) records as open, and §2.5 of this file states it as open.

Scope words, as fixed by V6: **finite-window**, **abstract tier**, **word tier**, **class coverage**.

---

## 1. What changed since v6 — three additions, no corrections

| § | addition | why it is new |
| :--- | :--- | :--- |
| §2 | `s85_period_ne_four` + `s85_period_six_impossible` (`[S85]`:118, `:191`) and their witness/limits | first **general, `∀ m > 0`** layer-table period gaps whose derivation *consumes* the consistency hypothesis via the span bound; §2.2 grades exactly how far that claim travels |
| §3 | `b145_layer_balance_iff_arc_count` + `b145_stdHighway_genuine_refutation` (`[B145]`:83, `:136`) | first **word-level** refutation of the even-midpoint class whose negated hypothesis is **inhabited** — one `(m, P)` point, §3.5 |
| §4 | the `P ≤ 26` census floor and its grading | `P ≥ 27`, i.e. `P ≥ 28`; and the retroactive vacuation of `[S83E]`'s only kernel cell |

**Nothing in v6 is retracted.** V6 §1.1–§1.5 (the `q = 5` family closure, the label correction, the
15-row ledger, the reproducibility appendix, `BP141.w208`) is **unchanged** and is not restated. V6 §4
items 1–3 remain open with the same status; §7 below records only what V7 adds to that list.

---

## 2. Front B — the first general layer-table period gap whose proof consumes its hypothesis

### 2.1 The declarations, verbatim in substance

`[S85]`:99 defines the predicate the whole lane is about — the *existence* reading of "there is a layer
table of period `P` and drift `m`":

```
def LayerTablePeriod (P m : Nat) : Prop :=
  ∃ (w : Nat → Bool), ConsistentWord P w ∧ wordDrift P w = diagDrift m
```

with the reused bound `s83_sharp_period_bound m := if m % 2 = 0 then 4*m+12 else 4*m+14`
(`[S83]`:108), read through the lower-bound lemma

```
theorem s83_sharp_period_lower_bound {m P : Nat} {w : Nat → Bool}
    (hm : 0 < m) (h : ConsistentWord P w) (hd : wordDrift P w = diagDrift m) :
    s83_sharp_period_bound m ≤ P        -- [S83]:119–131
```

whose two branches are `(gap_three_unconditional hm h hd).2.1` and `….2.2.1 hodd` (`[S83]`:124,
`:130`), i.e. `[S65]`:64–70 → `BP102.gap_three_unconditional`, of which `[S83]`:113–118 says it "holds
on every span". **`h : ConsistentWord P w` is a hypothesis of that lemma and is consumed there** — it
is not decoration, and it is not discharged from an emptiness fact.

Three theorems follow, all over the same arithmetic core `s85_bound_ge_four_m_twelve` (`[S85]`:107,
`4 * m + 12 ≤ s83_sharp_period_bound m`):

| declaration | line | statement | axioms `[GS85]` |
| :--- | --: | :--- | :--- |
| `s85_period_ne_four` | `[S85]`:118 | `(m : Nat) (hm : 0 < m) → ¬ LayerTablePeriod 4 m` | `[propext, Classical.choice, Quot.sound]` |
| `s85_period_six_impossible` | `[S85]`:191 | `(m : Nat) (hm : 0 < m) → ¬ LayerTablePeriod 6 m` | `[propext, Classical.choice, Quot.sound]` |
| `s85_period_six_no_words` | `[S85]`:205 | `checkNoWords 6 = true` — `decide +kernel`, all `2^6 = 64` words | `[propext]` |

Both gap proofs are the same four lines: instantiate → `hb : bound m ≤ P` from
`s83_sharp_period_lower_bound` → `hgt : P_target < bound m` from
`P_target < 4*m + 12 ≤ bound m` → `omega`. For `P = 4` the chain is `4 < 4m+12 ≤ bound(m) ≤ 4`; for
`P = 6` it is `6 < 4m+12 ≤ bound(m) ≤ 6`, and `4m+12 ≥ 16` at `m ≥ 1`.

**What the two theorems say, in ant terms.** A genuinely consistent periodic ant orbit that transports
itself by `(m, −m)` per period cannot have period 4, and cannot have period 6 — for **every** `m > 0`
at once, i.e. it excludes period 4/6 at every positive diagonal drift simultaneously, not only at a
sampled `m`.

### 2.2 Why this is not the `no_midpoint_P8` shape — and exactly where that claim must stop

The campaign has one recorded failure of this kind, quoted from `[BP142]`:45–58: `no_midpoint_P8`
(`[BP142]`:289) is **true because its hypothesis is unsatisfiable** — `EvenMidpointWord` conjoins
`ConsistentWord`, and there is no `ConsistentWord 8 w` at all — so it "is the same vacuity as proving
`¬ ∃ x, (False ∧ Q x)`". A theorem of that shape is not evidence about the class it names.

**The contrast that matters here is about derivations, and it has to be stated with its own caveat.**

| route to `¬ LayerTablePeriod 4 m` | what it establishes | present in the tree? |
| :--- | :--- | :--- |
| **structural span bound** | for all `m > 0` at once, from `bound(m) ≤ P` with `hc` consumed — **no** fact about which words exist is used | **yes**, `s85_period_ne_four` (`[S85]`:118) |
| **period enumeration** | `∀ w, ¬ ConsistentWord 4 w` — *stronger* (drift-free), and it would give the gap for free | **no at `P = 4`**; the same route *is* shipped at `P = 6` as `s85_period_six_no_words` (`[S85]`:205) + `s85_period_six_no_word` (`:210`) |
| **census (outside the kernel)** | 16 words at `P = 4`, 6 candidates, **0** consistent (`[CENS]` §3) | yes, as computation, **not** as a theorem (§4) |

So the honest claim is **narrower than "the first non-vacuous period gap"** and it is this:

> `s85_period_ne_four`'s **derivation** is not a nonexistence fact: it goes through the span/period
> inequality with `hc : ConsistentWord 4 w` consumed, and it therefore instantiates at every `m > 0`
> and at every target period the bound exceeds. Its **statement**, however, is *also* reached by the
> census, because `[CENS]` places `P = 4` inside the `P ≤ 26` window in which no consistent word
> exists at all. A reader who accepts the census may regard the statement as doubly true; the content
> this file claims is the route, which is census-independent and kernel-checked.

Two consequences a paper must not elide:

1. **At `P = 6` the module itself ships the stronger, drift-free form** (`[S85]`:205, `:210`). Anyone
   quoting "period 6 is impossible" should quote `s85_period_six_no_word` — it says
   `∀ w, ¬ ConsistentWord 6 w` with no `diagDrift` hypothesis at all — and should say that the
   `P = 6` *instance* of the structural route is then redundant **as a statement** while remaining
   the only route that generalises in `m`.
2. **`P = 4`'s hypothesis is, per the census, uninhabited too.** That is precisely why §2.1 is written
   about the *derivation* and not about "the first evidence that period 4 is impossible". The evidence
   for that is `[CENS]` §3, and it is computation.

What is *genuinely* new and survives both caveats: the campaign now has a **kernel** proof of a
`∀ m > 0` period gap that (i) does not consume the census, (ii) does not consume an enumeration, and
(iii) is a schema instantiable at any `P` the bound exceeds — whereas the campaign's previous Front B
negatives were either period-enumerations (vacuity-prone) or `Classical.em` bookkeeping.

### 2.3 The finite-range certificate, and why it must not be counted as coverage

`[S85]`:132–189 adds a second, independent machine check of the same arithmetic on `m ∈ [3, 9]`:
`s85_range_cert_pred` (`:132`), `s85_range_cert` (`:138`, a `List.range 10` scan),
`s85_range_certificate : s85_range_cert = true` (`:143`, `decide`, **axiom-free**),
`s85_range_cert_sound` (`:148`), `s85_period_ne_four_range` (`:160`, `3 ≤ m ≤ 9`), and
`s85_range_arithmetic` (`:174`, nine closed-numeral conjuncts, **axiom-free**).

**Grading, per the round-24 rule that a certificate may not be counted twice:** `s85_period_ne_four_range`
is a **corollary** of `s85_period_ne_four` restricted to `3 ≤ m ≤ 9`; it is not additional coverage and
must never be added to a "periods ruled out" tally. Its value is exactly one thing — a second, `decide`-based
check that `s85_bound_ge_four_m_twelve`'s two branches were not mis-transcribed. `[C]` records the same
verdict in the sentence beginning *"Redundant but harmless"*, and adds the (correct) instruction that it
"must not be counted as additional coverage". **The lane's ledger and the module disagree on one detail
of that sentence — see §2.4(c).**

### 2.4 Four reporting notes on the same file — three are defects, one is a trap

**(a) The witness name advertises a period that the file proves impossible.**
`s85_period_ge_six_witness` (`[S85]`:220) states

```
LayerTablePeriod 104 2 ∧ 6 ≤ 104
```

Its name reads as "there is a layer table of period ≥ 6", and its docstring (`[S85]`:215–219) says so
honestly ("it is NOT a period-exactly-6 table"). But `s85_period_six_impossible` (`:191`) and
`s85_period_six_no_words` (`:205`) are in the *same file*, and they say period 6 is empty. The second
conjunct is `(6 : Nat) ≤ 104`, discharged `by decide` (`[S85]`:223) — closed arithmetic on the same
literal that names the period. **It is decoration, not content**: the theorem's content is the first
conjunct, `LayerTablePeriod 104 2`, i.e. an inhabited layer table at the certified standard highway
`TwoCellDiagonal.stdHighwaySE` (`[TD]`:1688; consistency `[TD]`:1691, drift `(2,−2)` `[TD]`:1699) with
`P = 104`, `m = 2`.

**Citation rule adopted here: cite it as `s85_period_104_witness`**, and say why — the source name
`…_ge_six_…` advertises `≥ 6` while the only information in the statement is `= 104`, and 6 is
impossible in the same file. `[C]` records the identical finding ("the conjunct `6 ≤ 104` is trivial
arithmetic on the same number as the period… The name should read `s85_period_104_witness`").

**(b) The same defect class appears once in `[B145]`** — §3.2 below — and is graded there.

**(c) A line number in the lane ledger does not resolve in the module.** `[C]`'s sentence reads
"s85_range_certificate (decide over m ∈ [3,9]) restates a corollary of the general theorem **at line
118**". Measured in `[S85]`: `s85_range_certificate` is at **line 143**; line 118 is
`s85_period_ne_four`. The *substance* of the ledger sentence is right (it is a corollary of the general
theorem); only the pointer is wrong. This file cites `:143`, and the companion digest's §3 shows the same
hazard concretely: `SUMMARY.md` line numbers quoted in round 23 no longer resolve, because the file was
patched. **Quote declarations, not line numbers, in append-only or patched logs.**

**(d) The `forbidden_source` field in both gate summaries is non-zero and that is not a defect.**
`[GATE]`:18 counts source **lines** matching
`sorryAx|Lean.ofReduceBool|^axiom |^opaque |native_decide|implemented_by`. `[GS85]` records
`forbidden_source=1` and `[GB145]` records `=2`; measured here, the three hits are docstring lines that
*list what is absent*: `[S85]`:15 (`## native_decide/unsafe/implemented_by/Lean.ofReduceBool)`) and
`[B145]`:52–53 (`no native_decide, no Lean.ofReduceBool, no unsafe, no / implemented_by.`). **No line of
either file begins with `axiom`/`opaque`, and no proof uses `native_decide`** — the field is a text
grep, and a text grep on prose is not a trust claim (the same lesson as V6 §3.3 F1).

### 2.5 The gate record

`[GS85]`, verbatim:

```
=== S85LayerTablePeriodGapGeneral (scratch-codex/persist-b) ===
md5_before=f647e8b3a5acdd07a389ebcdddc22213 md5_after=f647e8b3a5acdd07a389ebcdddc22213 stable=yes
EXIT=0 wall=1s lines=280
errors=0 memcap=0
forbidden_source=1
```

followed by **12** emitted `#print axioms` results: 4 × `[propext, Classical.choice, Quot.sound]`,
3 × `[propext, Quot.sound]`, 1 × `[propext]`, and **4 × "does not depend on any axioms"** (sum 12). The
axiom-free four are `s85_range_certificate`, `s85_range_arithmetic`, `s85_witness_arithmetic` — **three
theorems** — plus `s85_period_law_open`, which is a **`def … : Prop`** (`[S85]`:259), not a theorem.
**Report it as `3 theorem + 1 open Prop`, never as "4 axiom-free theorems"** (`[C]` grades the same
way). `#print axioms` on a `def : Prop` is bookkeeping: it says the *statement* uses no axioms, which
is true of every `Prop` definition.

Counting discipline, measured here: `grep -cE '^[[:space:]]*#print axioms' [S85]` = **12** and the
textual `grep -c '#print axioms'` = **12** — this file is the rare case where the two agree, so it does
not reproduce V6 §3.3 F1's +1 defect. The 12 commands are `[S85]`:269–280.

Two provenance caveats, both from `[GATE]` itself: the runner invokes
`/usr/local/bin/lean -M1536 -DwarningAsError=true -o <in-tree>/<MOD>.olean <MOD>.lean`, so (i) the
`-M1536` flag is a property of **the runner**, not of the log — `[GS85]`'s bytes do not contain it — and
(ii) unlike the round-21 reproduction driver (`scripts/reproduce_round21.sh`, which redirects `-o`),
this runner **overwrites the in-tree `.olean`**; the `.olean` mtime (00:11:29) therefore post-dates the
source (00:10:21) and is *not* independent evidence. And per V6 §3.3 **F2**, `wall=1s` is a measurement
of one scheduled run, **not a property of the module**; do not quote it as "the module compiles in 1 s".

---

## 3. Front B′ — the layer-balance reduction, and one word-level refutation

### 3.1 The reduction

`[B145]`:83 states

```
theorem b145_layer_balance_iff_arc_count {m P : Nat} {w : Nat → Bool}
    (hclose : inDir w P = inDir w 0) :
    EvenMidpointLayerBalance m P w ↔
      (northCount P w : Int) = 2 * (BP70.leftCount P w .north : Int) +
        BP70.windingNumber P w + ((m / 2 : Nat) : Int)
```

with `EvenMidpointLayerBalance m P w` = `leftCount P w .east = leftCount P w .north + m/2`
(`[BP142]`:118–120). So the **east-vs-north left-turn balance** is equivalent to a **single forced
north arc-count (flux) identity**. The proof (`[B145]`:87–96) is one per-direction flux lemma —
north arrivals = right + left, via `northCount_eq_outCount_north` (`[BP69]`:288),
`outCount_eq_inCount` (`[BP69]`:251), `inCount_eq_right_add_left` (`[BP70]`:145`) — plus a single
`omega` over the five quantities `{lE, lN, rN, northCount, m/2}`. `[B145]`:19–21 records *why* the
proof has that shape: "a single `omega` over all eight counts blew `-M1536` in B143", so the table is
assembled per direction.

**Domain.** The hypothesis is **closure of the phase walk**, not consistency. `b145_layer_balance_iff_arc_count_consistent`
(`[B145]`:101) restricts it to `ConsistentWord` via `inDir_close` (`[BP69]`:269). So the equivalence
holds on a strictly larger class than consistent words — a genuine structural identity, not a fact
about highways.

### 3.2 The refutation — and the one decorative conjunct in it

`[B145]`:136:

```
theorem b145_stdHighway_genuine_refutation :
    ConsistentWord 104 TwoCellDiagonal.stdHighwaySE ∧
      wordDrift 104 TwoCellDiagonal.stdHighwaySE = diagDrift 2 ∧
      2 % 2 = 0 ∧
      ¬ EvenMidpointLayerBalance 2 104 TwoCellDiagonal.stdHighwaySE
```

Read against `[CENS]` §5 and `[C]`'s P3 sentence: `lE = lN = 11` while `m/2 = 1`, so
`11 = 11 + 1` fails; the word is the certified standard highway (`[TD]`:1691, `:1699`), `m = 2` is
even, and `diagDrift 2 = (2, −2)` (the drift conjunct is `simpa [diagDrift] using
TwoCellDiagonal.stdHighwaySE_drift`, `[B145]`:145–146).

**Why this is the non-vacuous one.** `no_midpoint_P8` (`[BP142]`:289) refutes the class at a period
where no consistent word exists (`[BP142]`:45–58). This refutes it at a period where one **does** —
`two-cell diagonal, 104 steps, drift (2,−2)` — so the negated hypothesis is **inhabited**. That is the
whole advance: not a stronger statement, but a statement whose hypothesis is not empty.

**Grading defects, both stated plainly:**

- The conjunct `2 % 2 = 0` is discharged `by decide` (`[B145]`:148) — closed arithmetic on the same
  literal that names `m`. **It is decoration, exactly like `6 ≤ 104` in §2.4(a).** It is *not* as
  misleading as §2.4(a), because the name `…_genuine_refutation` does not advertise evenness; but a
  reader counting conjuncts should count **three** substantive ones.
- `b145_stdHighway_layer_balanced_at_zero` (`[B145]`:116) shows the same word satisfies
  `EvenMidpointLayerBalance 0 104` (`lE = lN`). The module's docstring (`[B145]`:31–35) flags that
  `m = 0` is **not** the highway's drift, so this is inhabitance of *the arithmetic*, **not** a midpoint
  word. Any paper sentence that drops that caveat turns a true lemma into a false claim.

### 3.3 Three tiers that must never be merged (four rows; `(a′)` is one fact inside tier `(a)`)

| tier | declaration | what it is | axiom base `[GB145]` |
| :--- | :--- | :--- | :--- |
| **(a) word-level refutation** | `b145_stdHighway_genuine_refutation` (`[B145]`:136) | **the result**: a real `Nat → Bool` word, consistent, drift `(2,−2)`, off the midpoint | `[propext, Classical.choice, Quot.sound]` |
| (a′) same, single fact | `b145_stdHighway_not_layer_balanced` (`[B145]`:128) | the `decide` on the concrete word | `[propext, Classical.choice, Quot.sound]` |
| **(b) port-system positive** | `b145_midpoint_system_witness` (`[B145]`:160), `b145_midpoint_system_layer_balance` (`:153`) | `BP140.midpointSystem` (`[BP140]`:567) = `{k := 2, m := 2, N := 5, P := 24, lE := 2, lN := 1, …}`, `psValid` + `psEvenM` + `psSlack = 0`; the balance `2 = 1 + 1` holds | **none** (both axiom-free) |
| **(c) word-level existence** | `b145_midpoint_word_open` (`[B145]`:185) | `∃ m P w, 0 < m ∧ m % 2 = 0 ∧ ConsistentWord P w ∧ wordDrift P w = diagDrift m ∧ EvenMidpointLayerBalance m P w` — **open**, a `def : Prop` | n/a (no proof) |

**Tier (b) is not a word witness.** `PortSystem` (`[BP140]`) is an abstract integer model of port
counts; it produces no `Nat → Bool` word, and the module says so in as many words (`[B145]`:148–152,
"**This is a `PortSystem`, not a `Nat → Bool` word**"). Note the strictest reading available from the
axiom column: **the only axiom-free content in `[B145]` is tier (b), the tier that is not a word** —
so "2 axiom-free theorems" here is a fact about record arithmetic, and carries **no** word-level weight.
(The brief's `P = 24` is the `PortSystem`'s own `P` field, which is *not* a `ConsistentWord` period; do
not put it on the same axis as `P = 104`.)

### 3.4 The gate record

`[GB145]`, verbatim:

```
=== B145EvenMidpointLayerBalanceReduction (scratch-codex/persist-bprime) ===
md5_before=9c0d1c106b0defaaa6723da9b6c3b4e8 md5_after=9c0d1c106b0defaaa6723da9b6c3b4e8 stable=yes
EXIT=0 wall=15s lines=200
errors=0 memcap=0
forbidden_source=2
```

followed by **7** emitted results: 2 × `[propext, Quot.sound]` (the two reduction theorems, i.e.
`Classical.choice`-free), 3 × `[propext, Classical.choice, Quot.sound]` (the three word-tier facts),
and **2 × "does not depend on any axioms"** (the two `PortSystem` facts). The commands are
`[B145]`:194–200. Measured here: command-position count = **7**, textual `grep -c '#print axioms'` =
**8** — this file *does* reproduce V6 §3.3 F1's +1 defect, the extra hit being the docstring line
`[B145]`:55. Quote **7**. `forbidden_source=2` is the same prose artefact as §2.4(d) (`[B145]`:52–53).
`wall=15s` is a measurement, not a property (V6 §3.3 F2).

### 3.5 Scope — one point, stated three times because it is the easiest thing in this file to overstate

1. The refutation is at **`(m, P) = (2, 104)`**, on **one** word (`stdHighwaySE`, and by rotation its
   104 rotations — but §3.3(a) does not quantify over them).
2. **The class stays open.** `b145_midpoint_word_open` (`[B145]`:185) is an open `Prop`; `[CENS]` §5
   finds 0 even-midpoint words among the certified rotations; `[CENS]` §3 finds no consistent word for
   any `P ≤ 26`, hence — with the kernel lemma `ConsistentWord.even` — none below `P = 28`. Nothing here
   proves or refutes "every consistent even-`m` diagonal word is off the midpoint".
3. **The correct sentence is**: *"at least one consistent even-`m` diagonal highway word is off the
   midpoint"*. The incorrect sentence, which must not appear in any draft, is *"the midpoint class is
   refuted"*.

---

## 4. The census floor, graded exactly as it was graded in round 24

`[CENS]` is a computation, not a theorem. This section reproduces its numbers and its trust boundary
without upgrading either.

### 4.1 The numbers

| fact | value | source |
| :--- | :--- | :--- |
| periods scanned exhaustively | `P = 6 … 26` | `[CENS]` §3 |
| words decided | **134,217,664** | `[CENS]` §3 `Σ` row (arithmetic: `Σ 2^P`, `P = 6…26`) |
| geometric candidates | 44,277,924 | `[CENS]` §3 |
| consistent words found | **0** | `[CENS]` §3 |
| `P = 2` (4 words) / `P = 4` (16 words) | 0 / 0 consistent | `[CENS]` §3, closing paragraph |
| `P = 0` | fails `wordDrift ≠ (0,0)` outright | `[CENS]` §3, closing paragraph |
| wall clock, whole table | 414 s (4 vCPU) | `[CENS]` §3 |
| self-tests before any number printed | 153 / 153 PASS | `[CENS]` §2 |

**Consequence, as drawn by `[C]`:** there is **no `ConsistentWord P w` for any `P ≤ 26`**; with
`ConsistentWord.even` (`P % 2 = 0`, kernel) the campaign's long-standing `P ≥ 21` becomes **`P ≥ 27`,
i.e. `P ≥ 28`**. Therefore every `¬ ∃ w, EvenMidpointWord m P w` at `P ≤ 26` is **vacuously true**,
whatever `m` is. `[C]`'s sentence: *"no `ConsistentWord P w` for any `P ≤ 26` … `P ≥ 21` becomes
`P ≥ 27`, i.e. `P ≥ 28`"*.

### 4.2 The trust boundary — three distinct rows, do not collapse them

| row | what it is | status |
| :--- | :--- | :--- |
| the `2^P → ∀ w : Nat → Bool` step | `checkNoWords` (`[ENUM]`:16) + `checkNoWords_sound` (`[ENUM]`:19) + `checkConsistentWord_iff` (`PeriodicWordCore.lean`:79) | **kernel lemma** — the reduction from "all functions" to `2^P` masks is *proved*, not assumed |
| the per-word decisions | 134,217,664 evaluations of a Python mirror of `checkConsistentWord` | **exhaustive computation outside the kernel** — no word sampled, every mask decided, mirror validated by 153 self-tests (exhaustive vs. the literal checker at `P ≤ 14`) |
| "0 consistent words for `P ≤ 26`" **as a theorem** | would need a kernel `decide` over `2^P` | **not a theorem, and not currently reachable**: see §4.3 |

`[CENS]` §7 states this in one sentence, and V7 endorses it verbatim: *"a finite, reproducible
computation, not a `theorem` in the tree, and it must not be cited as one."* `[C]`'s grading of the same
fact is quoted in §4.3 and is the wording a paper should carry.

**In flight, not counted:** the round-25 dispatch (`[C]`, round-25 table, lane P1) commissions
`persist-b/S87PrunedEnvelopeKernelNoWords.lean` to "upgrade the `P ≤ 26` census **from evidence to
theorem** via a proved pruning-soundness lemma + `decide` over ~10³ survivors". A dispatch is not a
theorem and no such module exists at the time of writing. §4 keeps the census at computation grade
until a gate log says otherwise.

### 4.3 What a kernel `decide` over the same statement would cost

`[C]`'s sentence, quoted: *"A kernel `decide` of the full `P = 18` range would need 1366 blocks of
width 192 — see P2's measured limit — so this is **not a theorem**."*

Two independent supports, both measured, neither a proof:

- **The width ladder** (`[S86]`:41–47, "MEASURED MEMORY LIMIT (empirical, `-M1536`)"):
  `checkBlock 18 lo hi = true` via `decide +kernel` — width **512**: OOM (the source's own word:
  "universally"); width **256**: OK
  for empty blocks and 12 of the 14 populated blocks, OOM on the two hardest survivor blocks
  (`0x0285b`, `0x0b0d2`); width **192**: OK for those two. Largest uniformly-safe width measured:
  **192**.
- **The arithmetic**: `2^18 / 192 = 1365.33…`, so **≥ 1366** blocks (this file's arithmetic, on
  `[S86]`'s measured width and `2^18`).
- **The missing assembler** (`[C]`, round-24 P2 section): `s86_block_sound` (`[S86]`:102) requires
  `∀ lo hi, hi ≤ 2^P → checkBlock P lo hi = true` — *all* blocks at once, including `[0, 2^P)` — and
  there is **no composition lemma** (`checkBlock lo mid ∧ checkBlock mid hi → checkBlock lo hi` is
  absent). Measured here: the block-instance theorems at `[S86]`:138–198 are **16** statements of the
  form `checkBlock 18 … = true` (`s86_block_first`, `s86_block_last`, and 14 `s86_block_k…`), plus the
  soundness theorem itself; `grep` for `append`/`union`/a `∧`-conjunction of two `checkBlock`s in
  `[S86]` returns nothing. `[C]`'s sentence puts the count at 15, one below the 16 instance theorems
  measured here — the discrepancy does not touch the conclusion. `[C]`: *"The block certificate is a
  definitional trick, not a decomposition."*

`[S86]`'s own header states the alternative count for a full certificate — "1024 blocks of width 256" —
and marks it **open**. Either count leaves the same verdict: **open**.

### 4.4 The census retroactively vacuates `[S83E]`'s only kernel cell

Round 23's record called `S83SpanSixEmptyEnvelope` the envelope's kernel result: 16 BP141 survivors at
`m = 1, P = 18`, none consistent, "the cell is arithmetically populated and word-theoretically empty".
`[C]` states that this inference does not survive the census, and V7 records the finding as the
campaign's own:

- `s83_witness_all_not_consistent` (`[S83E]`:288–290) has the statement
  `candidateWitnessMasks18.all (fun c => checkConsistentWord 18 (witnessWord c) = false) = true`.
- `Candidate` (`[S83E]`:97–99) is `spanEqSix P w && gapThreeEq P w && decide (enGateTotal P w = 2) &&
  decide (wsGateTotal P w = 2)` — a **shape** predicate that **does not mention consistency**.
- At `P = 18` the census is 262,144 words / 131,072 candidates / **0** consistent (`[CENS]` §3), so
  the scanned statement holds **for every one of the `2^18` words**, independent of `Candidate`.

Hence `s83_witness_all_not_consistent` cannot distinguish *"the span-six envelope is empty"* from
*"`P = 18` admits no consistent word whatsoever"*, and `[C]` draws the consequence: *"Front B's
empty-envelope evidence base is currently **empty** of non-vacuous cells. `checkCandidateEmpty_sound`
is a valid reduction; it has **no** inhabited instance in the tree."* Note the direction of this
finding: it **weakens** a previously quoted Front B result. It does **not** weaken §3's refutation,
whose hypothesis is inhabited by `[TD]`:1691.

**The standing rule it produces** (`[C]`, quoted): *"before quoting any `¬ ∃` or `¬ P` as evidence, the
gate must exhibit an inhabited instance of the negated hypothesis — or state explicitly that none
exists."* Applied in this file: §2's gap theorems carry the caveat of §2.2 because their hypothesis is
*not* known to be inhabited at `P = 4`; §3's refutation passes because its hypothesis is inhabited at
`P = 104`.

---

## 5. What a reader must NOT conclude

**(a) Do not read §2 as "period 4 is impossible, proved".** What is proved is
`¬ LayerTablePeriod 4 m` for every `m > 0`: no *consistent* period-4 word with **diagonal** drift
`(m,−m)`. Nothing is said about non-diagonal drifts, about period 4 in general, or about any `P > 6`.
And per §2.2, the statement is *also* obtainable (at computation grade) from the census — the
contribution is the derivation.

**(b) Do not read §2's route as stronger than the enumeration the same file ships.**
`s85_period_six_no_word` (`[S85]`:210) is `∀ w, ¬ ConsistentWord 6 w` — strictly stronger than
`s85_period_six_impossible`, and it is in the same module. Cite the stronger one for the `P = 6` fact.

**(c) Do not cite `s85_period_ge_six_witness` by name.** Cite **`s85_period_104_witness`** and say what
it is: `LayerTablePeriod 104 2` at the certified `stdHighwaySE`. The `6 ≤ 104` conjunct is closed
arithmetic (§2.4(a)).

**(d) Do not count `s85_period_ne_four_range` / `s85_range_certificate` as coverage.** They are a
corollary and a re-check of §2's general theorem on `3 ≤ m ≤ 9` (§2.3).

**(e) Do not read §3 as "the midpoint class is refuted".** One word, one `(m, P) = (2, 104)` point,
three substantive conjuncts. The class as a whole is `b145_midpoint_word_open` (`[B145]`:185) — open.

**(f) Do not let the port system stand in for a word.** `BP140.midpointSystem` (`[BP140]`:567) is a
`PortSystem` record with `P := 24, k := 2, m := 2, N := 5`; it is valid with slack `0`, and it is
**not** a `Nat → Bool` word, so it cannot discharge (c) in §3.3. Its `P := 24` is a field of an integer
model, not a consistent-word period.

**(g) Do not upgrade the census.** 134,217,664 words decided **outside the kernel**; the `2^P → ∀ w`
step is kernel; the whole statement is **not** a theorem; `P ≥ 28` is a floor for *this* evidence class,
and nothing above `P = 26` is examined (`[CENS]` §6 item 3).

**(h) Do not quote `s83_witness_all_not_consistent` as an envelope result.** Per §4.4 it is true for
the wrong reason, and `[S83E]`'s empty-envelope evidence base has **no** non-vacuous cell.

**(i) Do not fold any of this into the canonical aggregate.** `280` + `200` lines, `12` + `7` printed
targets, `3 + 1` and `2` axiom-free declarations are all **outside** `v2.4 = 343 / 224,231 / 9,121 /
2,060`, which stays canonical and unchanged.

**(j) Do not quote wall time or `forbidden_source` as module properties** (§2.4(d), §2.5, §3.4).

---

## 6. Explicit UNVERIFIED list — do not quote these as established

1. **The literal values `lE = lN = 11` for `stdHighwaySE`.** They come from `[B145]`:112's docstring (and the header at `:28`)
   and `[C]`'s P3 sentence. The *kernel* fact is the `decide` in `b145_stdHighway_not_layer_balanced`
   (`[B145]`:128–131); the numbers are the author's annotation of it. I did not re-evaluate the word.
2. **That `diagDrift m = (m, −m)` definitionally.** Supported by `[B145]`:145–146 (`simpa [diagDrift]`
   of a `(2,−2)` drift) and `[S85]`:220–223; I did not read the `def`.
3. **`[C]`'s attribution of the round-24 gate as "Lead gate"** and which `lean` binary ran it: `[GS85]`
   and `[GB145]` carry no command line. `[GATE]` is the runner that *writes* these summaries, and it
   pins `/usr/local/bin/lean`; the binding of `[GATE]` to those two records is by field format, not by
   a recorded invocation.
4. **The provenance of `wall=1s` / `wall=15s`** as single measurements of a 2-slot `flock` queue (V6 §3.3
   F2). Nothing in this file depends on them.
5. **Whether `s85_period_law_open`'s attainment law is approachable at all.** V7 states it as open
   (`[S85]`:259) and adds no evidence; V6 §4 item 2 (span-6 emptiness, envelope-bounded absence) is the
   nearest thing and is itself explicitly not a theorem.
6. **Any claim about `P = 28` and above.** `[CENS]` §6 item 3: "`P = 28` and every larger even period
   are unexamined"; the ≈19 min estimate there is a projection.
7. **Authorship/attribution of the two modules and the census** beyond "round-24 lanes P1/P3/F10" as
   recorded in `[C]`'s round-24 gate sections.

---

## 7. Delta to V6 §4's open list — nothing closes, two entries narrow

| V6 §4 item | status after V7 |
| :--- | :--- |
| 1. the midpoint class, `slack = 0`, `EvenMidpointWordOpen` | **still open.** V7 adds a **word-level refutation at `(m, P) = (2, 104)`** (§3) and a structural reduction (§3.1). It adds no existence result: `b145_midpoint_word_open` (`[B145]`:185) is open, and the certified rotations put 25 words in the `m = 2` class with **0** on the midpoint (`[CENS]` §5) |
| 2. span-6 emptiness | **still open, and its only kernel cell is now vacuous** (§4.4). `[S83E]`'s `s83_witness_all_not_consistent` cannot be quoted as envelope evidence |
| 3. Front A at `n ≥ 194` | unchanged, not touched by this lane |
| 4. Front D, the 16th family | unchanged; note the round-25 dispatch table (`[C]`) lists family 17 extensions, and a dispatch is not a theorem |
| 5. Daytona CaDiCaL version missing | unchanged; see the companion digest, which also states that the archive holds **no** LRAT/LPR object |
| 6. disjointness of the `q = 4` / `q = 5` objects | unchanged |
| 7. family 14 is Class-B (`-M1875` only) | unchanged |
| 8. `Structural91/92/94` audit status | unchanged |

**New open item introduced by this round's reading (not a result, a to-do):** the campaign has no
single module that states the *conjunction* the paper will need — "no layer table of period `P` for
every `P < 28`" — as one kernel statement; the census is the only thing covering that range and it is
computation (§4). Until P1's `S87` lane ships a gate log, a paper sentence covering `P ≤ 26` must be
written as a computed census (§4.2), not as `theorem`.

---

*End of delta v7. Delta draft only: nothing submitted, nothing archived, nothing released.*

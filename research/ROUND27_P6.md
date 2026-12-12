# ROUND 27 — Lane P6 report

**Lane:** P6 (Front B′, port-voltage tier REDIRECTED to `pvUpTo`)
**Mission:** word-level descent for `pvUpTo` (the saturating active-port count of B144).

---

## 1. Deliverables & gate

| Field | Value |
| :--- | :--- |
| File | `scratch-codex/persist-bprime/B149PvUpToWordDescent.lean` |
| md5 before | `5a54e85c7395fa91d330aeaa227f3158` |
| md5 after | `5a54e85c7395fa91d330aeaa227f3158` |
| md5 before == after | **YES** |
| Lines | 178 |
| Wall time | ~3.9 s |
| Gate EXIT | **0** |
| Error lines | **0** |
| `#print axioms` printed / total theorems | **8 / 8** |
| `sorry` / `axiom` / `native_decide` / `Lean.ofReduceBool` | **0 / 0 / 0 / 0** |

Gate command (run from `scratch-codex/persist-bprime`, one `lean` at a time):

```bash
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
md5sum B149PvUpToWordDescent.lean
/usr/local/bin/lean -M1536 -DwarningAsError=true -o B149PvUpToWordDescent.olean B149PvUpToWordDescent.lean
md5sum B149PvUpToWordDescent.lean
```

---

## 2. What was proved (summary)

The charter offered two admissible outcomes for a word-level statement about
`pvUpTo`: (a) a genuine descent (`pvUpTo w (N+1) < pvUpTo w N`), or (b) the
impossibility of such a descent, witnessed by a concrete word staying at its
maximum. Because `pvUpTo` is **monotone** (`pvUpTo_mono` of B144) and bounded
by `4` (`pvUpTo_le_four` of B144), outcome (a) is **empty**, and this lane
proves outcome (b) as a theorem:

- **`b149_pvUpTo_no_strict_descent`** — `∀ (w : Nat → Bool) (N : Nat),
  ¬ (pvUpTo w (N+1) < pvUpTo w N)`. The word-level descent impossibility.
- **`b149_pvUpTo_ceiling_absorbing`** / **`_le`** — once `pvUpTo w N = 4`, it
  stays `4` (`pvUpTo w (N+1) = 4`, and `pvUpTo w M = 4` for all `M ≥ N`). The
  positive form: no word can ever descend off the ceiling.
- **`b149_stdHighway_saturates_at_four`** — the concrete certified word
  `TwoCellDiagonal.stdHighwaySE` saturates at `4` for every `N ≥ 7`, re-derived
  from the NEW general ceiling lemma + the B144 `decide` leaf
  `pvUpTo stdHighwaySE 7 = 4`.
- **`b149_stdHighway_rises`** — non-vacuity: on that same word `pvUpTo`
  strictly *rises* `0 → 1` (horizons `0/1`) and `3 → 4` (horizons `6/7`), so
  the descent direction is ruled out against a live, non-constant background.
- **`b149_saturation_nonvacuous`** / **`b149_long_saturation_nonvacuous`** —
  explicit `∃` witnesses: a word attaining `4`, and a long saturated interval
  `[7, 104]` (`7 < 104`, both at `4`).
- **`b149_word_descent_master`** — the bundled master statement.

---

## 3. Per-theorem axiom audit (all `#print axioms` output reproduced)

Allowed set: `{propext, Classical.choice, Quot.sound}`. Every theorem is inside it.

| # | Theorem | Axioms |
| :--- | :--- | :--- |
| 1 | `b149_pvUpTo_no_strict_descent` | `propext`, `Quot.sound` |
| 2 | `b149_pvUpTo_ceiling_absorbing` | `propext`, `Quot.sound` |
| 3 | `b149_pvUpTo_ceiling_absorbing_le` | `propext`, `Quot.sound` |
| 4 | `b149_stdHighway_saturates_at_four` | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `b149_stdHighway_rises` | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `b149_saturation_nonvacuous` | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `b149_long_saturation_nonvacuous` | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `b149_word_descent_master` | `propext`, `Classical.choice`, `Quot.sound` |

No `def X : Prop := …` obligations were introduced (all eight items are
`theorem`s with proofs), so the obligation count is **0**.

---

## 4. Unconditional vs conditional split

- **Unconditional (universal, no premises): 1** — `b149_pvUpTo_no_strict_descent`
  (`∀ w N`, the headline descent impossibility).
- **Conditional (honest premises, word-level): 2** —
  `b149_pvUpTo_ceiling_absorbing` and `b149_pvUpTo_ceiling_absorbing_le`, both
  conditional on the word already having reached the ceiling `4`. The premise is
  exactly the "once at the maximum" trigger; it is not a parity/residue
  hypothesis.
- **Concrete-word / closed facts (no universal word quantifier): 5** —
  `b149_stdHighway_saturates_at_four` (range guard `7 ≤ N`),
  `b149_stdHighway_rises`, `b149_saturation_nonvacuous`,
  `b149_long_saturation_nonvacuous`, `b149_word_descent_master`.

---

## 5. Non-vacuity witnesses

- **Rising witness (closed numerals, `decide`):** `pvUpTo stdHighwaySE 0 = 0`,
  `= 1` at horizon `1`, `= 3` at horizon `6`, `= 4` at horizon `7`. The count
  genuinely moves, and only upward, so `b149_pvUpTo_no_strict_descent` rules out
  a *live* direction rather than a constant function.
- **Saturation witness (closed numerals):** `stdHighwaySE` at horizons `7` and
  `104` both have `pvUpTo = 4`, with `7 < 104` (interval length 98 horizons
  inclusive), witnessed explicitly — not hypothesised.
- **Universal-instance witness:** the certified word `TwoCellDiagonal.stdHighwaySE`
  (drift `(2,-2)`, consistent at period `104`) is the inhabited `Nat → Bool`
  object attaining the `∀ w N` claim.

---

## 6. Open statements preserved (not restated as done)

- `B146.b146_full_lower_bound_open` — **still open** (not proved, not refuted
  here).
- `B148.b148_wrapping_run_word_open` — **still open** (not proved, not refuted
  here).

This lane adds the `pvUpTo` word-level descent impossibility; it does **not**
touch the `turnVoltageUpTo` signed-voltage descent tier of B148 nor the
`tailVoltageSlack` lower bound of B146.

---

## 7. Quotable sentence

> For every word `w` and every horizon `N`, the saturating active-port count
> cannot strictly decrease — `¬ (pvUpTo w (N+1) < pvUpTo w N)` — and once it
> reaches its ceiling `4` it stays there forever; the certified word
> `TwoCellDiagonal.stdHighwaySE` saturates at `4` from horizon `7` onward,
> so the only admissible `pvUpTo` "descent" is the flat tail at maximum.

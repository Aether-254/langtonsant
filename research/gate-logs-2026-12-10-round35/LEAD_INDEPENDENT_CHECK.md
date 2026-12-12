# Round-35 Lead independent checks (2026-12-10 13:5x +08:00)

Run by the Lead, not by any lane. These exist so that later rounds gate lane
output against a *second* implementation rather than against the lane's prose.

## 1. `a296_cutFreeCountingObligation` — the refutation's explicit witness

Obligation, read verbatim from `scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean:247`:

```
def a296_cutFreeCountingObligation : Prop :=
  ∃ (a b : Nat), b > 0 ∧ a < 2 * b ∧
    ∀ (n L : Nat), (a296_cutFreeList n L).length * b ^ L ≤ a ^ L
```

The proposed witness horizon is **`L = max 8 (2*b)`**, justified in Nat only:

- `a < 2b` gives `a ≤ 2b−1 =: d`, `c := 2b = d+1`;
- `c^L ≥ d^L + L·d^(L−1)` for `L ≥ 1`;
- at `L = 2b = d+1`: `43L = 43(d+1) > 21d`, so `43·c^L > 64·d^L ≥ 64·a^L`;
- halve twice: `172·c^L > 256·a^L`, and `172·2^(L−8)·b^L = 172·c^L/256 > a^L`.

Numerically checked by the Lead with `fractions` for **every** `1 ≤ b ≤ 199`,
`1 ≤ a < 2b`, at `L = max(8, 2b)`: **0 failures**. Sharpness:
`a = 2b` (i.e. `C = 2`) never breaks for `b ≤ 29`, `8 ≤ L ≤ 24` —
consistent with `172·2^(L−8) ≤ 2^L ⟺ 172 ≤ 256`.

Selected rows (first `L` at which `|cutFree 5 L|·b^L > a^L` first holds):

| a/b | a/(2b) | first break `L` | `L = 2b` |
| :-- | -: | -: | -: |
| 1/1 | 0.500 | 8 | (2, below window) |
| 3/2 | 0.750 | 8 | (4, below window) |
| 5/3 | 0.833 | 8 | (6, below window) |
| 7/4 | 0.875 | 8 | 8 |
| 19/10 | 0.950 | 8 | 20 |
| 39/20 | 0.975 | 16 | 40 |
| 99/50 | 0.990 | 40 | 100 |

So a `C < 2` law cannot hold for *any* rational `C < 2`, which is exactly
`¬ a296_cutFreeCountingObligation`. The threshold is `43/64`, not `1`.

## 2. The 8-bit window is minimal — checked on all words, `L = 8..14`

Reused my own transport re-implementation (`a304_transport_reuse.py`,
`a296_evOd` / `toBlock` / `prefBlock` / `MatchAt` / `cutFreeBelowDec`), the same
one that reproduced all eleven A302/A303/A304 rows.

- **Window lemma:** `cutFree 5 w ⇔ cutFree 5 (w.take 8)` holds for **every** word
  of length `L = 8..14`. True, no exception.
- **7 bits is NOT enough:** at `L = 8` there are **40** word pairs agreeing on
  the first 7 bits and differing in cut-freeness. Explicit minimal witnesses:

  | w1 | cut-free w1 | w2 | cut-free w2 | agree on first 7 |
  | :-- | :-: | :-- | :-: | :-: |
  | `11100000` | **true** | `11100001` | **false** | yes |
  | `11110000` | **false** | `11110001` | **true** | yes |

  Both directions occur, so the witness pair is not an artefact of choosing one
  side. Width 8 is therefore sharp, which is what `A307` (round-35 P2) must
  kernel-prove.
- **Closed form re-checked by raw enumeration:** `|cutFree 5 L| = 172·2^(L−8)`
  for `L = 8..18` — all eleven rows MATCH (`172, 344, 688, 1376, 2752, 5504,
  11008, 22016, 44032, 88064, 176128`). `L = 19, 20` were not raw-enumerated
  here (cost only); they follow from the window lemma, and that is stated as a
  derivation, not as a measurement.

## 3. Entry state, measured

- `find . -name '*.lean' -newermt '2026-12-10 13:22'` → only
  `scratch-codex/persist-a-width/A304bCutFreeTransferMatrix.lean`, which is the
  module round 34 gated last. **Nothing unaudited on disk.**
- No live `lean` process at 13:49 (one orphaned `bash` waiting on a
  never-started `lean -M4096` from a *lane-side* probe; `/tmp/compile_m4.txt` is
  empty, so nothing was compiled above the `-M1536` gate). Recorded, not killed
  mid-flight, and it holds no Lean slot.
- Load `0.58 / 0.28 / 0.35`.

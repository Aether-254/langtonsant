# `Cert1`: First Pure-Kernel Lean 4 `AntSurgery.Certified 1` Certificate

Instantiates `AntSurgery.Certified 1` from [`nasqret/langton/few-squares/lean`](https://github.com/nasqret/langton/tree/main/few-squares/lean) (`AntSurgery/Sheets.lean`) in pure Lean 4 kernel (zero `sorry`, zero `native_decide`, zero custom axioms).

## Main Theorems (`Cert1/Cert1/Certified1.lean`)

- `Cert1.cert1 : AntSurgery.Certified 1 Cert1.certTree`
- `Cert1.all_one_square_highway (S : List Square) (h : S.length ≤ 1) : Highway (start S)`

## Structure

- **1,693 nodes** in `certTree`:
  - 1 root node (`[]`, `rootFinish = ⟨10137, 56, 3⟩`)
  - 1,670 near single-square `.walk` nodes (sharded across `Walks00.lean` .. `Walks31.lean`, including a 2-half `Grid.far_walk` split for the longest 106,368-step walk `e7 = (7, 7)`)
  - 22 infinite-ray `.reasons` nodes (`Rays0.lean` .. `Rays3.lean`), all settled via `CleanFacts` on zone `[26, 30]` along `(-1, -1)` (including the 73,592-step boomerang ray `q = (-53, -34)`) using an O(N) 106-step sliding-window bitboard checker (`Cert1.zoneLoop`)
- **22,268,476** total Langton's ant steps checked by the Lean 4 kernel.
- Verified with Lean `v4.36.0` (`-DwarningAsError=true` on `Certified1.lean`):
  ```
  'Cert1.cert1' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Cert1.all_one_square_highway' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## Reproducing

Clone `nasqret/langton` (sparse `few-squares`) into `upstream/` so `Cert1/lakefile.toml`'s `path = "../upstream/few-squares/lean"` resolves, build `AntSurgery`, `Cert1.Common`, `Cert1.RootVisits`, `Cert1.Rays0..3`, `Cert1.Walks00..31` (with bounded concurrency / `-M3072`), and finally `Cert1.Certified1`.

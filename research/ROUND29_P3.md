LANE=P3 FILE=S102BotOccupiedArcWordDecision.lean

# ROUND 29 — Lane P3: `BotOccupied` is an arc-multiplicity (word) predicate

## Verdict

Option **(A) POSITIVE is closed**.  `BotOccupied` has **left the trajectory
vocabulary** (round 28's answer was NO; this round the answer is YES).

## Deliverable status

- **File**: `scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean` (one new file, not renamed, no other `.lean` edited).
- **md5**: `e82d1d1272e061ab022bb0f8ff22ea10`.
- **Gate**: `EXIT=0`, 0 errors, 0 warnings, `-M1536 -DwarningAsError=true`.
- **Wall**: ~1.04 s (all imported `.olean`s already built).
- **printed/total**: `12 / 12 = 1` (every theorem is public and has its own `#print axioms` row).
- **private theorem**: 0. **`sorry`/`axiom`/`native_decide`/`Lean.ofReduceBool`/`opaque`/`unsafe`/`implemented_by`**: 0.

## What is proved (pure Lean kernel)

A bit-indexed vocabulary with **no `wordPos`/`wordTrace`/`move`** in its definitions:

- `s102_dir` (arrival heading), `s102_outDir` (departure heading),
  `s102_layerAt` (scalar `layer = weight` profile as a `±1` running sum) —
  all structural recursion on the bit index.
- `s102_layerArc w i := (s102_layerAt w i, layerDelta (s102_outDir w i))`
  and `s102_arcMult P w := (List.range P).map (s102_layerArc w)` — the
  **arc-multiplicity record** (list of `(source layer, step sign)` arcs).
- `s102_botLayer` (min source layer read off the record) and
  `s102_botPhaseCount` (number of arcs whose source is on the bottom layer).
- `s102_decides m P w := s102_botPhaseCount P w = m`.

Bridge (the only place `wordPos` enters, in the *proof*, not the definition):

- `s102_layerAt_eq_layer_wordPos : s102_layerAt w i = layer (wordPos w i)` (induction via `layer_wordPos_succ`).

Structural lemmas (no `simp` on the ant):

- `s102_arcMult_eq_map` (`rfl`), `s102_botPhaseCount_eq_filter_length` (`rfl`),
  and the core list lemma `filter_map_length`.

Reproduction lemmas:

- `s102_botLayer_eq_botLayer : s102_botLayer P w = botLayer P w`.
- `s102_botPhaseCount_eq_layerPhases_length :
     s102_botPhaseCount P w = (S42.layerPhases P w (botLayer P w)).length`.

**★ The reduction** (three rewrites; conditional, hypotheses named):

    s102_decides_iff_botOccupied {m P w} (h : ConsistentWord P w) (hm : 0 < m)
      (hd : wordDrift P w = diagDrift m) :
      s102_decides m P w ↔ S42.BotOccupied m P w

## Inhabited witness (non-vacuity)

- `s102_stdHighway_botOccupied : S42.BotOccupied 2 104 stdHighwaySE`
  (via `S43` iff + `stdHighwaySE_botLayer = -1`, `stdHighwaySE_botPhases = [89, 103]`).
- `s102_stdHighway_decides : s102_decides 2 104 stdHighwaySE` (via the reduction).
- `s102_stdHighway_upDepartures : upDepartures 104 stdHighwaySE (botLayer …) = 2`
  (reused `S95.s95_seam_std_highway_attainment`).

## Axiom audit (12 `#print axioms` rows)

| count | axiom set |
| :--- | :--- |
| 4 | `does not depend on any axioms` (`s102_dir_eq_inDir`, `s102_outDir_eq_outDir`, `s102_arcMult_eq_map`, `s102_botPhaseCount_eq_filter_length`) |
| 1 | `[propext]` (`filter_map_length`) |
| 3 | `[propext, Quot.sound]` (`s102_layerAt_eq_layer_wordPos`, `s102_botLayer_eq_botLayer`, `s102_botPhaseCount_eq_layerPhases_length`) |
| 4 | `[propext, Classical.choice, Quot.sound]` (`s102_decides_iff_botOccupied`, `s102_stdHighway_botOccupied`, `s102_stdHighway_decides`, `s102_stdHighway_upDepartures`) |

`Classical.choice` is inherited from `S43.botOccupied_iff_botPhases_eq_m` (its
`classical` pigeonhole step).  No `sorryAx`, no custom `axiom`.

## What is NOT proved (honest ceiling)

1. The reduction is **CONDITIONAL** on `ConsistentWord P w`, `0 < m`, and
   `wordDrift P w = diagDrift m`.  None of these is smuggled into the LHS;
   they are named in the theorem statement.
2. This file proves `BotOccupied` is *decidable from arc multiplicities*; it
   does **not** prove that `BotOccupied` holds (or fails) on arbitrary
   consistent diagonal words.  Its truth value remains the campaign's named
   open degree of freedom.
3. The "arc" is the **1-dimensional layer arc** `(source layer, step sign)`,
   not the full 2D directed cell-arc; the 2D position trace is never needed
   to *state* `BotOccupied`, but the equivalence is transported through
   `s102_layerAt_eq_layer_wordPos`.

## Exact command

```
cd /root/langtonsant && LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" /usr/local/bin/lean -M1536 -DwarningAsError=true scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean
```

`EXIT=0`, wall ~1.04 s.

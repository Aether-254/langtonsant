# Standard highway: least eventual enclosure-signal period exactly 104

Import `RecordCanonical`; namespace `LangtonsAnt.FinitePassage.Span`.
Under Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` with an absolute
search path containing `RecordPrimitive`, `BlankHighway`, and their
dependencies.

Assume `StandardHighwayFrom s T v`. From some later time onward the
record bit on departure tick t is one exactly when

    (t−T) mod 104 ∈ {4, 37, 47, 94}.

That bit means the **arrival** at t+1 enlarges the historical head
enclosure, with any fixed finite initial boundaries. No information
about the direction or the axis is needed. The cyclic gaps are
33, 10, 47, 14. The two ones at separation 33 identify phase 4
uniquely (`standard_marker`). Consequently q is an eventual bit period
iff 104 divides q, including for the blank run and the explicit
23-cell seed (`blank_record_period`, `seed_record_period`).

## Audit outline

1. `Stencil.bits` identifies a compact 104-bit literal with the
   certified colors by checking the literal against `highwaySeed`
   via `checkTrace` and using its existing proven reads.
2. `Stencil.checked` follows two copies with an initially point-sized
   box, for each of the four possible headings. It verifies the two
   displacement magnitudes and the exact local record offsets.
3. `Stencil.tracking` proves the actual historical enclosure contains
   this translated local box. Earlier history can remove marks from
   the second block but cannot create new ones. Thus `standard_sublist`
   holds from the second aligned block on, even before saturation.
4. Eventual exact record mass is four per 104 ticks, so the sublist
   is eventually an equality. The phase-4 marker proves primitivity.

All three finite checks are kernel decisions. The result is about a
known standard read word, not a claim that every trajectory finds it.

# The 35-step record-front bound

Kernel-checked with Lean 4.36.0, single-threaded. The four Lean modules
depend only on the previously supplied `RecordThirty`, `UnitDiagonal`,
`TwoCellAxial`, and their transitive dependencies. For an independent
check, run `bash check.sh /path/to/checkout-with-RecordThirty`. Targeted
builds only. The longest declaration is `Gated.thirtyFive` (~7 minutes
on the original machine). The axiom audit covers all 33 named theorems.

## Conclusions

* Global, any finite-support initial board: there is C such that for
  every time n, `35‖pos(n)‖₁ ≤ 2n+C`. From an initially white half-plane
  x+y>B with the start at or below B, `35(x(n)+y(n)−B−10) ≤ 2n`.
* Any translating tail from finite support or any consistent word:
  `35‖v‖₁ ≤ 2P`. For diagonal magnitude m this means `35m ≤ P`.
* Any odd diagonal magnitude requires P≥106: m=1 is already impossible
  by the unit-diagonal theorem, and P is even. In particular m=3 at
  90,94,98,102 is excluded, without assuming minimality or strip width.
* Any positive P≤105 has ‖v‖₁≤4. With the diagonal assumption only
  (±2,±2) remains. Below 70, only two-cell axial drift and P≡4 (mod 8)
  remain, with P≥36.
* At P=104 only diagonal (±2,±2) and the four-cell axial vectors
  (±4,0),(0,±4) survive. This is not existence of the axial case, a
  classification of the read word, or eventual capture.

## Verification strategy

The record-start and strong-induction methods are as for
`RecordThirty`, now with a 35-step amortized deadline and integer
arithmetic at twice the time scale. At the advancing front, unknown
colors branch on their first read. An auxiliary half-plane re-entry
bound eliminates repeated searches below one common upper board:
for each possible re-entry among 45 positions, a separate check with
the shortcut **disabled** proves that at least 14 further steps are
needed to reach level 4. The invariant fixes the return heading, and
the absence of earlier upper visits fixes only the board on and above
level 0. The lower colors are still unrestricted.

The partition in `RecordGateTree.lean` reduces kernel memory overhead.
Each split proves both colors; all leaves run the checker by
`decide +kernel`. Regenerate with `python3 gen_gate.py > RecordGateTree.lean`.
The generator is not part of the trust base and is not required for
checking. As a sanity check it reports 918,881 visited nodes, 7,501
shortcut uses and 908 leaves.

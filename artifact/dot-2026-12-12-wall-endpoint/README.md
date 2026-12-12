# No genuinely tilted tube at normalized width fourteen

For finite-support orbits eventually confined to B ≤ a·x + b·y ≤ B + W,
take positive unequal integers a,b, d = max(a,b), e = min(a,b),
c = d−e and g = gcd(2d,c). The certified inequalities are:

* a < b: 14d ≤ W + 11c + g, in particular W ≥ 14e + 2c;
* a > b: 14d ≤ W + 10c + g, in particular W ≥ 14e + 3c.

Thus W ≤ 14 min(a,b) forces a = b. In particular choosing *any*
quarter-turn and a positive normal at normalized width 14 is equivalent
to ordinary diagonal span 14 in some quarter-turn frame. This does not
classify the remaining diagonal case. The two finite search families in
the highway reduction now begin at 15 for unequal slopes and 14 for
the diagonal.

## Endpoint versus peak

The earlier dictionaries are reused without changing or enumerating
their rows. The key fact needed of a wall-ending excursion is where
the *first wall hit* is, not the greatest advance of every intermediate
step. West returns and recurring seeds already have exact semantics.

`WallCheck` checks just this obligation, over the packed row indices.
Dictionary entry zero is proved empty; all other entries are tested
even if redundant. The paired replay may ignore seed stops entirely:
a genuine seed is already handled separately. `WallScene` and
`WallSound` prove the guarded wall impossibility for both colour
conventions. The auxiliary kernel checks bound walls by X+8 on the
white side and X+7 on the reflected side. `WallWhite` and `WallBlack`
therefore need no unconditional height bound beyond those columns.
`WallGeometry` trims the two parity rims within one extra column on
each side; `WallPrice` transfers the resulting costs to oblique tubes.

## Reproduction

Use Lean 4.36.0 and Python 3.10+. Give a colon-separated absolute
LEAN_PATH containing the preceding `MirrorCertified`, its generated
`MirrorDictData` and `MirrorDictFinal`, the original `RosterDictData`
and all transitive dependencies (including `ShortWindowCertified` and
`CertifiedWidthTwelve`). The output directory must be empty.

```sh
bash check.sh "$prior" /absolute/path/to/new-wall-build
```

The generator writes 461 east and 244 south proof modules, each covering
at most 256 rows and split into reductions of at most 32 rows. It emits
only proof structure, not a new model of any rows. All checks use
`decide +kernel`; all generated and handwritten source is independent
of any external truth assertion. Rebuilding is serial and retains logs,
object files and generated modules outside the source tree.

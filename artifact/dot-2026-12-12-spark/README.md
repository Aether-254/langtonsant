# Five visits per odd row, up to a bounded correction

Import `SparkCertified` for the all-diagonal estimates in
`LangtonsAnt.OddTransit.Spark`; import `SparkCrest` for both those and the
three-cell refinement in `LangtonsAnt.RankPorts.Vault`.

* `period_width`: any consistent periodic word with zero sum of drift
  coordinates satisfies **5 W ≤ P + 6**, for W the maximum minus the
  minimum of x+y over the word.  It also gives `price k W ≤ P`, the
  rounded version taking the maximum with 4W and using P ≡ 2k mod 4.
* `physical_width`, `difference`: for a translating tail from finite support
  where |vx| = |vy| > 0 the same estimates hold for the exact transverse
  span and for arbitrary pairs of phases from the stated tail start.
  The transverse coordinate is x+y for opposite signs, x-y for equal signs.
* `protected_flank`, `protected_pair`: among three consecutive strictly
  interior odd layers in the north-aligned word with k ≥ 2, if the two
  outer visit counts are both at most five, the middle count is at least
  five.  If both are at most four it is at least six.
* `spark_width`, `spark_physical`, `spark_difference`: in the three-cell
  case the two wall-prefix bounds give **5 W + 48 ≤ P** in addition to
  **4 W + 70 ≤ P**.  The interior estimate `Spark.splice` accepts any
  incidence function satisfying `Flint.Incidence`.

These are necessary conditions on words and tails, not assertions of
existence, least periods, or eventual translation for arbitrary seeds.

## Proof outline

The two through reads on an odd row are black. Their stable-rank white
predecessors complete four distinguished phases. A face is covered if
every visit touching it belongs to the four. Coverage ignores any extra
visits that point away from that face.

For an adjacent pair consisting of a covered face and a five-visit row,
at most one additional unmatched white can touch the seam. The two
ordered paths across it are checked by `SparkGraph` and `SparkProof`.
The finite check splits at the first white; for each orientation the
ordered subsets including the extra white have 1,370 choices of order
and split. It tests both alignment alternatives. Admissibility follows
from lane congruence, strict score order and the intervening black
between distinct same-lane whites. In particular the five-visit side
cannot send every white toward a covered neighbor.

Charge two units per actual visit and seek ten per interior odd row.
An uncovered face sends one unit to its neighbor, doubled if the row has
at least six visits and at least five departures toward that face. A
six can afford a double payment because entries and departures balance
at each face: the far face then has at most one departure and must be
covered. A five sends at most one and must receive at least one by the
mixed-seam obstruction. A four sends nothing and receives two: if one
neighboring face is covered the earlier open-end lemma forces at least
five departures from the other neighbor. These charges telescope. Each
wall together with its first inward odd row supplies at least twelve
units, including the charge sent into the interior.

## Replay

Lean 4.36.0, ordinary kernel reduction only. External imports:
`FlintCertified`, `FlintMass`, `FlintCrest`, `RecordPair` and their
dependencies. With their compiled modules on LEAN_PATH and this
toolchain on PATH run `bash check.sh --direct`. The script hashes the
source set, compiles in a fresh output directory, and checks every
public theorem's axiom report against the usual three axioms. No
external solver, generated table or trusted preflight is used.

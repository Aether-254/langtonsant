# Signed trail clock and period 104

* `TrailClock.lean` depends on the existing `PeriodicGrowthResidue`.
  For every consistent word let S be the signed checkerboard sum over
  odd translation classes and g their number. A heading
  correction gives
  `P + g + S + 2(v₁+v₂) ≡ 0 (mod 8)`. This determines the counts
  of each checkerboard sign modulo four, not only modulo two.
  For axial drift of length 2, 4 or 6, a transverse row has at most
  three odd classes of each sign. The known signed row residue 0 mod 4
  therefore forces exact balance, and S=0 globally.
* `Trail104.lean` combines the clock with `RecordThirtyFive` and the
  existing diagonal mixing theorem. Without a direction hypothesis,
  a 104-step translating tail from finite support has positive
  multiples of four classes of both signs. If g is not divisible by
  eight the drift is diagonal: an axial four-cell drift would force
  g divisible by eight. At standard growth 12 the counts are necessarily
  (4,8) or (8,4). A separate theorem accepts the difference in black
  board sizes over any full period in the tail instead of g.
  These are necessary conditions, not uniqueness of the word.
* Run `bash check.sh /path/to/checkout-with-RecordThirtyFive` with
  Lean 4.36.0. Both modules use only ordinary kernel proofs. The
  independent audit prints all named theorem dependencies.

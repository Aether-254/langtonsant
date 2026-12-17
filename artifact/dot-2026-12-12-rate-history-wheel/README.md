# Exactly 313 periodic limit words on a standard highway

Import `WheelStandard`, namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel`. Replay
with `bash check.sh PATH` supplying **TraceHidden**, **RecordCanonical**
and dependencies. No trajectory, graph or numerical table is evaluated.

`Member s w` concerns **ordered infinite Boolean streams**, not finite
spellings, necklaces or period witnesses. The stream w has some positive
period and every finite prefix occurs as an untagged record window of
one fixed trajectory s. The start and initial rectangle may change with
the prefix length. `Common` means one fixed observer gives the entire
stream at a single start. An arbitrary preperiod is not part of a
periodic stream in either classification.

**General form.** For any physical translation of positive period P,
`orbit` enumerates this language from the record suffix of any fixed
observer starting sufficiently late. Use zero and the P rotations of
the full suffix and its two parity slices. The list has 3P+1 entries,
possibly duplicates. Every periodic limit itself has period P
(`physical_period`), even if first presented with some other period.

**Standard form.** `standard_catalogue`, `common_periodic` and
`blank_catalogue` give the exact census for any standard highway,
in particular on the blank trajectory. `atlas` has no duplicates:

| Reference support modulo 104, before rotation | Count | Common? |
| :-- | --: | :-- |
| 4, 37, 47, 94 (full) | 104 | yes |
| 4, 94 (even slice) | 104 | no |
| 37, 47 (odd slice) | 104 | no |
| empty (silent) | 1 | no |

Every nonzero entry has **least period 104** (`periods`). The proof
uses unique ordered marker pairs at lags 33, 14 and 10 respectively.
The full family has both relative parities; the parity families are
disjoint since no odd-slice pair has lag 14. Thus the catalogue counts
all 313 distinct infinite words, not 313 different initial boards or
313 periods. The labels even/odd refer to reference phases *before*
rotation.

For finite-support standard trajectories `legal_catalogue` recovers
the very same 313 words when each finite-prefix witness must use a
legitimate observer and can be required arbitrarily late. Only the full
104 are actual periodic suffixes. No claim is made about other boards
which have not been shown to enter a standard highway.

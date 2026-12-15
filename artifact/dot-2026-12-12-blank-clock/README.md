# First highway clocks of the blank Langton ant

Import `BlankClock`. Namespace: `LangtonsAnt.Oblique.Clock`. Time zero
is the unmodified white board with the ant at (0,0), facing north.
The read at t and the heading at t are both **before** the next turn.

| Observation | First possible start | Exact positive periods |
| --- | ---: | --- |
| Translated position alone | 9976 | 104 k |
| Translated position and heading | 9977 | 104 k |
| Heading alone | 9977 | 104 k |
| Read or turn alone | 9977 | 104 k |

In each row k ranges over the positive integers, and any later start
also works. For positions the displacement is necessarily (−2k,−2k).
The formal statements also include the uninformative zero lag.

The *literal phase* of the repository's 104-letter standard word
starts later. `blank_standard_iff` proves that
`StandardHighwayFrom blank T w` holds exactly for

    w = (−2,−2)   and   T = 10000 + 104 k,  k ≥ 0.

Consequently 9977 is the first translating time, not the first
occurrence of that fixed phase. `blank_formula` identifies the
infinite suffix at 9977 as phase 81 of the standard word.
`blank_phases` also classifies equality of any two infinite read
suffixes, including offsets in the initial transient.

## Certificates and proof

`Landing1` and `Landing2` check the entire packed state at 4992
and 9976 respectively, including every board bit. These are full
endpoints of a chained computation, not hypothesized inputs.
The next 2104 reads are checked by the kernel. The first one (time
9976) is black; the other 2103 agree with the standard word, ending
immediately before the repository's independently established
`blank_standard` at 12080. The usual packing guards apply. Neither
the ant nor the proof uses wrapping or a boundary rule.

The read at 9976 differs from that at 10080. This mismatch excludes
**every** earlier positive period: if one existed, cancellation
would pull the known lag 104 back to 9976. Conversely the new word
identity forces a physical shift already at 9977; uniqueness gives
the drift. The previously proved `blank_minimal_read_period` rules
out all smaller periods even with delayed start. The independent
`canonical-clock` packet then supplies the exact all-start, all-lag
criteria and the one-observation difference for position-only data.

Run `bash check.sh` from this checkout with Lean 4.36.0. It checks
the manifest, rebuilds the imported clock and all three local
modules, and compares the full axiom reports. No native decision
oracle, extra axiom, or assumption of the general conjecture is used.

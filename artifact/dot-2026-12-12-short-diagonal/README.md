# A proper-prefix bound for shorter diagonal periods

`LangtonsAnt.RankPorts.short_layerWidth_le_thirteen` in PaddedSpan.lean
proves a transverse span bound of 13 for any consistent word of
period P < 104 and drift (2,−2). Combined with the upstream span-13
classification and least-period theorem this rules out such words.
The theorem here is a span bound, not a proof of eventual capture.

Reproduce with `bash check.sh <LEAN_PATH> [output-directory]` after
building the ranked modules from the period-classified packet.

## Why padding works

The period is a positive multiple of four. Choose a phase k on the
wall opposite the scan. Insert 104−P units of time just before k:

    C(i) = i + (if k ≤ i then 104−P else 0) − 104 floor(x(i)/2).

This preserves the increasing rank order in every lane: a difference
of lifts dominates the time within a period, and at equal lifts the
retiming is strictly increasing. Times in one lane still differ by
multiples of four. The successor rule now has the 104-step shift
except at the edge entering phase k. Counts transfer everywhere, but
the clock equality is only used away from that defective interface.
In particular, no claim is made that a shorter period becomes a true
104-step word. The two scans choose different seams.

## Two forced budget inequalities

Suppose the span is at least 14. Look at the first seven cuts from
each wall. Their two total costs add to at most P/2 ≤ 50. The top
odd cuts and the bottom even cuts use a common account, so their
costs add to at most P/4−1 ≤ 24. The certified seven-cut scans show:

* The top costs ≥24. If its cost is ≤27 its odd cost is ≥12.
* The bottom costs ≥23. If its cost is ≤26 its even cost is ≥13.

The first inequalities force both upper bounds, but 12+13 > 24.
This excludes every larger span at once. The checker only explores
prefixes that can violate at least one of these inequalities.

## Reproduction

After building RankedPartition from the 104-step width bound, use
the module order in `check.sh`. Lean 4.36.0, one thread per file,
warnings treated as errors. All 3,247 matrix checks over 2,467
prefixes are covered directly by kernel reductions. To reproduce
the two partition files use `python3 regenerate_seven.py` from the
Lean source root after building RankedSeven, or add `--direct` if
using an explicit LEAN_PATH. This optional generator does not enter
the proof.

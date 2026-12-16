# At most 13,960 pre-onset times with at most one active black site

Work in `LangtonsAnt.Bilateral.Active.Total`. The orbit and board are
arbitrary. A timestamp is low if at most one site black at that
time is queried at a nonnegative lag, including lag zero. It is
pre-onset if the suffix from that time does **not** already translate
with a positive period and nonzero drift.

## Statements

* `total` bounds every duplicate-free list of pre-onset low times
  by **13,960**, over the entire orbit rather than in one window.
* `finite` gives the same bound for **all** low times on any orbit
  that does not translate eventually, or that is eventually standard.
  An eventual nonstandard translator is not silently ruled out.
* `detected`, `criterion`, `recurs`: 13,961 distinct low times force
  a translating suffix from at least one of those times. Some low
  translating phase exists iff low times recur cofinally, iff there
  are more than 13,960. Such a phase would force a nonstandard
  immediate singleton passing ActiveSingleton's early screen.
* `settles` gives an orbit-dependent time after which every low
  phase translates. The count bound is not a time bound, and it is
  not a computable test for the absence of future queries.

## Proof accounting

The empty-active case gives the blank tape. At other low times,
erase all unused ink and normalize the pose. For a sole active mark
whose first blank contact index is <13,952, the complete tape is one
of 13,952 indexed singleton labels. This includes contact index zero.
No pre-onset label can repeat: equal full tapes would force immediate
translation at the earlier occurrence. Counting even duplicates in
the roster costs at most 13,953, with the empty label.

For a larger contact index t, the next 13,952 reads start like the
blank. The blank's first 12,184 reads cannot recur at any positive
shift. Indeed equality would propagate by 104-periodicity from
12,080 and force a blank translation from zero. While the original
site remains pending a new large-contact time would have to count
the very same site, violating this shift rule. At t itself the head
is black. Thus later large-contact times start **strictly after t**;
in particular all large-contact times are at least 13,953 apart.

Measure lag d now from that first contact. In the 21 ordinary
phases, 104-periodicity begins by 33,148. In phase 49 the middle
fragment [52,421,R) is 104-periodic, and the final periodic tail
starts by R+8,603, with R the actual archival alignment. A large
blank prefix does not fit in 12,184 consecutive periodic positions.
Therefore later large-contact times satisfy

    0 < d < 52,421,  or  R < d + 12,184 and d < R + 8,603.

The first interval takes at most four samples and the second at
most two, with unambiguous tags even if the intervals overlap.
Including the first sample gives at most seven. Thus
13,953 + 7 = 13,960. No early singleton replay or new numerical
trajectory check is needed. No optimality is claimed.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveLabels`, `ActiveRescue` and their dependencies. Both
modules are rebuilt and all 21 theorem axiom reports compared exactly.

# The unused-ink law and physical examples of onset forks

Import `SignTraceDormant`, namespace `LangtonsAnt.SignTrace.Dormant`.
Use Lean 4.36.0. Run `bash check.sh "$LEAN_PATH"` with absolute paths
to compiled `SignTraceSignature`, `BlankClock` and transitive dependencies.
All four local modules are recompiled in a fresh folder and the axiom
audit compared. Verify with `sha256sum -c SHA256SUMS.txt`.

The clock used here is from `dot-2026-12-12-blank-clock`, with published
source hashes:
```
7eccd064c59968a499293a226b29cdb0a9c474c0055dde5934b929129026d397  Landing1.lean
2f8882f5effbc11fe6caa3a3d8c275f711dc6c8e1fa11766bd645cd3f2704a83  Landing2.lean
77b41ebb034e0305458d34409d91e981260b5961696abd549291eb3b428b6010  BlankClock.lean
```

## No initial-black query

For **any** initial board s, including one of infinite support,
`Untouched s` means every query is at a site that was white at time
zero. The current read need not be white. This condition is equivalent
to the entire raw read tape being identical, from time zero, to that
of the ordinary blank ant (`blank_iff`). The board need not be blank:
ink on unqueried sites is unrestricted. `position` gives the exact
rotation and translation of the blank pose sequence. `prefix_link`
proves both directions of agreement at each site along two coupled
histories.

Under this condition the least physical start u and least affine
Hamming start a both equal **9977**, contact cutoff L is zero, the
primitive period is 104, its drift is (−2,−2) rotated by the initial
heading and its signed Hamming step is +12 (`clocks`, `step`).
These use the earliest physical shift, **not** the designated phase
at 10000 or the previous 12080 certificate. For finite inputs,
`profile` and `none_iff` give both directions; `extract_preset` describes
all successful proposals returning this profile. `blank_law` gives
the exact signed condition for every start and lag on blank, and
`blank_result` identifies `solve` with the arithmetic decoder there.

## Which abstract alternatives transfer?

A time-zero ant clock, whenever supplied, must satisfy

    u=a>L,   u=L>a,   or   a=L>u.

The zero triple possible in the abstract stream result is impossible:
L=0 forces u=a=9977. This obstruction (`restricted`) needs neither a
size bound on the initial board nor a global convergence assumption.

* `blank_witness` realizes u=a>L with the existing finite blank ant.
* `seed_witness` realizes a=L>u with the existing finite highway seed.
  More generally every finite immediately translating ant must query
  some initially black site and satisfy a=L>0 (`positive_contact`).
* This packet makes **no attainment claim** for the positive cancellation
  branch u=L>a. It does not assume every finite ant translates.

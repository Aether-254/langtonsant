# A 42-clock from two disjoint sets of entries

Start west of X with the half-plane x ≥ X initially white. Write E(U)
for the number of eastward entries through U by time N. When
x(N) ≥ X+13, the finite transfer is

    E(X) + A(E(X+2)) + B(E(X+5)) ≥ 11,

where A(e) counts entry numbers 13 and 14 among the first e entries,
and B(e) counts numbers 12, 15, 16 and 17. In particular E(X) ≥ 11,
E(X+2) ≥ 13, or E(X+5) ≥ 12. The stronger sum inequality matters:
A and B consume disjoint entries, all above the baseline of eleven.
Summing it by keeping a two-cut A reserve and a five-cut B reserve,
then accounting for the final thirteen columns, gives

    2 (x(N) − x(0)) + 40 (x(N) − X) ≤ N + 281   if x(N) ≥ X,
    42 (x(N) − X) ≤ N + 279                      for every N.

After rotation this bounds 42 times the L-infinity norm at time N by
N plus a support-dependent constant. In particular every finite-support
translating tail satisfies **P ≥ 42 max(|v₁|, |v₂|)**. This bound does
not assume a transverse strip, a prescribed drift direction or a
standard highway. It is also proved for consistent periodic words.

## Tracking two crossing counts

As in the earlier fresh-axis arguments, the eastern board consists of
disjoint passive pieces plus one active piece. Each passive card stores
a launch count, a normalized black mask in 22 rows of sixteen columns,
and two lower bounds for counts already earned at X+2 and X+5.
Whenever a card is first read its mask and counts move together to the
active side. No passive card can overlap active ink or any earlier
read in the same launch. A west return can leave a new passive card
only if neither of its claimed counts exceeds the corresponding
active count. Total active and passive counts therefore remain bounded
by the real entries. No assumption relates the heights of distant pieces.

There are 6,412 passive cards of costs one through nine. All early
mergers are checked in every shard. At the first merger reaching cost
six or more, a residue of the current mask, current cell and arriving
card selects exactly one of 307 shards. Later mergers need only the
plain cards of costs at most four. At cost ten there is no passive
piece, and deterministic simulation stops at a west return, at the
thirteenth X+2 entry or at the twelfth X+5 entry.

## Verification

Use `bash check.sh` with Lean 4.36.0 and Python 3, or pass an absolute
release build directory as its argument. The script rebuilds the needed
dependencies, regenerates the candidate tables in a temporary directory,
checks their SHA-256 digests, and runs the kernel proofs with one Lean
thread and a 2,600 MB memory limit. The 307 reductions in 77 modules
took roughly forty minutes on the original host. Only `EightMachine`
and `EightStore` are needed from the 34-clock. The 38-clock is not
required. The generator is not a trusted oracle.

* `make_tenth.py`, `AxisTenMachine`, `AxisTenCertificate`: the passive
  pool, checked launch tree and aggregation over all residues.
* `AxisTenStore`, `AxisTenContacts`, `AxisTenSolid`, `AxisTenFlight`:
  disjointness, completeness of the merge options and preservation of
  both charges through every launch.
* `AxisTenTransfer`: `FreshPieces.Tenth.transfer`, `eleven_transfer`,
  `disjoint_credit`, `fresh_delay` and `fresh_rate`.
* `AxisTenSpeed`, `AxisTenPeriod`: `FreshPieces.Tenth.finite_bound`,
  `HighwayFrom.forty_two_mul_linf`, `ConsistentWord.forty_two_mul_linf`
  and the immediate 84-step consequence using unit-diagonal exclusion.
  The stronger minimum-period results in other packets are independent.

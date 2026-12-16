# The exact one-active-site reduction, without an early enumeration

Work in `LangtonsAnt.Bilateral.Active.Singleton`. The source board may
be infinite. All immediate translations here have strictly positive
period P and start at zero. The phase includes the head and heading;
the drift v is in the stated frame.

## Pricing an immediate phase

`standard_floor` proves that *if* an immediate translating phase is
eventually standard, it must have at least **11 active black sites**.
An active site is initially black and scanned at some nonnegative
time, counting time zero. The Fuse theorem prices the *entire* initial
list, so first erase every unused black site without changing either
the pose path or the read tape. Rewind the known 104 translation
through the immediate period P; the resulting immediate 104-periodic
standard tape is priced by Fuse.immediate and Signal.eleven. No claim
that every translation is standard is used.

## Any hypothetical exception with at most one active site

`required` proves it is nonstandard, starts on white, and has exactly
one active site. Center at the head and rotate to north: `stock_world`
preserves the exact active count under this bijection, and
`normalized` rotates v by the inverse initial heading. The entire
normalized path equals that of a literal singleton p. The singleton
itself translates immediately with the same P and rotated drift.

`literal` supplies one unique contact time t and the reusable
`Screen p P v t` for every such literal singleton. In that normalized
frame:

* p is not the origin and 0<t<min(P,13952). The blank trajectory
  first visits p at t. It agrees with the singleton's poses through t
  and reads before t, then reads white against black.
* Both p and p+v occur as actual queried sites in the first P
  departures. The same phase t of the next block visits p+v.
* Among the last departures before P from sites scanned again from P
  onward, exactly one reads white, and it departs p+v. The other such
  last departures read black. `both`, `carries_iff` and `unique` apply
  directly to any literal one-active-site phase, even with unused ink.

The only singleton capture needed is the previously checked late
first-contact theorem inside ActiveSparse. The constraints are
necessary. This packet does **not** assert that the early singleton
family is impossible or that an exception exists.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveMirror`, `FuseExtremal` and their dependencies. Both modules
are rebuilt and all 15 theorem axiom reports compared exactly.

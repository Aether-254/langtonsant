# Fourteen marks beyond a standard reversed core

For a cofinal cluster `c : Cluster s k` with finite initial support,

    Cluster.standard_fourteen :
      EventuallyStandard (back c.core) → c.marks.length + 14 ≤ k

The standardity hypothesis concerns the **reversed comparison core**.
It need not hold for an arbitrary core. No standardity of the original
orbit or the forward comparison is assumed. This is an excess bound,
not an unconditional fourteen-mark floor or a fifteen-mark floor.

## What changes

* At a cap of thirteen distant marks, every extra occupied distant
  column costs a partner. The two outer three-column bands each
  cost at least six, so an additional column cannot occur.
* A 4×4 crop at the east tip has north and east walls, a restored
  west column and an occupied top row. Starting from a white crop,
  its final cost is at least three, with a possible exception:
  the pair (1,3), (1,1). This pair has the same checker sign.
  The signed stripe balance costs four on that column, and the
  disjoint two outermost columns already cost four more. Eight
  on the east plus six on the west exceeds thirteen.
* The east and west tips now supply six marks within three rows
  below their upper witnesses. Six below them plus a rogue pair
  would again cost fourteen. Rotating gives the column version.
  One extra row of separation compensates for the deeper crop.
* The same translated blank-prefix obstruction now applies. The
  earlier `NotchPrefix` module factors this out as
  `Caps.blocked_of_patch`; `Caps.Light.blocked` retains its statement.

`NotchSquareTest` includes inductive tables of 1,863 and 865 masks
for the two axis parities. Kernel reduction checks each compatible
entrance and the cost condition. A legal internal path must exit to
a listed mask within 32 steps. These local tables are not a hypothesis.

## Cap-fourteen obstruction

`Cluster.fourteen_nonempty` shows any **nonempty** persistent core
at cap fourteen has at most two marks and a nonstandard reversed orbit.
Given the singleton theorem as an explicit argument,
`Cluster.fourteen_contacts_of_single` leaves only the empty or
two-mark case. For a pair, the blank comparison at the reversed pose
must encounter one mark first; the corresponding singleton trajectory
must encounter the second strictly later. Neither remaining case is
claimed impossible. The lightweight checker does not load the full
singleton family.

## Replay

Run `bash check.sh` here with the release Lean 4.36.0 toolchain.
The checker uses one Lean thread per module, treats warnings as errors,
and compares both the old and the new axiom reports.

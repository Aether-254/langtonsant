# The exact cost of 21 crossings

In the four-column setting of the sibling Loom certificate, **21
crossings of a single horizontal cut require at least 161 moves**.
This lower bound does not assume finite initial support. The finite
seed from Loom attains it, so it is sharp even within the finite class.

`LangtonsAnt.Loom.minimum` also proves the local pressure statement:
on each side of the extremal cut Z the cuts at offsets 1,2,3,4 carry
at least 8,10,6,6 crossings, respectively. Thus the nine distinct cuts
cost at least 81 vertical moves. `deadline N` gives the exact equivalence
for a finite-support trace of length at most N: such an extremal window
exists if and only if 161 ≤ N.

The proof starts just after the first event on Z. The remaining cut
word is the 20-bit tail of the unique extremal word. Toward the first
landing we may also include the incoming event and use the first 20
bits. In each direction four finite verified row lifts force successively
priced prefixes of the neighboring cuts. No event on the original cut
is reused to pay for a neighboring one. `disjoint` counts each vertical
landing at most once; `eighty` charges at least 80 more landings after
the first. Vertical and horizontal updates alternate.

Run `bash check.sh` here with Lean 4.36.0. The script builds the prior
Loom sources afresh, then checks this extension with warnings as errors
and compares the printed dependency audit.

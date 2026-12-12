# Checkerboard-resolved growth and first moments

Weight each black cell by its checkerboard sign χ∈{−1,1}.
On a translating tail the net signed growth per period gχ is
independent of phase. For an additive coordinate f, the signed
first moment (the sum of χ times f over black cells) has exact
second difference **gχ f(v)** over consecutive periods with drift v.

On the standard 104-step highway, take T to be its canonical
reference phase. The parity class of the head at T gains exactly
**8** black cells in every subsequent complete period, and the
other parity class gains exactly **4**. Thus gχ=4χ(head(T)).
The proof evaluates only the normalized 104-bit turn word in the
kernel; it does not simulate an arbitrarily long trajectory.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0
and compiled `BlackMoment` and its dependencies.

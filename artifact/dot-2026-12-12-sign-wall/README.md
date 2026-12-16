# An explicit alignment and departure deadline

Import `SignTraceWall`, namespace `LangtonsAnt.SignTrace.Wall`.
With Lean 4.36.0 use `bash check.sh "$LEAN_PATH"` and absolute
compiled paths for `SignTraceTransfer`, `ReadTail` and their
prerequisites. The latter module is from
`dot-2026-12-12-axial-period`. The script rebuilds all local
modules in a fresh directory and compares the public audit.
Verify with `sha256sum -c SHA256SUMS.txt`.

## Hypotheses and exact endpoint

On an arbitrary physical board, observe the disagreement stream
f_R(i)=read(i) XOR R(pos_i). Assume:

* f_R is P-periodic at every query i≥T, with **P>0**.
* R equals a fixed constant c outside a finite list X.
* The closed lattice rectangle B contains all of X **and** the
  actual head position at T. W,H are its inclusive **site counts**,
  i.e. max−min+1 in each coordinate.

Then P is even. Define

    C(P) = P/2 if P is divisible by 4, otherwise P,
    U    = T + C(P)·(W+P)·(H+P).

At **every i≥U, including U**, the head is outside B, and the
read equals f_R(i) XOR c. A physical pose translation with period
P holds **from U**. See `parity`, `cost_cases`, `explicit`,
`departed`, `aligned`, `highway`. This is an upper bound on the
onset, not an assertion of the earliest translating time.

For an inclusive square of radius r around the head at T containing
X, `square_bound` gives U=T+C(P)·(2r+1+P)². If X is empty,
`clear_reference` already yields translation from T. The deadline
assumes a constant exterior: the earlier 2P·|X| contact count for
arbitrary independent observation references is not by itself a
deadline, and no uniform time independent of geometry is claimed.

## Proof

1. The qualitative contact theorem gives eventual avoidance of X.
   Then f_R XOR c agrees with the late read word; `ReadTail`
   converts its periodicity to a translating pose. For a **finite**
   clean interval of queries [a,a+n), a≥T, choose an aligned copy
   [b,b+n) on that tail by adding a multiple of P. One rigid motion
   relates the two pose traces up to **and including** their final
   poses. Thus one rotated, signed drift is valid for every P-step
   pair in this interval (`match_late`, `rigid`, `stride`).
2. For any interval [a,b] with a≥T and **both** endpoint positions
   in B, take the earliest maximum of any signed coordinate. If
   it exceeds the corresponding edge of B by more than P/2, then
   the P steps on either side fit inside the interval and all
   2P queries avoid X, since each axis changes by at most P/2
   in P steps. The three P-spaced levels form an arithmetic
   progression, impossible at a first maximum. Hence every
   position through b lies in B enlarged by P/2 on each side,
   an inclusive rectangle of (W+P)·(H+P) sites (`control`).
3. At the same site all times agree modulo four, by
   `RecordFront.tick_run` and the same-cell heading axis.
   For q dividing both P and 4 the site, heading sign, and
   floor((i mod P)/q) recover a unique time i≥T. There are at
   most 2(P/q) tickets per site. Take q=4 if possible and q=2
   otherwise (`count`, `congestion`).
4. Apply the finite-interval result with a=T and b any actual
   return time to B. The **b−T+1** queried head positions including
   both endpoints consume distinct tickets inside the padded
   rectangle, so b<U (`interval`, `last_return`). This argument
   does not bound arbitrary nonreturning excursions by B.

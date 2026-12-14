# A fifth-power visit deadline for every coordinate residue modulo 11

Namespace `LangtonsAnt.Picket.Time`. For the first n queries, write

* T = the number of distinct queried positions;
* M = the number of those positions that were initially black;
* K = the number of queries **with multiplicity** at x ≡ j (mod 11),
  or separately at y ≡ j (mod 11).

For either choice of axis and every integer j, on **any** board,
`mixed`, `residue_deadline` and `fifth` give, respectively,

    n < charge(T,K)
    n < deadline(K,M)
    n < [5154 (K+M+1)]⁵,

where

    charge(T,K)   = (30T+27) (4T+1)³ (K+4T+1)
    deadline(K,M) = charge(861K+817(M+1), K).

If a list of length M covers the initial black support, by the time n
reaches deadline(k,M), **each** residue has received strictly more
than k visits on each axis, independently (`uniform`). In particular,
`finite_growth` supplies a single M for every finite-support board so
that n ≥ [5154 (k+M+1)]⁵ suffices. This is a temporal growth bound,
not positive time density, not a bound on gaps starting at arbitrary
later times with the same M, and not a statement about residue pairs.

## Argument

1. On a column, find an unqueried cell above a given location within T
   rows by pigeonhole. Integrating the axial current up to this endpoint
   bounds local visits by 4 times the total mass in a neighboring column
   plus 14T+2. Either neighboring side works, by rotation.
2. Start with the designated column residue. If mass V is known in the
   current band, enlarging it by one residue on each side gives mass
   at most T(4V+14T+2). Thus V+4T+1 grows by at most a factor of 4T+1.
   Three enlargements cover seven adjacent residues modulo 11.
3. The complement consists of disconnected groups of four consecutive
   columns. Any consecutive segment avoiding the enlarged band stays
   in one group. The four-column affine estimate limits this segment to
   30T+26 positions: its inspected black cells, even after earlier
   flips, belong to the original queried support. Counting blocks of
   30T+27 positions gives the first inequality. Rotate for the other
   axis.
4. The local two-sided barrier gave T ≤ 861K+817(M+1), since the number
   of distinct sites in the class cannot exceed the visit count K.
   Substitution and polynomial majorization finish the result.

## Replay

Use Lean 4.36.0 and an absolute colon-separated path including
`MoatResidues` and its transitive dependencies.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script checks four modules in a fresh temporary directory with
warnings fatal and compares 23 public theorem reports to `axioms.txt`.

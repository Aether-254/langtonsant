# Discovery and read imbalance with arbitrary revisits

Import `SnowStream`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Stream`.

Fix any initial board and any N≥0. In the half-open interval [0,N)
write V for the number of distinct queried sites and K=N−V+1.
No assumption of a simple path is made.

* `first_colors`: if W counts initially white sites among the V,
  **(2W−V)² ≤ K(4V+24K)**.
* `read_colors`: if H counts the actual white reads among all N
  updates, including repeats, **(2H−N)² ≤ K(4N+24K)**.
* `interpolation` and `finite`: for B initial marks,
  **max(V−2B−2K,0)² ≤ 8BK+28K²**. A covering list with possible
  duplicate entries also suffices, using the list length for B.

The K pieces come from cutting at each of the N−V repeat times.
A fresh site is defined relative to the *entire* original prefix.
For the first estimate the repeat itself is skipped, leaving empty
runs if repeats are adjacent or final. For the second, each repeat
is assigned to the start of the next run. In both decompositions,
every piece is simple. The last head position is not queried.
The Cauchy estimate `Budget.append` controls the concatenation;
`charge` from white-discovery charges distinct initial marks only
once across all the fresh pieces.

Run `bash check.sh` to reproduce the manifest, replay and audit.

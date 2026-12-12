# Arbitrarily long excursions with only two changed cells

`LangtonsAnt.Hamming.Lane.distant_domino` provides a finite-support
witness for every natural h. From the seed facing north at (0,0),
after **4h+2** steps the only changed cells are (0,h) and (1,h).
Thus there is no upper bound on elapsed time in terms of Hamming
distance two alone. This contrasts with distance one, which forces
consecutive times, and is compatible with the bounded total visits
to a fixed ball in the hamming-four packet.

The two columns through heights 0,…,h−1 are respectively white and
black. The turning row h is uniformly white for even h and uniformly
black for odd h. The two-step crossing lemma and induction on h give
the full final state: the ant exits at (1,−1) facing south, restoring
every through row. The more general `excursion` allows arbitrary
background outside the specified lane.

Run `bash artifact/dot-2026-12-12-hamming-lane/check.sh` from the release
root with Lean 4.36.0 and the board-trace, low-black and hamming siblings.

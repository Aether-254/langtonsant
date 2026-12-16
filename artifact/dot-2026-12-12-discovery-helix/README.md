# The all-fresh vertex and fixed-count discovery prices

Import `SnowHelixFace` in
`LangtonsAnt.Oblique.Clock.Snow.Helix`.
Use initial finite states with a duplicate-free list of exactly B black
sites. Write V for the number of distinct sites queried in [0,n).

## The all-fresh ceiling

Let z = 4 at B = 0, otherwise z = floor((5B+10)/2).
Then V = n implies n ≤ z without any count restriction (`upper`).
`Full B` means the pair (z,z) occurs. Once it does, every shorter
all-fresh prefix also occurs at that same mark count (`diagonal`).
Here `full` and `covered_iff` prove this unconditionally for
B = 0,…,7 and 9 via the one-arm spiral. No exclusion of other counts
is intended.

## Fixed price

For q>0, p/q ≥ 3/5, define the score of (n,V) as qV − pn. Then:

* `fixed`: for B = 0,…,7 and 9 the least natural C such that
  qV ≤ pn + C always holds is the maximum of zero and the scores
  of these vertices:
  * (8B+3,6B+4), or (8,7) at B=0;
  * if B>0, (8B+3−11k,6B+4−7k) where k=min(5,floor((B−1)/2))
    through B=13, and k=6 at 14 and 15;
  * (z,z).
* `bound` gives the corresponding upper bound for **every** B ≤ 15.
  `conditional` gives the exact least price through B=15 assuming
  `Full B`. The proofs do not assume a fixed final board or horizon.

## Ties

For 1 ≤ B ≤ 15 put h = 3/4 at odd B ≤ 11 and h = 2/3 otherwise.

* At p/q = 7/11, `base_face` gives the actual maximizing pairs:
  the middle formula above with every k satisfying k ≤ 6, 2k < B,
  and (k=6 implies 2k+2 ≤ B). Each occurs.
* For 7/11 < p/q < h only the displayed middle vertex maximizes.
  `middle` includes tests at both endpoints.
* At h = 3/4 assuming `Full B`, only the middle and all-fresh
  vertices maximize (`contact_odd`).
* At B=4,6 and h=2/3, `contact_even` retains a realizability
  condition. Relative to the middle vertex, the possible maximizing
  pairs subtract (3j,2j) for j=0,…,3. The endpoints j=0,3 are
  realized. This is **not** a claim of existence at j=1,2.
* For h < p/q < 1 the all-fresh bound can be attained precisely
  at (z,z), and only if `Full B` holds (`contact`, `fresh_winner`).

Run `bash check.sh` for the source manifest, strict Lean replay
and axiom audit.

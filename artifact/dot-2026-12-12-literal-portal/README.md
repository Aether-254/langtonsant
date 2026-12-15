# Exact observation length for the literal standard phase

Import `LiteralPortal`, namespace `LangtonsAnt.Oblique.Clock.Literal`.
The reference is the repository's north-facing 23-mark guide
`highwaySeed`. Observe its initial read colors. Candidate initial
states have all their marks within Chebyshev distance R of their
own initial head. The candidate's pose is not given.

For **every R ≥ 6** the exact number of observations required is

    even R:  52R − 94        odd R:  52R − 61.

This is a fixed-stream threshold, **not** the maximum over possible
phases. At R=6 the answer is 218 reads (indices 0 through 217).

* `profile` and `exact_deadline` locate the final new point of the
  R-square at (1−R,−R) for even R and (−R,−R) for odd R.
* `certain`, `positive` and `canonical` show that the same bound is
  exact for forcing the entire infinite tape, any translation with
  period 104 from time zero, or the prescribed standard phase.
* `family` and `fixed_count` give the same exact answer for forcing
  some period from 1 to K whenever K ≥ 104 and 104+K is strictly
  smaller than the displayed bound. This includes K=104 for every
  R ≥ 6. Even specifying the same starting pose and exactly 23
  black marks does not reduce the threshold.

The proof reuses OnsetTable's kernel-checked 104 position digits.
For a possible late hit in the square, a short table supplies an
earlier hit at the same point. The proof checks every proposed
predecessor and both final phases, then applies the resulting
identities uniformly in R. No unbounded simulation is assumed.

For sharpness, move only the never-visited guide mark at (4,−4) to
the final new point. The modified 23-mark state agrees on every
shorter observation. Agreement on a whole pair of block lengths
would force equal infinite streams if the modified state also had
a qualifying period. The moved mark makes that impossible. This
does not rule out a later translation for the modified state.

Use `bash check.sh` for the manifest, Lean 4.36.0 replay and audit.

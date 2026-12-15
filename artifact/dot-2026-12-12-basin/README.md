# Six distinct query heights at each deep virgin column

Import `BasinBoxes`, namespace `LangtonsAnt.Basin`. The only external
Lean import is `LangtonsAnt`.

Suppose the ant starts strictly west of X, every site in the full
half-plane x≥X starts white (`Clear s X`), and its x-coordinate at N
is at least X+9. There is no restriction on the trajectory west of X,
number of entries, elapsed time, initial colors west of X, or heights.
Then among the queried sites at times 0 through N−1:

* `four`: four consecutive heights occur at X;
* `escapes_five`: those query heights at X do not all fit in any
  interval [Y,Y+4];
* `six`: at least six distinct heights occur at X. Indeed every
  visit has an adjacent partner by axis alternation. An isolated
  outlier cannot account for the failure of the interval condition.

The first step is symbolic. If no four consecutive heights occur,
every east launch adds a black pair at X or a second black pair one
step northeast. Attempting to reuse a completed pair forces a fourth
consecutive query. Pairs at unboundedly many heights are allowed.
The second step uses two small tables for the two possible parities
of the entrance heights relative to Y. The 42 and 14 masks in
`BasinWindow` are proposals; ordinary `decide +kernel` verifies each
including the initially empty mask and **every** allowable launch.
A run either returns with a listed mask or queries a forbidden height;
bounds on the internal 9×11 frame and 126 units of fuel are checked,
not assumed. No outside simulation is trusted.

For a list L covering all queried sites strictly before N, `column`
counts at least six entries at X. The lemma `accumulate` sums charges
with distinct x-coordinates, and `footprint` gives

    6 max(0, x(N)−X−8) ≤ L.length.

Repetitions in L are allowed. No steady-state, periodicity or
optimality assertion is needed. Run `bash check.sh` in this directory;
`bash check.sh --direct` uses an existing Lean search path.

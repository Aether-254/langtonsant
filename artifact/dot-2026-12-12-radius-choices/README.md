# Exact four-way decisions from arbitrary finite read tapes

Import `RadiusChoices` and open `LangtonsAnt.Oblique.Clock.Review`.
Fix an upper bound R on the initial Chebyshev distance of every
black cell from the initial ant. There is no black count cap.
The observer knows no starting pose and is given only a list of
read colors xs. The list need **not** be realizable.

* `judge R T P xs`, P > 0: ask whether a translation with period P
  holds from time T. No displacement is prescribed.
* `rangeJudge R T K xs`: ask whether some positive period ≤ K
  works from time T. K=0 is allowed.

Each returns two Booleans. The first says a compatible R-local
initial state exists for which the property is true. The second says
one exists for which it is false.

| Result | Meaning |
| --- | --- |
| (false,false) | no compatible initial state |
| (true,false) | forced yes |
| (false,true) | forced no |
| (true,true) | both outcomes possible |

`judge_iff` and `rangeJudge_iff` prove this specification at **every**
prefix length. A negative completion can still translate at a later
onset or at a different period. The predicates concern the specified
box in time and period, not the conjecture of eventual capture.

## Algorithm

`check_iff` handles any nonempty independent constraints on the
initial colors. At each query the color is checked, then its opposite
becomes the only permitted color at that point. This one-pass update
does not enumerate initial boards. Its proof constructs a realizing
board by reversing flips. `feasible_iff` specializes it to a square
with all exterior points white, normalizing the unknown initial pose.

Once T+P bits are supplied, there is only one possible read extension
for a proposed lag. `possible_iff` checks that the tape agrees with it
and that a sufficiently long finite continuation is realizable.
The finite echo theorem forces a genuine translation on that witness;
there is no assumption about the future of the observed tape.
The last-portal theorem then decides whether a negative completion
also exists. For a whole family the corresponding final test needs
at most T+2K bits of the observation.

For shorter observations, the algorithm explores missing binary reads,
short-circuiting impossible branches and, for the family, branches
with no possible positive continuation. This part can be exponential
in the missing observations. The bounds are finite, not a claim of
practicality for large missing blocks.

Run `bash check.sh` for the manifest, Lean 4.36.0 rebuild, axiom
audit and smoke outputs. No theorem depends on the evaluations.

# Seven in eleven at the least positive active cap

Use `J` from ActiveThreshold: the smallest cap realized at the
start of an immediately translating finite model after erasing
unused ink and normalizing. This is also the first positive
uniform active-count rate. No numerical value of J is assumed.

In `LangtonsAnt.Bilateral.Active.Spiral`:

* `suffix_bound`: on any translating suffix, every eleven
  consecutive positions contain at most seven cap-J hits.
* `price`, `additive`: on **all** sources (with no finiteness or
  translation condition), the uniform upper rate at J is at most
  7/11. One source-independent constant C suffices for
  11·x≤7·n+C on all n-position intervals.

A pair of consecutive minimum hits forces the next three reads
starting at the pair to be white, white, black. The third read
cannot be white, because the earlier three-right-turn argument
uses only the first two minimum counts. Four adjacent such pairs
at offsets 0,3,6,9 would turn through one full revolution in
twelve steps and return to their initial site. This would make
the first white departure a credit into the second minimum,
which is impossible.

An eleven-window with eight hits must have two hits in each
piece of lengths 3,3,3,2. The final pair pushes the preceding
hits to the first two places in each piece, using the exclusion
of triples. This is the forbidden four-pair pattern. The black
read after the final pair need not itself be in the sample window.
The universal upper rate follows by repeating one whole-period
sample eleven times, then applying the checked variational and
additive endpoint theorems. Neither seven-in-eleven before onset
nor sharpness of the rate bound is claimed.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveThreshold` and its dependencies. Both modules are rebuilt
and all 16 theorem axiom reports compared exactly.

# Exactly 104 consistent words below period 120

There are exactly **104 distinct Boolean lists** of length less
than 120 that give consistent translating words. Each has
length 104 and is one cyclic shift of the certified standard word.
There is no other length in this range.

The source checks that the generated roster has length 104,
has no duplicates, and characterizes every accepted list below
120. `shortCheck` is a simpler executable equivalent to the
general consistency checker in this range: reject any length
other than 104, then compare the candidate with the standard shifts.

The checked equivalence is for periods **below 120** only. It is
not a classifier for longer words and does not settle general
existence of translating tails.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `Clock42Verified` and `PeriodicWordCore`.

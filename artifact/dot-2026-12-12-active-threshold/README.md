# First positive and first saturated active-count rates

In `LangtonsAnt.Bilateral.Active.Threshold`, the optimal rate at
cap k is the uniform long-window price from ActiveOptimum for
times with at most k currently black sites queried at lag ≥0.

`classify` supplies two thresholds J,K with

    1 ≤ J ≤ 11,      J < K ≤ 22.

The optimal rate is zero exactly below J, positive and strictly
increasing at the caps J through K−1, and one exactly from K on.
All positive rates have a source-independent affine endpoint.
The first positive rate is **at most 2/3**. We do not identify
the two thresholds numerically. The standard seed bounds them
from above, not from below.

J is also the least active cap on a translating phase. This uses
the finite normalized model reduction and applies even when the
actual initial support is infinite. At a minimum, departure must
be white: a black departure would remove an active point and
contradict minimality. Conversely, if the departed cell is used
again and the successor is at the minimum, that departure must
be black; a recurring white departure adds a point.

Three consecutive minimum hits in a translating suffix would
therefore turn right three times and return to the site queried
immediately before those hits. That earlier departure must have
been black. Its site is consequently white upon return, so the
next turn returns to the first minimum site. But a return there
would have increased the second count, a contradiction. Even at
time zero the proof works by first moving all three witnesses
one positive period forward. This proves `triple` without any
assumption on a backwards extension.

For a whole-period sample take three copies on the same orbit
and partition into blocks of length three. Each block contains
at most two minimum hits. The variational theorem gives the
uniform upper rate, without asserting the local exclusion on
nontranslating or pre-onset windows.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveCrown` and its dependencies. Both modules are rebuilt
and all 24 theorem axiom reports compared exactly.

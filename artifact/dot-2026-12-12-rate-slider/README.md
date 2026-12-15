# A single sliding Hamming score retains the record signal

Import `RibbonSlider`; namespace `LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider`.
This extends `RibbonLens`. No numerical Routes or Plans assumption.

At each start t use one whole-window score: compare the 104 bits
at t..t+103 against the same template, marked at offsets 0,14,47,57.
Advance t by **one**, always restarting the template at offset zero.
This is different from 100 phase scores on the same window.

* `compare`, `compare_two`: for an `InkRectangle` reference and any
  comparison word, equality of m consecutive scores, m≥209, is
  equivalent to equality of **all m+103 covered bits**. Thus 209
  scalar scores determine 312 bits. No optimality is asserted.
* `tails`, `window_period`, `cycle_iff`: exact tail equality and
  preservation of each period from precisely the same time. The
  start need not be late or in a known phase. `periodic_iff` says
  existence of some positive eventual score period is equivalent
  to `PeriodicTail`. An arbitrary score period is **not** asserted
  to be a physical translating period. On a standard highway,
  eventual score periods are exactly multiples of 104.
* `kernel_iff`: even without a physical premise, at m≥209 two binary
  words produce equal scores iff their difference on all covered
  bits is four-periodic with zero sum over the first four. The
  earlier one-sided hole condition eliminates this ambiguity.

## Finite proof

Write z=1+f−g for the nonnegative shifted input difference and let
S be the four-tap stencil. Equality of successive scores implies

    z(t+104) − z(t) = 2 (S z(t+1) − S z(t)).

The shifted half-difference y(t)=1+(z(t+104)−z(t))/2 is integral,
satisfies the same equation, and has y(t+104)+y(t)=2 on the first
104 slots. Thus y+1 modulo 2 satisfies a seven-tap cyclic equation.
A 104-bit inverse hint is checked coefficient by coefficient in Lean;
the binary row vanishes. This yields z(t+104)=z(t) on the first
104 slots. The initial absolute score fixes the remaining stencil
constant, allowing the previously checked cyclic kernel to apply.
The difference recurrence propagates the condition to the right
endpoint. Only 208 successive equations are needed for this step;
no periodic prehistory or future is assumed.

Run `./check.sh` with the search path for `RibbonLens` and its imports.
Each module is rebuilt in a fresh directory and audited.

# Explicit separation from rejected recurring targets

Import `LocalityBound` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Locality`).
Replay with `bash check.sh PATH` supplying **LocalityFault**,
**NoisyRound** and dependencies. No numerical searches are used.

Assume the actual trajectory is a standard highway after some
transient. There is a single H independent of target, comparison
length, observer, and start. Write E for the Hamming distance from
the n-symbol target prefix to departures [t,t+n) under arbitrary
initial observer p. No ink or padding hypothesis is required.

* `robust`: suppose **every** length-L target interval contains a
  complete rejected 101-test. For n=kL and t≥H we have k≤E+2.
  For arbitrary n and t, n < max(H−t,0) + L(E+3).
* `return_gap`: this applies to any target outside the atlas if
  every length-L interval contains every length-101 target factor.
  `period_gap`: for any q-periodic target not in the atlas, q>0,
  one may take L=q+100.
* `aggregate`: for every target (even nonrecurrent) the number
  of failed overlapping 101-tests entirely within its first n bits
  is at most max(H−t,0) + 101(E+2). There are max(n−100,0) tests.
  No optimality claim is made for this aggregate constant.

The proof charges a rejected interval to an increase in a monotone
counter: cumulative Hamming errors plus the number of parity lanes
that have displayed a record since H. In a late interval without
any increase, the observed block matches one whole atlas prefix
and the comparison is error-free. There can be only two unit
increases from lane activations. A sliding sum of 101 consecutive
counter values handles the overlapping tests.

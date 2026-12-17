# Eight selected times per observed low, with a three-tick collar

Entry `import BasinFlumeRate`, prerequisites `BasinLockReport`
and `BasinCanalReport`. Namespace `LangtonsAnt.Basin.Flume`.
Eleven symbolic modules. Earlier orbit and periodic estimates
are not assumptions of the result.

## Finite hypotheses and time conventions

Sign q=false denotes rank x+y and q=true denotes x−y.
A `Shelf s q A B r n` requires:

- A≤B, start strictly west of column A−1;
- the half-plane of columns at least A−1 initially white;
- **only during [0,n+3)**, no query at rank r−1 in any
  column A−2 through B inclusive.

For `Strip.rate`, let B=A+m with m≥1. Suppose each column
in [A,B) is queried at rank r before time n. The conclusion
is a `Credit (8*m)`: a **selected subset of 8m distinct query
times** before n+3, each in the fence [A,B] on ranks r through
r+2 or [A+1,B+1] at rank r+3. It is a lower bound, not an
exact total. The terminal position at n+3 is not counted.
No assumptions are made about times at or beyond n+3.
There is no requirement of finite support, transience, eventual
translation or permanent absence outside the observed run.
To use an observation starting at a later state, all initial
position and ink assumptions must hold at that state.

## Chronology

A low has unique time through n+1, since earlier visits would
force a color change while both lower neighbors remain excluded.
The two adjoining junctions are white on the low's incoming
and outgoing legs: a black traversal joining their lower ports
would reuse a port already consumed by the first white. Each
low at i<n therefore has two visits to its own high square at
i−2 and i+2.

At a shared junction the two neighboring lows force distinct
white times and a black in between. Its predecessor supplies
a third peak visit for the earlier column in signed spatial
order. In the one possible collision with the second peak
of its square, that peak has both lower legs and must be
white; then the first peak is black and has an even earlier
white predecessor instead. This gives 3m−1 peak times, hence
4m−1 selected low-or-peak times, all before n+2.

There are 4m+1 odd times available before n+3. Here
'odd' means at rank r+1 or r+3, not absolute clock parity.
If an adjacent exterior low was observed before n, its white
junction gives a spare not neighboring any selected low or
peak. Otherwise the earliest low among the m columns has
a repeated peak strictly beforehand. A consecutive chain of
peak links that early would move strictly in one direction,
so there is a break. Its later predecessor and the earliest
predecessor both avoid every selected successor. In both
cases the extra times are disjoint; adding the two ranks
of even and two ranks of odd events gives the stated 8m.

Use Lean 4.36.0 with prerequisite modules on an absolute
LEAN_PATH. Run `bash check.sh --direct` for strict serial
replay and the axiom audit.

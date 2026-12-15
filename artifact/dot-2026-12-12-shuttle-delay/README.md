# Every prescribed launch time in five columns

`LangtonsAnt.Shuttle.every_delay_five` constructs a duplicate-free
finite start for **each** prescribed integer N ≥ 0. Its first translating
pose onset is exactly N (across all positive periods and all drifts);
its first fixed-phase standard onset is exactly N+25. The realized law
has period 104 and translation (−2,−2).

For some n ≥ 0 with `8n²+44n ≤ N+10`, throughout times **0 through N**
inclusive:

* the head stays in columns 0..4, rows −2n−4..2n+4;
* **all** black cells stay in columns 0..4, rows −2n−11..2n+4;
* the exact number of black cells stays between 10n+32 and 10n+42.

In particular H=4n+16 rows suffice and `(H−5)² ≤ 2N+141`. This is
a statement about a finite input and its transient, not a vertical
restriction on the subsequent diagonal highway, and not a uniform upper
bound on arbitrary launch times.

## Construction

* `ShuttleBudget`, `ShuttleRoll`: annotate each pair of moves from the
  previous shuttle construction with the net number of white minus black
  reads and its running extrema, together with height bounds. The reflection
  of the lower rail negates both the balance and the vertical coordinate
  (the latter about −1/2). Each full lap ends with net zero, with running
  balance between −6 and 4. That interval also holds through the final
  partial lap and the last turn to the first translating pose.
* `ShuttleAll`: `marked_balance` relates this budget to the ordinary release
  `FiniteState.run` list length, preserving absence of duplicates. For the
  original eight-column start, `corridor` bounds the entire prefix and
  `final_mass` gives exactly 10n+48 black cells at first launch.
* `ShuttleTrim`, `ShuttleFive`: the attachment to the standard highway at
  seed phase 80 originally used a 24-cell plate. A directly checked
  one-block inclusion, propagated over the (−2,−2) shift, allows us to
  keep just **13** cells. No omitted cell is ever queried. The smaller
  board `thin n` therefore has the same full future poses and colors.
  It starts with exactly 10n+38 black cells; the initial rectangle is
  exact, with both upper corners and a bottom point explicitly occupied.
  Its first translating pose is at `8n²+60n+41`, as for the untrimmed
  start. Taking a suitable intermediate finite state realizes the
  specified N while preserving the bounds above.

## Replay

Use `bash check.sh` with Lean 4.36.0. The script builds the release
`BlankHighway` entry point and recompiles the needed files from the
sibling `shuttle` and `shuttle-exact` artifacts, then the five modules
here and the complete ordinary-axiom audit in a fresh directory.

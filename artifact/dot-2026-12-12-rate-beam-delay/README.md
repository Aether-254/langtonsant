# Delayed historical walls: positive false prefixes of arbitrary length

Entry point `import BeamExample`. Run `bash check.sh PATH` with
`BeamMass.olean` and its dependencies. Namespace
`LangtonsAnt.FinitePassage.Pulse.Beam`.

The trajectory never changes. It is always `blank`, with the already
proved `blank_standard` drift (−2,−2) every 104 ticks from time 12080.
Only the *initial historical enclosure* changes. The x bounds remain
[0,0]. For a chosen comparison window the y bounds [c,d] are finite,
satisfy c≤0≤d and enclose all initial ink.

`blank_delays` proves that there exists a fixed A≥12184 such that,
for **every** T≥A and **every** N, some such c,d give all of the following:

* Each 104-tick window with first departure t in [T,T+N] has **two**
  marks. All N comparisons t versus t+104 with T≤t<T+N agree.
* At some T+N≤t<T+N+104 the mark at t is false and that at t+104 true.
  In particular, the period does **not** hold from T.
* From T+N+104 the record sequence **is** 104-periodic; every 104-tick
  window then has **four** marks. No claim of a different physical period,
  or of failure of eventual periodicity, is made.

Indeed `screen v R` uses the unmodified trajectory's vertical hull at
R=T+N+104 for the new y bounds. Until R all y records are suppressed;
from departure R onward the original historical extrema are restored.
The general `delayed` theorem works on any translating trajectory with
nonzero vertical drift. In `no_elapsed_cutoff` the elapsed-time target
and the number of comparisons can both be prescribed in advance.

This disproves the inference from an arbitrarily late, arbitrarily long
positive matching prefix to exact periodicity from its beginning, with
no comparison to physical displacement and no enclosure-size constraint.
It does not rule out a threshold depending on the enclosure, nor a test
that uses other observations. No numerical simulation is used.

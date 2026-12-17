# Uniform query prices for maximal runs

Entry: `import BasinMillReport`. Direct dependency:
`BasinHeadgateReport`. Namespace `LangtonsAnt.Basin.Mill`.
These four modules are symbolic; no table checks.

For the signed rank x+y (q=false) or x−y (q=true), fix m≥1
and `Buoy.Line s q x r m`: the head starts west of x−1 and
the half-plane from column x−1 east is initially white. At
rank r the m columns x through x+m−1 are occupied while x−1
and x+m are absent. At rank r−1 every column x−2 through x+m
is absent. Absence means over the entire orbit. There is no
periodicity or finite-support requirement.

`price` gives this many distinct **query times** in columns
x through x+m at ranks r through r+2 plus columns x+1 through
x+m+1 at rank r+3:

- 10 for m=1, 19 for m=2;
- otherwise twice (m + floor((11m−5)/3)) plus 4 when m≡2
  modulo 3, plus 3 in all other cases.

In particular `nine` and `charge` give cost ≥9m, strict unless
m=3, and 3 cost ≥28m−3. No attainment is claimed.

The only longer runs requiring a new local argument have
m=5+3(a+b). Folding 3a and 3b extra columns into the two end
groups raises their signed charges by 33a and 33b. Unless
there is already one surplus peak query, the same five-group
inequalities force junction values −2,+2 and exclude a fourth
peak query at the two flanking interior sites. For q=false
choose a=0, for q=true choose b=0. The first end and the third
low in this ordering contribute three and one free odd times
at disjoint internal hubs. Crucially, the bonuses exclude
successors of **all** participating low or matching peak
times of the original length-m run, not just a five-column
subwindow.

For a fresh serial replay and axiom audit, use Lean 4.36.0
with the prerequisite modules on an absolute LEAN_PATH and
run `bash check.sh --direct`.
